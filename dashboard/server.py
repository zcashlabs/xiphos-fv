#!/usr/bin/env python3
"""Live Swarm Observability Dashboard server for Xiphos Lean 4 FV.

Zero third-party dependencies (Python 3 stdlib only).
Listens on 0.0.0.0:8765.
"""

from __future__ import annotations

import glob
import json
import os
import re
import subprocess
import threading
import time
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

REPO_ROOT = Path(__file__).resolve().parent.parent
DASHBOARD_DIR = REPO_ROOT / "dashboard"
SWARM_STATE_PATH = DASHBOARD_DIR / "swarm_state.json"
GATES_PATH = DASHBOARD_DIR / "gates.json"
INDEX_PATH = DASHBOARD_DIR / "index.html"
START_TIME = time.time()

GATES_LOCK = threading.Lock()
GATES_RUNNING = False


def strip_lean_comments(src: str) -> str:
    """Remove Lean -- line comments and nested /- ... -/ block comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        if depth == 0:
            if in_string:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(src[i + 1])
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
                continue
            if src.startswith("--", i):
                nl = src.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
                continue
            if src.startswith("/-", i):
                depth = 1
                i += 2
                continue
            out.append(ch)
            i += 1
        else:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


THEOREM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|meta)\s+)*(?:theorem|lemma)\s+",
    re.MULTILINE,
)
DEF_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|meta|partial|unsafe)\s+)*(?:def|structure|inductive|abbrev|class)\s+",
    re.MULTILINE,
)
AXIOM_RE = re.compile(
    r"^\s*(?:(?:private|protected|public)\s+)*axiom\s+",
    re.MULTILINE,
)
SORRY_RE = re.compile(r"\bsorry\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
NONCOMPUTABLE_RE = re.compile(r"\bnoncomputable\b")


def scan_lean_modules() -> dict[str, Any]:
    """Scan Xiphos.lean and Xiphos/**/*.lean (excluding Meta/Tests/)."""
    files: list[Path] = []
    root_lean = REPO_ROOT / "Xiphos.lean"
    if root_lean.exists():
        files.append(root_lean)
    xiphos_dir = REPO_ROOT / "Xiphos"
    if xiphos_dir.exists():
        for p in sorted(xiphos_dir.rglob("*.lean")):
            rel = p.relative_to(REPO_ROOT).as_posix()
            if "Xiphos/Meta/Tests/" in rel:
                continue
            files.append(p)

    modules = []
    totals = {
        "files": 0,
        "loc": 0,
        "theorems": 0,
        "defs": 0,
        "sorries": 0,
        "axioms": 0,
        "native_decide": 0,
        "noncomputable": 0,
        "fresh_oleans": 0,
        "stale_oleans": 0,
        "missing_oleans": 0,
    }

    for f in files:
        rel = f.relative_to(REPO_ROOT).as_posix()
        mod_name = rel[:-5].replace("/", ".")
        try:
            raw = f.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        loc = len(raw.splitlines())
        code = strip_lean_comments(raw)
        theorems = len(THEOREM_RE.findall(code))
        defs = len(DEF_RE.findall(code))
        sorries = len(SORRY_RE.findall(code))
        axioms = len(AXIOM_RE.findall(code))
        native_decide = len(NATIVE_DECIDE_RE.findall(code))
        noncomputable = len(NONCOMPUTABLE_RE.findall(code))

        lean_mtime = f.stat().st_mtime
        olean_path = REPO_ROOT / ".lake" / "build" / "lib" / "lean" / (rel[:-5] + ".olean")
        if olean_path.exists():
            olean_mtime = olean_path.stat().st_mtime
            olean_status = "fresh" if olean_mtime >= lean_mtime - 0.5 else "stale"
        else:
            olean_mtime = None
            olean_status = "missing"

        modules.append(
            {
                "path": rel,
                "module": mod_name,
                "loc": loc,
                "theorems": theorems,
                "defs": defs,
                "sorries": sorries,
                "axioms": axioms,
                "native_decide": native_decide,
                "noncomputable": noncomputable,
                "olean_status": olean_status,
                "lean_mtime": lean_mtime,
                "olean_mtime": olean_mtime,
            }
        )
        totals["files"] += 1
        totals["loc"] += loc
        totals["theorems"] += theorems
        totals["defs"] += defs
        totals["sorries"] += sorries
        totals["axioms"] += axioms
        totals["native_decide"] += native_decide
        totals["noncomputable"] += noncomputable
        totals[f"{olean_status}_oleans"] += 1

    return {"modules": modules, "totals": totals}


ASSERT_RE = re.compile(
    r"^\s*(assert_axioms|assert_computable)\s+(.*?)\s*$"
)


def parse_trust_boundary() -> dict[str, Any]:
    """Parse Xiphos/TrustBoundary.lean for assert_axioms and assert_computable pins."""
    tb_path = REPO_ROOT / "Xiphos" / "TrustBoundary.lean"
    entries = []
    axioms_count = 0
    computable_count = 0
    if tb_path.exists():
        text = tb_path.read_text(encoding="utf-8", errors="replace")
        for lineno, raw_line in enumerate(text.splitlines(), 1):
            line = raw_line.split("--", 1)[0].strip()
            m = ASSERT_RE.match(line)
            if not m:
                continue
            kind, rest = m.group(1), m.group(2).strip()
            tokens = rest.split()
            flags = [t for t in tokens if t.startswith("+")]
            names = [t for t in tokens if not t.startswith("+")]
            decl_name = names[-1] if names else rest
            if kind == "assert_axioms":
                axioms_count += 1
            else:
                computable_count += 1
            entries.append(
                {
                    "kind": kind,
                    "flags": flags,
                    "name": decl_name,
                    "line": lineno,
                }
            )
    return {
        "assert_axioms_count": axioms_count,
        "assert_computable_count": computable_count,
        "total_pins": len(entries),
        "entries": entries,
    }


def load_swarm_info() -> dict[str, Any]:
    """Read dashboard/swarm_state.json and newest Antigravity swarm plan.json."""
    state: dict[str, Any] = {}
    if SWARM_STATE_PATH.exists():
        try:
            state = json.loads(SWARM_STATE_PATH.read_text(encoding="utf-8"))
        except Exception as exc:
            state = {"error": f"Failed reading swarm_state.json: {exc}"}

    plan_data = None
    plan_path_str = None
    board_tail: list[dict[str, Any]] = []
    pattern = os.path.expanduser(
        "~/.gemini/antigravity-cli/brain/*/.system_generated/swarm/plan.json"
    )
    candidates = glob.glob(pattern)
    if candidates:
        candidates.sort(key=lambda p: os.path.getmtime(p), reverse=True)
        newest = Path(candidates[0])
        plan_path_str = str(newest)
        try:
            plan_data = json.loads(newest.read_text(encoding="utf-8"))
        except Exception:
            plan_data = None

        # Best-effort discovery of sibling board jsonl/json if present
        swarm_dir = newest.parent
        for fname in ("board.jsonl", "messages.jsonl"):
            bp = swarm_dir / fname
            if bp.exists():
                try:
                    lines = bp.read_text(encoding="utf-8", errors="replace").splitlines()[-12:]
                    for ln in lines:
                        if ln.strip():
                            board_tail.append(json.loads(ln))
                except Exception:
                    pass
                break

    return {
        "state": state,
        "plan": plan_data,
        "plan_path": plan_path_str,
        "board_tail": board_tail,
    }


def load_gates_info() -> dict[str, Any]:
    """Read dashboard/gates.json and include running state."""
    data: dict[str, Any] = {"timestamp": None, "all_passed": None, "gates": []}
    if GATES_PATH.exists():
        try:
            data = json.loads(GATES_PATH.read_text(encoding="utf-8"))
        except Exception as exc:
            data["error"] = str(exc)
    data["running"] = GATES_RUNNING
    return data


def read_git_feed() -> dict[str, Any]:
    """Fetch latest 15 git commits and working tree summary."""
    commits = []
    dirty_files = []
    branch = "main"
    try:
        branch = (
            subprocess.check_output(
                ["git", "rev-parse", "--abbrev-ref", "HEAD"],
                cwd=REPO_ROOT,
                stderr=subprocess.DEVNULL,
                timeout=3,
            )
            .decode("utf-8", errors="replace")
            .strip()
        )
        out = subprocess.check_output(
            ["git", "log", "-n", "15", "--pretty=format:%h%x1f%ar%x1f%an%x1f%s"],
            cwd=REPO_ROOT,
            stderr=subprocess.DEVNULL,
            timeout=3,
        ).decode("utf-8", errors="replace")
        for line in out.splitlines():
            parts = line.split("\x1f")
            if len(parts) == 4:
                commits.append(
                    {
                        "hash": parts[0],
                        "when": parts[1],
                        "author": parts[2],
                        "subject": parts[3],
                    }
                )
        st = subprocess.check_output(
            ["git", "status", "--short"],
            cwd=REPO_ROOT,
            stderr=subprocess.DEVNULL,
            timeout=3,
        ).decode("utf-8", errors="replace")
        dirty_files = [ln for ln in st.splitlines() if ln.strip()][:25]
    except Exception:
        pass
    return {"branch": branch, "commits": commits, "dirty_count": len(dirty_files), "dirty_files": dirty_files}


def read_telemetry() -> dict[str, Any]:
    """Collect active lean/lake process CPU & RSS telemetry via ps."""
    procs = []
    total_cpu = 0.0
    total_rss_kb = 0
    try:
        out = subprocess.check_output(
            ["ps", "-axo", "pid=,pcpu=,rss=,etime=,comm=,args="],
            stderr=subprocess.DEVNULL,
            timeout=3,
        ).decode("utf-8", errors="replace")
        for line in out.splitlines():
            parts = line.strip().split(None, 5)
            if len(parts) < 5:
                continue
            pid_s, cpu_s, rss_s, etime, comm = parts[:5]
            args = parts[5] if len(parts) > 5 else comm
            base = os.path.basename(comm).lower()
            if base in ("lean", "lake", "leanc") or "/.elan/" in args:
                if "dashboard/server.py" in args:
                    continue
                try:
                    cpu = float(cpu_s)
                    rss_kb = int(rss_s)
                except ValueError:
                    continue
                total_cpu += cpu
                total_rss_kb += rss_kb
                procs.append(
                    {
                        "pid": int(pid_s),
                        "cpu": round(cpu, 1),
                        "rss_mb": round(rss_kb / 1024.0, 1),
                        "etime": etime,
                        "comm": base,
                        "args": args[:140],
                    }
                )
    except Exception:
        pass
    procs.sort(key=lambda p: (p["cpu"], p["rss_mb"]), reverse=True)
    load_avg = list(os.getloadavg()) if hasattr(os, "getloadavg") else [0.0, 0.0, 0.0]
    return {
        "cpu_cores": os.cpu_count() or 0,
        "load_avg": [round(x, 2) for x in load_avg],
        "active_count": len(procs),
        "total_cpu": round(total_cpu, 1),
        "total_rss_mb": round(total_rss_kb / 1024.0, 1),
        "processes": procs[:20],
    }


GATE_COMMANDS = [
    ("lake_build", "lake build --wfail", ["lake", "build", "--wfail"]),
    ("endpoint_census", "scripts/check_endpoint_census.sh", ["bash", "scripts/check_endpoint_census.sh"]),
    ("csimp_census", "scripts/check_csimp_census.sh", ["bash", "scripts/check_csimp_census.sh"]),
    ("no_umbrella_imports", "scripts/check_no_umbrella_imports.sh", ["bash", "scripts/check_no_umbrella_imports.sh"]),
    ("build_coverage", "scripts/check_build_coverage.sh", ["bash", "scripts/check_build_coverage.sh"]),
]


def atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    tmp.replace(path)


def run_gates_worker() -> None:
    global GATES_RUNNING
    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    results = []
    started = time.time()
    all_passed = True

    try:
        for gate_id, label, cmd in GATE_COMMANDS:
            t0 = time.time()
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=REPO_ROOT,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=300,
                )
                rc = proc.returncode
                combined = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
                output_tail = "\n".join(combined.splitlines()[-25:])
            except subprocess.TimeoutExpired:
                rc = 124
                output_tail = "Timed out after 300s"
            except Exception as exc:
                rc = 1
                output_tail = str(exc)

            passed = rc == 0
            if not passed:
                all_passed = False
            results.append(
                {
                    "id": gate_id,
                    "name": label,
                    "passed": passed,
                    "exit_code": rc,
                    "duration_s": round(time.time() - t0, 2),
                    "output": output_tail,
                }
            )
            atomic_write_json(
                GATES_PATH,
                {
                    "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                    "started_at": started,
                    "duration_s": round(time.time() - started, 2),
                    "in_progress": True,
                    "all_passed": all_passed,
                    "gates": results,
                },
            )
    finally:
        atomic_write_json(
            GATES_PATH,
            {
                "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                "started_at": started,
                "duration_s": round(time.time() - started, 2),
                "in_progress": False,
                "all_passed": all_passed,
                "gates": results,
            },
        )
        with GATES_LOCK:
            GATES_RUNNING = False


def trigger_gates() -> bool:
    global GATES_RUNNING
    with GATES_LOCK:
        if GATES_RUNNING:
            return False
        GATES_RUNNING = True
    t = threading.Thread(target=run_gates_worker, daemon=True)
    t.start()
    return True


def build_state_payload() -> dict[str, Any]:
    return {
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "uptime_s": round(time.time() - START_TIME, 1),
        "repo_root": str(REPO_ROOT),
        "swarm": load_swarm_info(),
        "lean": scan_lean_modules(),
        "trust_boundary": parse_trust_boundary(),
        "gates": load_gates_info(),
        "git": read_git_feed(),
        "telemetry": read_telemetry(),
    }


class DashboardHandler(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        # Keep logs concise.
        pass

    def _send_json(self, code: int, payload: Any) -> None:
        body = json.dumps(payload).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        if parsed.path in ("/", "/index.html"):
            if not INDEX_PATH.exists():
                self.send_error(HTTPStatus.NOT_FOUND, "dashboard/index.html not found")
                return
            body = INDEX_PATH.read_bytes()
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)
            return

        if parsed.path == "/api/state":
            try:
                payload = build_state_payload()
                self._send_json(HTTPStatus.OK, payload)
            except Exception as exc:
                self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"error": str(exc)})
            return

        self.send_error(HTTPStatus.NOT_FOUND, "Not found")

    def do_POST(self) -> None:
        parsed = urlparse(self.path)
        if parsed.path == "/api/run-gates":
            started = trigger_gates()
            self._send_json(
                HTTPStatus.ACCEPTED if started else HTTPStatus.OK,
                {"started": started, "running": True},
            )
            return
        self.send_error(HTTPStatus.NOT_FOUND, "Not found")


def main() -> None:
    host = os.environ.get("DASHBOARD_HOST", "0.0.0.0")
    port = int(os.environ.get("DASHBOARD_PORT", "8765"))
    server = ThreadingHTTPServer((host, port), DashboardHandler)
    print(f"[xiphos-dashboard] serving http://{host}:{port} (repo: {REPO_ROOT})", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
