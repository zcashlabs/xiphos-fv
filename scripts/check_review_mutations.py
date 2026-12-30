"""Run after lake build. All perturbations stay on stdin."""

import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Stop at the relevant check. A bad definition can otherwise trigger unrelated
# failures while the kernel tries to evaluate downstream million-recipient games.
CASES = [
    ("Params", "divLen := 11", "divLen := 12", "P768 = xiphos768Params"),
    ("Primitives", "divLen := 11", "divLen := 12", "P768 = xiphos768Params"),
    ("Primitives", "skSize := 32", "skSize := 31", "P768 = xiphos768Params"),
    ("Primitives", "μ true - ν true", "ν true - μ true", "bitGap = pmfDist"),
    ("Primitives", "if b then m₁ else m₀", "if b then m₀ else m₁", "@privacy ="),
    ("Primitives", "c ≠ challenge", "c = challenge", "@forgery ="),
    ("Assumptions", "true ≤ τ", "true < τ", "admissible ="),
    ("Assumptions", "matVecMul A u) = c))", "matVecMul A u) ≠ c))", "vectorTest ="),
    ("Confidentiality", "respond (next .botStage1)", "respond (next .botStage2)", "respond (.decQuery"),
    ("Confidentiality", "56 * qD", "55 * qD", "tail = unifiedRomTailNum"),
    ("Confidentiality", "m) ≠ m}", "m) = m}", "failure C weight ="),
    ("Unlinkability", "if b then ms₁ else ms₀", "if b then ms₀ else ms₁", "romGame d cfg"),
    ("Unlinkability", "else E.baseTables .H_div p", "else E.toSeedEquiv.symm (ρ₀ p.2)", "divOracle E ms₀ ms₁ ρ₀ ρ₁ ="),
    ("Unlinkability", "if ms₀ = ms₁ then 0", "if ms₀ = ms₁ then 1", "score ms ms b p ="),
    ("Unlinkability", "4 * (totalQueryCount", "3 * (totalQueryCount", "QROM.xiphos_interactive_qrom_seeded_unlinkability_prob_le E A"),
    ("Quantum", "s.rStarBits fo", "s.ssStarBits fo", "@tables ="),
    ("Quantum", "if q = s.challengeQuery", "if q ≠ s.challengeQuery", "@decap ="),
    ("Quantum", "if b then cfg.pt1 else cfg.pt0", "if b then cfg.pt0 else cfg.pt1", "@view ="),
    ("Quantum", "then 0 else 1", "then 1 else 0", "badKey cfg ="),
    ("Quantum", "0 ≤ δ ∧", "0 < δ ∧", "worstKey cfg ="),
    ("Quantum", "≠ s.mStar then", "= s.mStar then", "challengeFailure cfg ="),
]


def lean(source):
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], input=source, text=True,
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180,
    )
    return result.returncode, result.stdout


def probe(case):
    module, old, new, anchor = case
    if module == "Params":
        # Change the model while holding the review record fixed, in the same Lean process.
        params = (ROOT / "Xiphos/Params.lean").read_text().split("def xiphos1024Params")[0]
        params = params[:params.rindex("/--")]
        review = (ROOT / "Xiphos/Review/Primitives.lean").read_text()
        code = params + "namespace Review\ndef P768" + review.split("def P768", 1)[1]
    else:
        code = (ROOT / "Xiphos/Review" / (module + ".lean")).read_text()
    check = code.index(anchor)
    end = code.index("\n\n", check)
    source = code[:end] + "\n"
    # In the model-side test the second record deliberately repeats the same field.
    target = params if module == "Params" else source
    if target.count(old) != 1:
        raise ValueError(f"expected one mutation site in {module}: {old!r}")
    first_line = source.count("\n", 0, check) + 1
    last_line = source.count("\n")
    status, log = lean(source)
    if status or log:
        raise RuntimeError(f"control failed for {old}\n{log[:500]}")
    status, log = lean(source.replace(old, new, 1))
    # A failure in a preceding definition or an earlier equality proves nothing
    # about this check. Require the diagnostic in the anchored proof itself.
    errors = [line.lower() for line in log.splitlines() if "error" in line.lower()]
    error = errors[0] if len(errors) == 1 else ""
    position = re.match(r"<stdin>:(\d+):\d+: error:", error)
    if (status != 1 or not position or not first_line <= int(position[1]) <= last_line or
            not ("type mismatch" in error or "rfl" in error or
                 ("unsolved goals" in error and "⊢ False" in log)) or
            re.search("heartbeat|deep recursion|timeout|stack overflow", log, re.I)):
        return f"FAIL {module} {old}, expected rejection at {anchor!r}\n{log[:500]}"
    return f"PASS {module} {old} → {new} at {anchor!r} (line {position[1]})"


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        results = list(pool.map(probe, CASES))
    print(*results, sep="\n")
    if any(r.startswith("FAIL") for r in results):
        raise SystemExit(1)
    print(f"{len(results)} controls passed and {len(results)} mutations rejected.")
