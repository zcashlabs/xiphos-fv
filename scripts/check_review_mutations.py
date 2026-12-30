"""Run from the repo root after lake build. All perturbations stay on stdin."""

import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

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
    ("Assumptions", "matVecMul A u) = c", "matVecMul A u) ≠ c", "vectorTest ="),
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
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90,
    )
    return result.returncode, result.stdout


def probe(case):
    module, old, new, anchor = case
    if module == "Params":
        # Change the model while holding the review record fixed, in the same Lean process.
        params = Path("Xiphos/Params.lean").read_text().split("def xiphos1024Params")[0]
        params = params[:params.rindex("/--")]
        review = Path("Xiphos/Review/Primitives.lean").read_text()
        code = params + "namespace Review\ndef P768" + review.split("def P768", 1)[1]
    else:
        code = Path("Xiphos/Review", module + ".lean").read_text()
    end = code.index("\n\n", code.index(anchor))
    source = code[:end] + "\n"
    if old not in source:
        raise ValueError(f"missing mutation site: {old}")
    status, log = lean(source)
    if status or log:
        raise RuntimeError(f"control failed for {old}\n{log[:500]}")
    status, log = lean(source.replace(old, new, 1))
    # Never count syntax errors, missing imports or exhausted resources as kills.
    errors = [line.lower() for line in log.splitlines() if "error" in line.lower()]
    if (status != 1 or not errors or
            not all("type mismatch" in line or "rfl" in line or
                    ("unsolved goals" in line and "⊢ False" in log) for line in errors) or
            re.search("heartbeat|deep recursion|timeout|stack overflow", log, re.I)):
        return f"FAIL {module} {old}\n{log[:500]}"
    return f"PASS {module} {old} → {new}"


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(probe, CASES))
    print(*results, sep="\n")
    if any(r.startswith("FAIL") for r in results):
        raise SystemExit(1)
    print(f"{len(results)} controls passed and {len(results)} mutations rejected.")
