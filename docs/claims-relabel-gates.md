# Part A Claims-Relabel Gate Record

- **Base commit (`origin/main`):** `52ba33cf2417f3319453b4a9e8ec4ae4349e17ae` (`52ba33c`)
- **Prose-only relabel commit:** `c715fa0b585db03d71099bfcfc0fa18fd7eff7c2` (`c715fa0`, 13 files, `+244 / -163`)
- **Input review:** Astra 6.3 `TrustedDefs` review at `f2f2693` (`/tmp/astra-trusteddefs-review.md`: `0 CRIT, 5 HIGH G1–G5, 5 MED M1–M5+I1, 2 LOW D1–D2`)
- **Branch note:** `wave13-joint-inhabitant` was **not** merged into `main`. This gate record commit adds only `docs/claims-relabel-gates.md` on top of `c715fa0`.

## Scope Covered (Prose / Comments Only)

- **G1:** Relabeled headline `IND-CCA2` / confidentiality claims to **selective hybrid confidentiality with adaptive post-challenge queries** (challenge fixed before queries; adaptive Phase 1 and standalone real-or-random KEM not formalized).
- **G2:** Removed the anonymity claim from `Xiphos/Security/Game234.lean:918-921`; stated two-recipient ciphertext anonymity is an open endpoint.
- **G3:** Documented QROM unlinkability equal-seed discarding (`ms0 = ms1` scored `0` in `probQromGuessNoColl`), wallet-`0` priority in `probQromGuessRaw`, fixed `baseTables`, and absence of a full shared-table collision game.
- **G4:** Documented that QROM oracle schedule `sched` is fixed before the public view (only unitaries adapt).
- **G5:** Documented projected `DecapQuery = (epk, aeadCt, ctX)`, fixed `checkNote` callback, total `kaAgree`, and unresolved wire-output parsing / pre-Stage-1 rejection / full replay rules.
- **M4:** Added the positive-query premise `0 < qRO .H_FO + qRO .H_ss`, empty-`msgEnum` behavior, and `reducedLiveHop12_q0_witness_exists` mismatch beside legacy live/reduced aliases in `Xiphos/TrustedDefs.lean`.
- **M5 / I1:** Clarified `Spec ↔ Model` / U-12 bridges are result-equality only (not CT or dummy-execution evidence) and that U-12 is experimental rather than draft-compliant.
- **D1:** Indexed unaliased definitions (`UnifiedCcaAdversary`, `InteractiveXiphosQAdv`, `InteractiveSeededUnlinkQAdv`, `unlinkRomSeededTrueGuessGame`, `KopisCoeffTailBound`, `ReducedLiveHop12Witness`) in `TrustedDefs.lean` comments (no new `abbrev` decls, preserving comment-stripped byte-equality with `52ba33c`) and named `hfail`, `hTail0`, `hSam`, and `hfresh` beside composed bounds.
- **D2:** Confirmed `2⁻¹³⁵` is documented as a conservative sufficient OW budget when `S < 1 − 2⁻⁰·⁵` (`a < (1 − S)² · 2⁻¹³⁴` for `S < 1`) in `docs/wave12-status.md:49,83`.

## Gate Results on `c715fa0`

| Gate / Skill | Result | Evidence |
|---|---|---|
| Prose-only diff vs. `52ba33c` (comment-stripped byte-equality) | **PASS** | `8/8` `.lean` files byte-identical (`Capstones`, `QROM/Capstones`, `QROM/InteractiveQROM`, `QROM/KopisTight`, `Security/Game234`, `Security/Model`, `Security/UnifiedROM`, `TrustedDefs`) |
| `proof-comment-style` line width (`≤ 100` cols) & red-flag grep | **PASS** | `STYLE CHECK: PASS` (`0` added lines `> 100` cols, `0` red flags) |
| `fv-preflight` | **PASS** | Zero code/proof/pin changes; `0` forbidden tokens; `0` deleted pins |
| `spec-fidelity-audit` + independent `auditor` | **PASS** | `0 CRIT, 0 HIGH, 0 MED`; all 3 `LOW` polish nits fixed prior to commit `c715fa0` |
| GFM rendering (`pandoc -f gfm -t html`) | **PASS** | `README.md`, `docs/wave{9,10,11,12}-status.md` all clean |
| `lake build --wfail Xiphos MetaCheck CensusCheck` | **PASS** | `3,262` jobs, `0` errors, `0` warnings |
| `./scripts/check_endpoint_census.sh` | **PASS** | `289 endpoint declaration(s), all pinned.` |
| `./scripts/check_csimp_census.sh` | **PASS** | `0 csimp declaration(s), all covered.` |
| `./scripts/check_no_umbrella_imports.sh` | **PASS** | `0` violations |
| `./scripts/check_build_coverage.sh` | **PASS** | `3 target(s)`, `66 module(s), all covered` |
| `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref` | **PASS** | `EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7` |
| Physical `TrustBoundary.lean` pin census | **PASS** | `1,205` total (`991 assert_axioms` [`T0=113, T1=77, T2=801`] + `214 assert_computable` [`T0=59, T1=0, T2=155`], `0 +native`) |
