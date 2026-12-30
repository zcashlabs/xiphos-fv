# Wave 14 Gate Log (`wave14-game-fidelity`, base `db45f18`)

Append-only gate record for Wave 14. Every worker commit accepted onto `wave14-game-fidelity` and
every integration commit must have a row recording its SHA, each named FV skill run
(`fv-preflight`, `spec-fidelity-audit`, `proof-comment-style`, `auditor`), mutation kills, CI
gates, and overall `PASS` / `FAIL`. Commits without a passing row are rejected.

- **Base branch:** `wave13-joint-inhabitant` @ `db45f184f17c3388d1063b8dce82927837fab693` (rebased onto Part A `main` @ `c31316a`, `docs/claims-relabel-gates.md` updated at `a45e9b0`; Wave 13 CI run [`52639703198`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52639703198) succeeded on `11bc5bd`, Section 5 FV skill runs logged in `db45f18`).
- **Push policy:** Push `wave14-game-fidelity` **only**; never touch `main` (Wave 13 is not approved for `main`).
- **Standard axioms only:** `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]`, or umbrella Mathlib imports.
- **Endpoint census baseline:** `289` endpoints, `1,219` pins (`1,005 assert_axioms` [`T0=113, T1=77, T2=815`] + `214 assert_computable` [`T0=59, T1=0, T2=155`], `0 +native`).

| SHA | Workstream | Module / Scope | `fv-preflight` | `proof-comment-style` | `spec-fidelity-audit` | `auditor` | Mutations | `lake build --wfail` | Censuses | Rust vectors | Pins | Result |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `11bc5bd` | baseline (W13) | `wave13-joint-inhabitant` (rebased onto `c31316a`) | PASS (`11bc5bd`) | PASS (`11bc5bd`) | PASS (`1 LOW` fixed in `db45f18`) | PASS (seq `74`, `0/0/0/1 LOW`) | W13: `5` sem, `1` type, `1` `maxRecDepth` | PASS (`3,262` jobs, CI `52639703198`) | PASS (`289` ep, `0` csimp, `66` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,219` (`1005/214`, `0 +nat`) | **PASS** |
| `db45f18` | baseline (W13 docs) | `docs/wave13-status.md` Sec 5 + line `12` LOW fix | PASS (docs-only) | PASS (GFM OK) | PASS (closes `11bc5bd` LOW) | N/A (doc closeout of seq `74`) | N/A (docs-only) | unchanged (`11bc5bd`) | unchanged (`11bc5bd`) | unchanged (`11bc5bd`) | `1,219` (`1005/214`, `0 +nat`) | **PASS** |
| `fcd0685` | **M2** (`w14-m2`) | `Xiphos/Kopis/ConcreteConfigs.lean` (+`Xiphos.lean`, +23 T2 pins; 2 docstring nits tightened) | PASS (`0` forb, `0` sopt, `46/46` std axioms) | PASS (`0 >100c`, `60/60` doc, `0` red flags) | PASS (`ConcreteConfigs` pinned to `cbdSecretPMF`, full PK+CT codecs) | PASS (seq `81`, `0/0/0/2 LOW`) | `3/3` sem kills (`encSecretDist`, `encodeCt`, `numDiversifiers`) | PASS (`3,263` jobs) | PASS (`293` ep, `0` csimp, `67` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,242` (`1028/214`, `0 +nat`) | **PASS** |
| `a504a05` | **G5** (`w14-g5`) | `Xiphos/Security/WireDecap.lean` (+`Xiphos.lean`, +21 T2 pins; L36 nit tightened) | PASS (`0` forb, `0` sopt, `0` `noncomputable`, std axioms) | PASS (`0 >100c`, `71/71` doc, `0` red flags) | PASS (raw `epkBytes`, `(oldNf, cm)`, `botMalformed`, 4-outcome U-12 sep) | PASS (seq `84`, `0/0/0/1 LOW`) | `5/5` sem kills (`M1..M5`) | PASS (`3,265` jobs) | PASS (`306` ep, `0` csimp, `69` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,297` (`1083/214`, `0 +nat`) | **PASS** |
| `20681d4` | **M1** (`w14-m1`) | `Xiphos/Security/DraftUnlinkability.lean` (+`Xiphos.lean`, +34 T2 pins) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `69/69` doc, `0` red flags) | PASS (`DistinctTripleDivs`, TV/cond wallet bridge, G3 QROM caveats) | PASS (seq `84`, `0/0/0/2 LOW`) | `3` sem + `1` type kill (`mut1..mut4`) | PASS (`3,265` jobs) | PASS (`306` ep, `0` csimp, `69` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,297` (`1083/214`, `0 +nat`) | **PASS** |
