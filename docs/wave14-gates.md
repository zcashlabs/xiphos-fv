# Wave 14 Gate Log (`wave14-game-fidelity`, base `db45f18`)

Gate record for Wave 14 (restructured into three tables in `e7cc5c8` and appended thereafter;
historical wording corrections are noted inline). Every worker-branch commit and every integration
commit is logged separately below so worker-tree pin counts (all 9 branched off `e1c372a` with
the identical `TrustBoundary.lean` blob and `1,219` pins) are never conflated with pins added at
integration or cumulative integration-tree totals. Historical mutation outputs and skill summaries
are recorded inline (separate scripts are not committed).

- **Base branch:** `wave13-joint-inhabitant` @ `db45f184f17c3388d1063b8dce82927837fab693` (rebased onto Part A `main` @ `c31316a`, `docs/claims-relabel-gates.md` updated at `a45e9b0`; Wave 13 CI run [`52639703198`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52639703198) succeeded on `11bc5bd`, Section 5 FV skill runs logged in `db45f18`).
- **Push / merge status:** Ryan approved merging Wave 13 (`db45f18`) and Wave 14 (`e94cdc4`) into `main` (`a45e9b0`) as merge commits `cff935a` and `1eb822d` (no history rewrites; Lean CI run [`52658522715`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52658522715) succeeded on `1eb822d`).
- **Standard axioms only:** `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `axiom`, `native_decide`, `@[csimp]`, or umbrella Mathlib imports.
- **Endpoint census baseline:** `289` endpoints, `1,219` pins (`1,005 assert_axioms` [`T0=113, T1=77, T2=815`] + `214 assert_computable` [`T0=59, T1=0, T2=155`], `0 +native`).

## Baseline Commits

| SHA | Role | Module / Scope | `fv-preflight` | `proof-comment-style` | `spec-fidelity-audit` | `auditor` | Mutations | `lake build --wfail` | Censuses | Rust vectors | Pins | Result |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `11bc5bd` | baseline (W13) | `wave13-joint-inhabitant` (rebased onto `c31316a`) | PASS (`11bc5bd`) | PASS (`11bc5bd`) | PASS (`1 LOW` fixed in `db45f18`) | PASS (seq `74`, `0/0/0/1 LOW`) | W13: `5` sem, `1` type, `1` `maxRecDepth` | PASS (`3,262` jobs, CI `52639703198`) | PASS (`289` ep, `0` csimp, `66` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,219` (`1005/214`, `0 +nat`) | **PASS** |
| `db45f18` | baseline (W13 docs) | `docs/wave13-status.md` Sec 5 + line `12` LOW fix | PASS (docs-only) | PASS (GFM OK) | PASS (closes `11bc5bd` LOW) | N/A (doc closeout of seq `74`) | N/A (docs-only) | unchanged (`11bc5bd`) | unchanged (`11bc5bd`) | unchanged (`11bc5bd`) | `1,219` (`1005/214`, `0 +nat`) | **PASS** |

## Worker-Branch Commits (all branched off `e1c372a` at `1,219` pins)

Each worker tree has parent `e1c372a` and exactly `1,219` pins (`TrustBoundary.lean` unchanged
from `e1c372a`; each branch adds only its module). Parenthesized `+N` values below record the
**pins/endpoints/modules added at integration**, not worker-tree totals. Cumulative totals belong
to the Integration table below. `auditor` seqs `81..101` audited the worker diffs listed here.

| SHA | Workstream | Module (`+N` = pins added at integration; worker tree `1,219` pins) | `fv-preflight` | `proof-comment-style` | `spec-fidelity-audit` | `auditor` (worker diff) | Mutations (worker) | Integrated At | Result |
|---|---|---|---|---|---|---|---|---|---|
| `fcd0685` | **M2** (`w14-m2`) | `Xiphos/Kopis/ConcreteConfigs.lean` (`+23` T2 pins, `+4` ep, `+1` mod) | PASS (`0` forb, `0` sopt, `46/46` std axioms) | PASS (`0 >100c`, `60/60` doc, `0` red flags) | PASS (`cbdSecretPMF`, full PK+CT codecs) | PASS (seq `81`, `0/0/0/2 LOW`) | `3/3` sem kills (`encSecretDist`, `encodeCt`, `numDiversifiers`) | `2715612` | **PASS** |
| `a504a05` | **G5** (`w14-g5`) | `Xiphos/Security/WireDecap.lean` (`+21` T2 pins, `+1` mod) | PASS (`0` forb, `0` sopt, `0` `noncomputable`, std axioms) | PASS (`0 >100c`, `71/71` doc, `0` red flags) | PASS (raw `epkBytes`, `(oldNf, cm)`, `botMalformed`, 4-outcome sep) | PASS (seq `84`, `0/0/0/1 LOW`) | `5/5` sem kills (`M1..M5`) | `f2cad06` | **PASS** |
| `20681d4` | **M1** (`w14-m1`) | `Xiphos/Security/DraftUnlinkability.lean` (`+34` T2 pins, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `69/69` doc, `0` red flags) | PASS (`DistinctTripleDivs`, TV/cond wallet bridge, G3 caveats) | PASS (seq `84`, `0/0/0/2 LOW`) | `3` sem + `1` type kill (`mut1..mut4`) | `f2cad06` | **PASS** |
| `2e5c872` | **G3** (`w14-g3`) | `Xiphos/QROM/SharedTableUnlink.lean` (`+12` T2 pins, `+2` ep, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `34/34` doc, `0` red flags) | PASS (shared 7-oracle table on `ms0=ms1`, coeff `1`, exact avg) | PASS (seq `87`, `0/0/0/2 LOW`) | `3/3` sem kills (`m1..m3`) | `473ba84` | **PASS** |
| `7294ab7` | **M3** (`w14-m3`) | `Xiphos/Security/PrivateCoinsAndCost.lean` (`+26` T2 pins, `+5` ep, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `59/67` doc, `8` anon insts LOW) | PASS (averaging, `argmax` caveat, stat/comp split, `2×` `H_FO` cost) | PASS (seq `89`, `0/0/0/2 LOW`) | `4/4` sem kills (`M3-MUT1..4`) | `8592db8` | **PASS** |
| `b643eda` | **G4** (`w14-g4`) | `Xiphos/QROM/AdaptiveSchedule.lean` (`+60` T2 pins, `+2` ep, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `137/137` doc, `0` red flags) | PASS (uniform ancilla `\|u⟩` no-op, exact `7×` pad, unitarity) | PASS (seq `92`, `0/0/0/1 LOW`) | `3` sem + `2` sig/def kills (`mut1..5`) | `086fccc` | **PASS** |
| `444c30e` | **G1** (`w14-g1`) | `Xiphos/Security/AdaptiveKEM.lean` (`+10` T2 pins, `+2` ep, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `102/105` doc, `3` anon insts LOW) | PASS (Phase 1 `M\|Pt\|²\|Epk\|` guess + `phase1CommErr`, RoR KEM) | PASS (seq `95`, `0/0/0/1 LOW`) | `3/3` sem kills (`m1..m3`) | `8f78e00` | **PASS** |
| `0d74a7c` | **G2** (`w14-g2`) | `Xiphos/Security/CiphertextAnonymity.lean` (`+38` T2 pins, `+2` ep, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `129/129` doc, `0` red flags) | PASS (dual `ivkC` + dual `O_Dec`, `aeadIndCpa`, 3 lemmas, 4 witnesses) | PASS (seq `98`, `0/0/0/2 LOW`) | `3/3` sem kills (`MUT1..3`) | `6448209` | **PASS** |
| `34e3f5e` | **M4** (`w14-m4`) | `Xiphos/QROM/LiveActiveInstance.lean` (`+33` T2 pins, `+1` mod) | PASS (`0` forb, `0` sopt, std axioms) | PASS (`0 >100c`, `78/78` doc¹, `0` red flags) | PASS (`q_FO=q_ss=qD=1`, `matchCap=1`, `1/4 ≤ εTable13`, `q_ss=1` zeroProj) | PASS (seq `101`, `0/0/0/0`) | `4/4` sem kills (`mut1..4`) | `747ea5f` | **PASS** |

¹ Earlier draft listed `79/79 doc`; actual count is `78/78` (a `theorem. -/` regex artifact at `LiveActiveInstance.lean:1145` caused the off-by-one).

## Integration & Documentation Commits (cumulative tree totals)

Pin, endpoint, and module counts below were confirmed on each integration SHA. `auditor` seq `103`
verified the final integrated diff `db45f18..747ea5f` (plus live read-only CI scripts); intermediate
integration rows cite the worker diff audit plus the integration-time build, census, and Rust-vector
checks rather than claiming a separate 4-skill run on each intermediate commit.

| SHA | Role | Scope | `lake build --wfail` | Censuses | Rust vectors | Pins (cumulative) | Audit / Skill Record | Result |
|---|---|---|---|---|---|---|---|---|
| `d1550b2` | docs (rebased base) | `docs/wave14-gates.md` init (rebased onto `db45f18`) | unchanged (`db45f18`) | unchanged | unchanged | `1,219` (`1005/214`, `0 +nat`) | docs-only, GFM OK | **PASS** |
| `41313fd` | docs (baseline) | `docs/wave14-gates.md` updated to `db45f18` / `a45e9b0` | unchanged (`db45f18`) | unchanged | unchanged | `1,219` (`1005/214`, `0 +nat`) | docs-only, GFM OK | **PASS** |
| `2715612` | integration (**M2**) | `fcd0685` + `Xiphos.lean` + `TrustBoundary.lean` (+23 T2 pins) | PASS (`3,263` jobs) | PASS (`293` ep, `0` csimp, `67` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,242` (`1028/214`, `0 +nat`) | 2 docstring nits fixed; worker seq `81` | **PASS** |
| `f2cad06` | integration (**G5, M1**) | `a504a05` + `20681d4` + `Xiphos.lean` + `TrustBoundary.lean` (+55 T2 pins) | PASS (`3,265` jobs) | PASS (`306` ep, `0` csimp, `69` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,297` (`1083/214`, `0 +nat`) | `WireDecap.lean:36` fixed; worker seq `84` | **PASS** |
| `473ba84` | integration (**G3**) | `2e5c872` + `Xiphos.lean` + `TrustBoundary.lean` (+12 T2 pins) | PASS (`3,266` jobs) | PASS (`308` ep, `0` csimp, `70` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,309` (`1095/214`, `0 +nat`) | worker seq `87` | **PASS** |
| `8592db8` | integration (**M3**) | `7294ab7` + `Xiphos.lean` + `TrustBoundary.lean` (+26 T2 pins) | PASS (`3,267` jobs) | PASS (`313` ep, `0` csimp, `71` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,335` (`1121/214`, `0 +nat`) | worker seq `89`; 8 anon insts LOW | **PASS** |
| `086fccc` | integration (**G4**) | `b643eda` + `Xiphos.lean` + `TrustBoundary.lean` (+60 T2 pins) | PASS (`3,268` jobs) | PASS (`315` ep, `0` csimp, `72` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,395` (`1181/214`, `0 +nat`) | `adaptWitnessTypes`, L2182 wrap; worker seq `92` | **PASS** |
| `8f78e00` | integration (**G1**) | `444c30e` + `Xiphos.lean` + `TrustBoundary.lean` (+10 T2 pins) | PASS (`3,269` jobs) | PASS (`317` ep, `0` csimp, `73` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,405` (`1191/214`, `0 +nat`) | `adaptiveWitness{Types,Alg}`, L4755/4825; seq `95` | **PASS** |
| `6448209` | integration (**G2**) | `0d74a7c` + `Xiphos.lean` + `TrustBoundary.lean` (+38 T2 pins) | PASS (`3,270` jobs) | PASS (`319` ep, `0` csimp, `74` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,443` (`1229/214`, `0 +nat`) | `anonCcaBind`, citation nit; worker seq `98` | **PASS** |
| `747ea5f` | integration (**M4**, full) | `db45f18..747ea5f` (`12` files, `22,398` LOC, `257/257` `#print axioms`) | PASS (`3,271` jobs) | PASS (`319` ep, `0` csimp, `75` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,476` (`1262/214`, `0 +nat`) | `fv-preflight` + `spec-fidelity-audit` + `proof-comment-style` PASS; `auditor` seq `103` (`0/0/0/1 LOW`) | **PASS** |
| `c7a75bd` | docs (status + log) | `docs/wave14-status.md` + integration rows in `docs/wave14-gates.md` | PASS (CI `52652557517`, `2m26s`) | unchanged (`747ea5f`) | unchanged (`747ea5f`) | `1,476` (`1262/214`, `0 +nat`) | Committee R1: Astra `0/0/5/4`, Fable `0/4/6/7`, Carbon `0/1/6/5` (`FIX-BEFORE-MERGE`, `0 CRIT`; Carbon `3,201/3,201` `Lean.collectAxioms` clean) | **PASS** (docs superseded by `e7cc5c8`) |
| `e7cc5c8` | docs/prose (R1 remediation) | `7` `.lean` files (prose-only vs `c7a75bd`, `22,439` LOC) + `wave14-status.md` + `wave14-gates.md` | PASS (`3,271` jobs) | PASS (`319` ep, `0` csimp, `75` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,476` (`1262/214`, `0 +nat`) | `fv-preflight` + `spec-fidelity-audit` + `proof-comment-style` (`7/7` comment-stripped equal, `0 >100c`, `0` red, GFM OK) + `auditor` seq `105` (`0/0/0/2 LOW`, closed in `c4f35d1`) | **PASS** |
| `c4f35d1` | docs (closeout) | `wave14-status.md` + `wave14-gates.md` (`e7cc5c8` row + `22,439` LOC sync) | PASS (CI `52655895730`, `3m20s`) | PASS (`319` ep, `0` csimp, `75` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,476` (`1262/214`, `0 +nat`) | Committee R2: Carbon `MERGE` (`0/0/0/0`), Fable `MERGE` (`0/0/0/4` nits), Astra `FIX-BEFORE-MERGE` (`0/0/1/3` docs nits; fixed in `e94cdc4`) | **PASS** |
| `e94cdc4` | docs/prose (R2 nit closeout) | `4` `.lean` files (prose-only vs `c4f35d1`, `22,443` LOC) + `wave14-status.md` + `wave14-gates.md` | PASS (`3,271` jobs; CI `52656580044`, `2m25s`) | PASS (`319` ep, `0` csimp, `75` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,476` (`1262/214`, `0 +nat`) | `fv-preflight` + `spec-fidelity-audit` + `proof-comment-style` (`4/4` comment-stripped equal, `0 >100c`, `0` red, GFM OK, `0` literal `\|`) + `auditor` seq `107` (`0/0/0/0`); Astra R2 **`MERGE`** (`0/0/0/0`) | **PASS** |
| `cff935a` | merge (**W13 → main**) | Merge `wave13-joint-inhabitant` (`db45f18`) into `main` (`a45e9b0`), no rewrite | merged via `1eb822d` | merged via `1eb822d` | merged via `1eb822d` | `1,219` (`1005/214`, `0 +nat`) | Diff vs `db45f18` = `docs/claims-relabel-gates.md` only; `TrustedDefs.lean` byte-identical to `c31316a`/`a45e9b0` | **PASS** |
| `1eb822d` | merge (**W14 → main**) | Merge `wave14-game-fidelity` (`e94cdc4`) into `main` (`cff935a`), no rewrite | PASS (`3,271` jobs; CI `52658522715`, `8m46s`) | PASS (`319` ep, `0` csimp, `75` mod) | PASS (`EXTERNAL-REF VERIFIED`) | `1,476` (`1262/214`, `0 +nat`, `+271/-0` vs `a45e9b0`) | `fv-preflight` + `spec-fidelity-audit` + `proof-comment-style` + `auditor` seq `109` (`0 CRIT, 0 HIGH, 0 MED`; carried W13/banner LOWs); `271/271` `#print axioms` std; `TrustedDefs.lean` byte-identical to `c31316a`/`a45e9b0` | **PASS** |
