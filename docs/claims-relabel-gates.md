# Part A Claims-Relabel Gate Record

- **Base commit (`origin/main`):** `52ba33cf2417f3319453b4a9e8ec4ae4349e17ae` (`52ba33c`)
- **Initial prose-only relabel commit:** `c715fa0b585db03d71099bfcfc0fa18fd7eff7c2` (`c715fa0`, 13 files, `+244 / -163`; gate record `e99726e`, Lean CI run [`52636783483`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52636783483) succeeded)
- **Committee follow-up prose-only commit:** `e517076c704d21ec70661fdc7c498262cbbcffec` (`e517076`, 10 files, `+140 / -118`; gate log `95b78d1`, Lean CI run [`52638696150`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52638696150) succeeded; cumulative vs. `52ba33c`: 13 files, `+351 / -248` excluding this gate record), followed by one LOW-nit polish commit fixing Astra's 3 LOW items (`wave10:69`, `wave9:24`, lines `13–16` above) and Fable's 2 nits (`TrustedDefs.lean:363-364`, `Capstones.lean` shifted line refs).
- **Input review:** Astra 6.3 `TrustedDefs` review at `f2f2693` (`/tmp/astra-trusteddefs-review.md`: `0 CRIT, 5 HIGH G1–G5, 6 MED [M1–M5 plus I1; header miscounted as 5], 2 LOW D1–D2`).
- **Branch note:** `wave13-joint-inhabitant` was **not** merged into `main`.

## Scope Covered (Prose / Comments Only)

- **G1:** Relabeled headline `IND-CCA2` / confidentiality claims to **selective hybrid confidentiality with adaptive post-challenge queries** (challenge fixed before queries; adaptive Phase 1 and standalone real-or-random KEM not formalized), including residual terminology in `Security/Model.lean` (`DecapQuery`) and `Security/UnifiedROM.lean`.
- **G2:** Removed the anonymity claim from `Xiphos/Security/Game234.lean:918-921`; stated two-recipient ciphertext anonymity is an open endpoint.
- **G3:** Documented QROM unlinkability equal-seed discarding (`ms0 = ms1` scored `0` in `probQromGuessNoColl`), wallet-`0` priority in `probQromGuessRaw` (with `1/|Seed|` entering `probQromGuessNoColl` via `unlink_seeded_coll_step_le`), non-`H_div` tables and unprogrammed `H_div` rows fixed to `baseTables`, absence of a full shared-table collision game, and matrix-only concrete classical unlinkability capstones (`Capstones.lean:643-648,696-701`) consistently across `InteractiveQROM.lean`, `QROM/Capstones.lean`, `TrustedDefs.lean`, and `docs/wave{9,10}-status.md`.
- **G4:** Documented that QROM oracle schedule `sched` is fixed before the public view (`initStateOf`, unitaries, and `outProjOf` may depend on the view, plus `queryExtractOf` / transcript on the `qD`-round confidentiality adversary) across `InteractiveQROM.lean`, `QROM/Capstones.lean`, `TrustedDefs.lean`, and `docs/wave{10,11}-status.md`.
- **G5:** Documented projected `DecapQuery = (epk, aeadCt, ctX)`, fixed `checkNote` callback, total `kaAgree`, and unresolved wire-output parsing / pre-Stage-1 rejection / full replay rules on `DecapQuery` and `TrustedDefs.lean` (with summary projected-`DecapQuery` tags in `docs/wave{10,11}-status.md`).
- **M4:** Added the positive-query premise `0 < qRO .H_FO + qRO .H_ss`, empty-`msgEnum` rejection, and `reducedLiveHop12_q0_witness_exists` (`qRO = 0`) mismatch beside legacy live, reduced, and leakage aliases in `Xiphos/TrustedDefs.lean`, with positive-query + empty-`msgEnum` caveats in `docs/wave10-status.md` §2.3 and the `qRO = 0` mismatch in `docs/wave12-status.md`.
- **M5 / I1:** Clarified `Spec ↔ Model` / Game 0 / U-12 bridges are result-equality only (`decapU12Game0Comp` fixed-table output is independent of fallback `z`; not CT or dummy-execution evidence) and that U-12 is experimental rather than draft-compliant on both 768 and 1024 capstones and `DeferredOrderDecap`.
- **D1:** Indexed unaliased definitions (`UnifiedCcaAdversary`, `AdaptiveSeededUnlinkabilityAdversary`, `InteractiveXiphosQAdv`, `InteractiveSeededUnlinkQAdv`, `InteractiveSeededUnlinkEnv`, `probQromGuessNoColl`, `probQromGuessRaw`, `unlinkRomSeededTrueGuessGame`, `KopisCoeffTailBound`, `ReducedLiveHop12Witness`) in `TrustedDefs.lean` comments (no new `abbrev` decls, preserving comment-stripped byte-equality with `52ba33c`), fixed the `reduced_live_hop12_conditional_prob_le` theorem wording, and named `hfail`, `hTail0`, `hSam`, and `hfresh` beside composed bounds.
- **D2:** Confirmed `2⁻¹³⁵` is documented as a conservative sufficient OW budget when `S < 1 − 2⁻⁰·⁵` (`a < (1 − S)² · 2⁻¹³⁴` for `S < 1`) in `docs/wave12-status.md:49,83`.

## Explicitly Outside Part A (Open Follow-Ups)

- **`M1–M3` (Wave 14 formalization):** Draft-faithful 3-key distinct-label unlinkability wrapper (`M1`), concrete exported configurations (`M2`), and private-coin averaging with explicit computational cost accounting (`M3`) require Lean code changes and remain open for Wave 14.
- **Criterion 4 prose follow-ups (`C4-01..04`):** `docs/xiphos-security-analysis.md`, `docs/audit-report.md`, untouched internal module/theorem docstrings outside the 8 Part A `.lean` files (`ImplicitHq*`, `SpreadBridge`, `Game12`, `LiveCapstone`, `HonestExperiment`, `SideChannelBridge`, `TrustBoundary` tier headers), and upstream draft snapshots `docs/draft-str4d-*.md` (which remain design requirements with explicit disclaimers).

## Gate Results on `e517076` (and Committee History on `e99726e`)

| Gate / Skill | Result | Evidence |
|---|---|---|
| Committee audit on `e99726e` (pre-follow-up) | **FIX-BEFORE-SIGN-OFF** | Astra `0/0/4/5`, Fable `0/0/4/9`, Carbon `0/1/3/3` (+ `C4-01..04`); prose/GFM only, `0 CRIT`, all fixed in `e517076` |
| Committee confirmation on `95b78d1` | **PASS / 3 LOW** | Carbon `PASS`, Fable 5.2 `PASS`, Astra 6.3 `0/0/0/3 LOW` (all 3 LOW + 2 Fable nits fixed in `c31316a`) |
| Committee confirmation on `c31316a` | **PASS** | Astra 6.3 **`PASS`** (all 3 LOW + 2 Fable nits closed; `8/8` byte-identical, `19` tables / `182` rows / `740` cells) |
| Remote Lean CI on `95b78d1` | **PASS** | Run [`52638696150`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52638696150) `completed / success` (`2m41s`) |
| Prose-only diff vs. `52ba33c` (comment-stripped byte-equality) | **PASS** | `8/8` `.lean` files byte-identical (exact string/char-aware Lean lexer) |
| `proof-comment-style` line width (`≤ 100` cols) & red-flag grep | **PASS** | `STYLE CHECK: PASS` (`0` added lines `> 100` cols, `0` red flags; `UnifiedROM.lean:70-72` wrapped before commit) |
| `fv-preflight` | **PASS** | Zero code/proof/pin changes; `0` forbidden tokens; `0` deleted pins |
| Independent `auditor` (swarm seq `63`) | **PASS** | `0 CRIT, 0 HIGH, 0 MED`; `2 LOW` nits (`UnifiedROM.lean:71` wrapped to `≤ 100` cols before commit; `wave9-status.md:22` historical snapshot note) |
| Strict GFM table pipe-integrity check (`pandoc -f gfm -t html`) | **PASS** | `0` column mismatches / raw pipe splits across `README.md` and `docs/wave{9,10,11,12}-status.md` (fixed 7 pre-existing truncated rows at `wave9:24,90`, `wave10:69`, `wave11:27`, `wave12:34,35,86`) |
| `lake build --wfail Xiphos MetaCheck CensusCheck` | **PASS** | `3,262` jobs, `0` errors, `0` warnings |
| `./scripts/check_endpoint_census.sh` | **PASS** | `289 endpoint declaration(s), all pinned.` |
| `./scripts/check_csimp_census.sh` | **PASS** | `0 csimp declaration(s), all covered.` |
| `./scripts/check_no_umbrella_imports.sh` | **PASS** | `0` violations |
| `./scripts/check_build_coverage.sh` | **PASS** | `3 target(s)`, `66 module(s), all covered` |
| `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref` | **PASS** | `EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7` |
| Physical `TrustBoundary.lean` pin census | **PASS** | `1,205` total (`991 assert_axioms` [`T0=113, T1=77, T2=801`] + `214 assert_computable` [`T0=59, T1=0, T2=155`], `0 +native`) |

## Named FV Skill Runs on `c31316a` (`git diff 52ba33c..c31316a`)

Remote Lean CI on `c31316a`: run [`52639241821`](https://github.com/zcashlabs/xiphos-fv/actions/runs/52639241821) `completed / success` (`2m16s`).

| Skill / Check | SHA Audited | Result | Key Output |
|---|---|---|---|
| `fv-preflight` | `c31316a` | **PASS** | Zero code/proof/pin/trust changes (`TrustBoundary.lean` unchanged: `1,205` pins, `991 assert_axioms [T0=113, T1=77, T2=801]` + `214 assert_computable [T0=59, T1=0, T2=155]`, `0 +native`); `0` forbidden tokens, `0` `set_option`, `0` `noncomputable def` additions, `0` umbrella imports. |
| `spec-fidelity-audit` | `c31316a` | **PASS** | All Part A items (`G1–G5`, `M4`, `M5/I1`, `D1`, `D2`) match actual Lean statements; `docs/claims-relabel-gates.md` accurately lists open `M1–M3` (Wave 14) and `C4-01..04`; `0` overstated headline hits (`IND-CCA2 + U-12`, `Adaptive IND-CCA2`, `full hybrid IND-CCA2`, `ciphertext/key anonymity`, `constant-time fallback`); all referenced SHAs valid (`52ba33c`, `e99726e`, `95b78d1`, `e517076`). |
| `proof-comment-style` | `c31316a` | **PASS** | `8/8` `.lean` files comment-stripped byte-identical to `52ba33c` (`Capstones`, `QROM/Capstones`, `QROM/InteractiveQROM`, `QROM/KopisTight`, `Security/Game234`, `Security/Model`, `Security/UnifiedROM`, `TrustedDefs`); `0` added lines `> 100` cols (`doc_long = 0`, `code_long = 0`); `0` red flags (`§[0-9]`, `Step [0-9]`, `Fiat-Shamir`, unspaced em-dashes); `0` undocumented new declarations (mechanical regex false-positive on `Model.lean:443` docstring phrase `"structure only"` confirmed prose); `bad_rows = 0` across all `6` Markdown files. |
| `auditor` (swarm seq `74`, read-only) | `c31316a` | **PASS** (`0 CRIT, 0 HIGH, 0 MED, 0 LOW` blocking) | Independently verified `fv-preflight`, `spec-fidelity-audit`, and `proof-comment-style` across `52ba33c..c31316a`; zero findings. |

*Note on ledger policy:* Every ledger (`wave13-status.md`, `claims-relabel-gates.md`, `wave14-gates.md`, and later waves) records each named FV skill run (`fv-preflight`, `spec-fidelity-audit`, `proof-comment-style`, `auditor`) per SHA with `PASS`/`FAIL` and key output.
