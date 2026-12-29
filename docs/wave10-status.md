# Wave 10 Status & Residual-Assumptions Ledger (`wave10-qrom-rescope`, base `654844b`)

This document is the authoritative, honest status ledger for Wave 10 (`wave10-qrom-rescope`, base commit `654844b`). It supersedes [wave9-status.md](wave9-status.md) wherever Wave 10 updated declarations, proofs, or scope.

**Final headline scope:**
- **Headline theorems:** **Classical-ROM selective hybrid confidentiality with adaptive post-challenge queries + experimental Berik U-12** (`xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone*`; no adaptive Phase 1, standalone real-or-random KEM, or ciphertext anonymity) and **wire-PK `(ρ, b)` unlinkability** (`adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le` — equal seeds discarded, no full shared-table collision game, fixed QROM oracle schedule — `xiphos{768,1024}_qrom_unlinkability_capstone`).
- **Live QROM selective hybrid confidentiality + experimental U-12 stack:** Explicitly re-scoped as **conditional, modular sub-reductions** (`live_hop12_conditional_prob_le`, `honest_live_qrom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_live_qrom_ind_cca2_u12_conditional_of_hop12`; requires `0 < qRO .H_FO + qRO .H_ss`, fixed oracle schedule, projected queries) and external-parameter arithmetic checks (`xiphos{768,1024}_qrom_stat_overhead_arith`, `xiphos768_hhm22_vs_hhk17_conditional_arith`).
- **External QROM survey:** See [wave10-external-qrom-survey.md](wave10-external-qrom-survey.md) for the verified source-inspection comparison of `spitters/CatCrypt-core`, `kpdemetriou/gamgee`, and `xiphos-fv`.

> **Verification snapshot:** `lake build --wfail Xiphos MetaCheck CensusCheck` **PASS** (`3,104` jobs, 0 errors, 0 warnings); `endpoint census: 208 endpoint declaration(s), all pinned.`; `csimp census: 0 csimp declaration(s), all covered.`; `build surface: 3 target(s), lakefile.toml and .github/workflows/lean.yml agree.`; `build coverage: 54 module(s), all covered by the default targets.`; `check_no_umbrella_imports.sh` **PASS**; `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref` **PASS** (`EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`). `Xiphos/TrustBoundary.lean`: **`751` pins** (`557 assert_axioms` [`T0=104, T1=77, T2=376`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`; **`13` renamed/removed, `28` added** vs. `654844b`, net `+15`). All changed/added declarations use standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

---

## 1. Per-Workstream / Finding Status Table

Allowed statuses: `CLOSED`, `CONDITIONAL`, `PARTIAL`, `OPEN`, `RE-SCOPED`.

| Workstream / Item | Owner | Status | Justifying Lean Declaration(s) & `file:line` | Notes / Counterexamples |
|---|---|---|---|---|
| **WS1**: External QROM survey (`CatCrypt-core` & `gamgee`) | `ext-survey` | **CLOSED** | N/A (research doc) | [wave10-external-qrom-survey.md](wave10-external-qrom-survey.md). Source-inspection + transitive-import + grep verified (neither repo built locally due to Lean `v4.37.0`/`v4.37.0-rc1` vs Xiphos `v4.35.0`). Key findings summarized in §4 below. |
| **WS2**: Honest rescoping, renames & wire-PK QROM unlinkability rewiring | `qrom-c2c3`, `trust-docs` | **CLOSED** | `live_hop12_conditional_prob_le` (`LiveCapstone.lean:2475`), `xiphos{768,1024}_live_qrom_ind_cca2_u12_conditional_of_hop12` (`QROM/Capstones.lean:311,347`), `xiphos{768,1024}_qrom_stat_overhead_arith` (`:490,522`), `xiphos768_hhm22_vs_hhk17_conditional_arith` (`:460`), `kopis{768,1024}_randmat_cbd_helper` (`:114,127`), `xiphos{768,1024}_qrom_unlinkability_capstone` (`:395,414`) | All 5 rename groups completed; unused decorative `hMsgComplete` dropped from `honest_live_qrom_ind_cca2_u12_prob_le` (`:3498`) and `QROM/Capstones.lean` (holds for any fixed `msgEnum`); QROM unlinkability capstones rewired to `xiphos_interactive_qrom_seeded_unlinkability_prob_le` (wire-PK `(ρ, b)`, no `unlinkGenMatAdv`). Non-marker renamed theorems explicitly pinned in `TrustBoundary.lean`. |
| **WS3**: Fable C2 table-programming mismatch in `LiveHop12Witness` | `qrom-c2c3` | **PARTIAL** / **CONDITIONAL** | `LiveHop12Witness` (`LiveCapstone.lean:2212`: `probSameStart`, `εTable13`, `hεTable13`, `hTable13`, `probFfpEnd`, `εTable32`, `hεTable32`, `hTable32`), `legacy_liveHop12_c2_gap_unsat` (`:4035`), `legacy_liveHop12_c2_gap_hyps_sat` (`:4160`) | **Counterexample mechanized & anti-vacuity witnessed:** `legacy_liveHop12_c2_gap_unsat` uses distributional hypotheses (repaired after `auditor-wave10` caught pointwise `hacc1 ∧ hacc3` vacuity; satisfiability witnessed for all `m ≥ 3` by a concrete `2`-query adversary in `legacy_liveHop12_c2_gap_hyps_sat`) to refute the `9366914`/`654844b` statistical-only chain between `honestGame1Tables` and `honestGame3Tables`. **Fix:** separated into explicit nonnegative `εTable13` and `εTable32` added to `liveHop12Bound` / `compBit` (outside `liveQromStatOverhead`). **Still OPEN:** `εTable13` and `εTable32` are unreduced (not bounded by OW-CPA/MLWR in Lean); `W12` is not eliminated. |
| **WS4**: Pin `ffpGame` to `CanonicalMFfpNgGame` & tighten C3 / Carbon 3.1 | `qrom-c2c3` | **PARTIAL** / **CONDITIONAL** | `canonicalMFfpNgGameOfCfg` (`LiveCapstone.lean:2156`), `canonicalMFfpNgGameOfCfg_alg`, `canonicalMFfpNgGameOfCfg_keyDist_w`, `LiveHop12Witness.ffpGame` (`:2437`), `c1_ffpGame_pinned_eq` (`InhabitanceTests.lean:1441`) | **Closed structurally:** witness-chosen `ffpGame`, `PubData`, `SecData`, and `kdfG`/`kdfH`/`kdfAgree` removed from `LiveHop12Witness`; `ffpLink` and `hFfpInd` pinned directly to `(canonicalMFfpNgGameOfCfg cfg).toGame`, and `hKdfStart`/`hKdfEnd` pinned directly to `programHKdf`/`ctx.hKdf`. **Still OPEN / witness-chosen:** `kdfAlg`/`kdfProj` (typed with `A.qRO .H_KDF`), `intOtherDecap`/`intRealDecap`, `diffOtherDecap`/`diffRealDecap`, `extSpecs`/`extFinalSteps`/`extProj`/`extInit`, `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand`, plus unreduced `εTable13`/`εTable32`. |
| **Caller updates & regression tests** (`SideChannelBridge.lean`, `InhabitanceTests.lean`) | `callers-tests` | **CLOSED** (`c1` **RE-SCOPED**) | `leakage_augmented_qrom_ind_cca2_prob_le` (`SideChannelBridge.lean:918`), `kopis768_honest_live_qrom_inst` (`InhabitanceTests.lean:712`), `c1Hop12Witness` (`:1110`), `c1_ffpGame_pinned_eq` (`:1441`), `c1_live_hop12_inst` (`:1450`), `c1_honest_live_qrom_inst` (`:1462`), `canonicalWeakFfp_recorded_hybrid_q1_inst` (`:2551`) | Callers updated for `ffpGame` pinning, `εTable13`/`εTable32`, `hMsgComplete` removal, and `live_hop12_conditional_prob_le`. **`c1` stays honestly labeled a `qD = 0` structural smoke test**; no non-degenerate `qD ≥ 1` `LiveHop12Witness` exists. Non-degenerate `qD = 1` component test remains `canonicalWeakFfp_recorded_hybrid_q1_inst`. |
| **Trust surface, pins & honest docs** | `trust-docs` | **CLOSED** | `Xiphos/TrustedDefs.lean`, `Xiphos/TrustBoundary.lean`, `docs/wave10-status.md`, `docs/audit-report.md`, `docs/xiphos-security-analysis.md` | `TrustedDefs.lean` separates Headline (Classical ROM selective hybrid confidentiality + experimental U-12 & Wire-PK Unlinkability) from Conditional QROM Sub-Reductions; `TrustBoundary.lean` explicitly pins all non-marker renamed theorems and new Wave 10 declarations; docs aligned with zero stale renamed symbols and zero `/Users/` paths. |

### Carried-Forward Wave 9 Items (Unchanged in Wave 10)

| Item | Status | Summary |
|---|---|---|
| CF-02 `hOwStep` (hop 2.25 → 2.5) | **CLOSED** | Proved internally by `live_game225_to_game25_ow_le`; `liveOwStepBound_le_owCpa_sqrt` reduces to seeded OW-CPA. |
| `hMatchCap` (`matchCap = 1`) & `honestCtCollProb` | **CONDITIONAL** | `colliding_pke_simCandSsSet_ge_two` disproves unconditional `matchCap = 1`. `honestCtCollProb` remains in `compBit`. |
| DFR numbers (`2⁻¹³⁶`/`2⁻¹⁶⁵` vs `2⁻¹³¹`/`2⁻¹⁵⁹`) | **RE-SCOPED** / **PARTIAL** | `Kopis.DFR` proves conditional fixed-message single-key `2⁻¹³¹`/`2⁻¹⁵⁹` (union-bounded over `10⁶` keys to `2⁻¹¹¹`/`2⁻¹³⁹`), *not* `pkeMaxKeyDfr` or `2⁻¹³⁶`/`2⁻¹⁶⁵` (external assumptions). |
| CF-08 Assumption A4 spreadness | **PARTIAL** / **CONDITIONAL** | Legacy `FixedKeySeededSpreadAssumptionA4` disproved for all `γ > 0` at `pk = ⟨0, 0⟩` (`not_fixedKeySeededSpreadAssumptionA4_of_pos`). Repaired `AdmissibleKeySeededSpreadAssumptionA4` remains unproved for real Kopis. |
| CF-04 Game 0 ↔ `DeferredOrderDecap` bridge / `H_kg` / seeded MLWR | **CLOSED** (links, result-only) / **CONDITIONAL** (`H_kg`, seeded MLWR) | `decapU12Game0Comp_ofPrimitives_runTables_eq_deferredOrderDecap` proves result equality only (output independent of fallback `z`; not CT or dummy-execution evidence; U-12 is experimental, not draft-compliant); deterministic `H_kg` and `seededMlwrAdvantage` remain explicit assumptions. |
| CF-06 & CF-10 Wire-PK `(ρ, b)` unlinkability | **CLOSED** (wire-PK, no-coll) / **RE-SCOPED** (legacy matrix-only) | `adaptive_seeded_unlinkability_prob_le` and QROM seeded capstones expose wire-PK `(ρ, b)` directly (equal seeds discarded in QROM `probQromGuessNoColl`, wallet-`0` priority in `probQromGuessRaw`, fixed `baseTables` and `sched`); concrete classical capstones `xiphos{768,1024}_unlinkability_capstone` (`Capstones.lean:643-648,696-701`) retain matrix-only views (`const_genMat_hides_seed_from_matrix_view`). |
| CF-09 Shallow CT trace model (`CTComp` / `Stage1LeafCTContracts`) | **PARTIAL** / **RE-SCOPED** | `isCT_pure_accepts_secret_branch` and `vacuous_empty_contracts_leak_nil` witness model boundaries; `Stage1LeafCTContracts` are external per-leaf hardware/compiler assumptions. |
| CI gates (M-8) | **CLOSED** (snapshot-pinned) | Pinned full action SHAs + tracked `vectors/xiphos768.json` with `--require-ref` (see §5 limits). |

---

## 2. Residual-Assumptions Ledger

### 2.1 Headline: Classical ROM Selective Hybrid Confidentiality + Experimental U-12
- `Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_prob_le`
- `Xiphos.Capstones.xiphos{768,1024}_unified_rom_capstone_of_dfr`
- `Xiphos.Capstones.xiphos{768,1024}_unified_rom_capstone`

| Hypothesis / Term | Exact Lean Role / Statement | Known Satisfiable? |
|---|---|---|
| Selective challenge | `(pt0, pt1, challengeIdx, epkStar)` fixed in `UnifiedConfig.cfg` (not adaptively chosen) | Yes (scope restriction) |
| Independent `(s, matSeed, z)` | `unifiedGame0Dist` samples `s, matSeed, z` independently rather than invoking deployed `H_kg` (`kopis_idealHkg_to_modelKeyDist_le` bridges idealized `H_kg` via `samplerDistAdvantage`) | Yes (idealized `H_kg` assumed) |
| `mlwrAdvantage` / `seededMlwrAdvantage` | One-shot `M`-block key-gen and `1`-block enc Decision-MLWR (seed-visible in `ofSeeded` configs; `768M` / `1024M` scalar samples) | Computational assumption |
| `samplerDistAdvantage` (`genSecret`) | XOF distinguishing advantage between `genSecret : T.FoRand → EncSecret` and `encSecretDist` | Computational assumption |
| `hDFR` over `pkeMaxKeyDfr` | Key-averaged `E[max_{j,m} Pr_r[Fail]] ≤ 2^-dfrExp`; **`2⁻¹³⁶` (768) and `2⁻¹⁶⁵` (1024) are external unproved assumptions**, not derived from `Kopis.DFR` | Assumed (unbridged to `Kopis.DFR`) |
| `hSpread` (`γ`) | Byte-level ciphertext collision bound (`AdmissibleKeySeededSpreadAssumptionA4` bridges to it, unproved for real Kopis; legacy A4 disproved at `pk = ⟨0, 0⟩`) | Assumed (not proved for Kopis) |
| `aeadIndCpaAdvantage`, `aeadIntCtxtAdvantage`, `ε_aead` | Symmetric AEAD one-time IND-CPA, one-ct INT-CTXT, and unqueried-key integrity | Computational assumption |
| `mat_seed` secrecy (F-01) | Secret key not reused with plain Kopis (`DOMSEP_KGEXPAND = 0x01`) | Required precondition |
| Arithmetic conjuncts `2⁻⁸²/2⁻⁶⁶`, `2⁻¹¹¹/2⁻⁹⁵` | Config-independent ROM+DFR arithmetic checks excluding `γ`, AEAD, `genSecret`, and MLWR | Pure arithmetic (under assumed `dfrExp`) |

### 2.2 Headline: Wire-PK `(ρ, b)` Unlinkability (Classical ROM & QROM; QROM equal seeds discarded, fixed `baseTables` / `sched`)
- Classical: `Xiphos.Security.adaptive_seeded_unlinkability_prob_le`
- QROM: `Xiphos.QROM.xiphos_interactive_qrom_seeded_unlinkability_prob_le`
- QROM capstones (rewired in Wave 10): `Xiphos.QROM.Capstones.xiphos{768,1024}_qrom_unlinkability_capstone`

| Hypothesis / Term | Exact Lean Role / Statement | Known Satisfiable? |
|---|---|---|
| `mlwrAdvantage (cfg.ofSeeded genMat) (M + 1)` | Two one-shot `(M+1)`-block **seeded** Decision-MLWR advantages (`768,000,768` / `1,024,001,024` scalar samples) | Computational assumption |
| `baseTables` & fixed `sched` (QROM only) | Non-`H_div` tables and unprogrammed `H_div` rows fixed to `baseTables`; no full shared-table collision game; `sched` fixed before `UnlinkabilityView` (`initStateOf`, unitaries, and `outProjOf` may depend on the view; `qD = 0`, so there is no `queryExtractOf` or decapsulation transcript) | Model scope |
| `mat_seed` secrecy (F-01) | Classically charges `(2 * q_div + 1)/\|Seed\|`. In QROM, `probQromGuessRaw` gives wallet `0` priority on `ms0 = ms1` (with no `1/\|Seed\|` term), while `probQromGuessNoColl` scores `ms0 = ms1` as `0` and picks up `1/\|Seed\|` via `unlink_seeded_coll_step_le` (plus `4 * q_div / √\|Seed\|`), not a full shared-table collision game; assumes no external `mat_seed` leak | Required precondition |
| Legacy matrix-only capstones (`xiphos{768,1024}_unlinkability_capstone`, `xiphos_interactive_qrom_unlinkability_prob_le`) | Additionally carry `genMatDistAdvantage` / `unlinkGenMatAdv` because they hide `ρ` behind `genMat ρ` (`const_genMat_hides_seed_from_matrix_view`) | Computational assumption |

### 2.3 Conditional QROM Sub-Reductions (NOT Headline; requires `0 < qRO .H_FO + qRO .H_ss`, fixed `sched`, projected `DecapQuery`)
- `Xiphos.QROM.live_hop12_conditional_prob_le` (`LiveCapstone.lean:2475`)
- `Xiphos.QROM.honest_live_qrom_ind_cca2_u12_prob_le` (`LiveCapstone.lean:3498`)
- `Xiphos.QROM.Capstones.xiphos{768,1024}_live_qrom_ind_cca2_u12_conditional_of_hop12` (`QROM/Capstones.lean:311,347`)

| Hypothesis / Term | Exact Lean Role / Statement | Known Satisfiable? |
|---|---|---|
| Positive query premise `0 < qRO .H_FO + qRO .H_ss` | Required by `honest_live_qrom_ind_cca2_u12_prob_le` and `leakage_augmented_qrom_ind_cca2_prob_le` (stripped adversary). Note `reducedLiveHop12_q0_witness_exists` (Wave 12) has `qRO = 0` and does **not** satisfy it | Required premise |
| `W12 : ∀ b, LiveHop12Witness ...` | Carries `pkHashNoColl`, real sampled `hKdf`, `ffpGame := canonicalMFfpNgGameOfCfg cfg`, `kdfG`/`kdfH` pinned to `programHKdf`/`ctx.hKdf`, and explicit `εTable13`/`εTable32` gaps. **Still witness-chosen (C3):** `kdfAlg`/`kdfProj`, `intOtherDecap`/`intRealDecap`, `diffOtherDecap`/`diffRealDecap`, `extSpecs`/`extFinalSteps`/`extProj`/`extInit`, `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand`. | Only `qD = 0` smoke test `c1Hop12Witness` exists; **no non-degenerate `qD ≥ 1` witness constructed** |
| `εTable13`, `εTable32` | Explicit nonnegative gaps separating programmed `honestGame1Tables` from unprogrammed `honestGame3Tables` (Fable C2). Placed inside `liveHop12Bound` / `compBit`, **outside** `liveQromStatOverhead`. | **Unreduced** (not bounded by OW-CPA/MLWR in Lean) |
| `matchCap` / `hMatchCap` | Bounds `(simCandSsSet ...).card ≤ matchCap` over all samples, `hFO` tables, and non-challenge `q`. `matchCap = 1` is disproved for colliding PKEs (`colliding_pke_simCandSsSet_ge_two`). | Conditional on PKE non-collision / assumed `matchCap` |
| Unbounded `liveSimOracleFull` & fixed `msgEnum` | Unused decorative `hMsgComplete` dropped in Wave 10; theorems hold for any fixed `msgEnum : List T.Msg`. Empty `msgEnum = []` rejects every simulated decapsulation; faithful simulation requires a complete `msgEnum`. | Computational-model scope (unbounded brute-force simulator) |
| `honestCtCollProb` & `liveOwStepBound` | Inside `compBit` (excluded from `liveQromStatOverhead`); `liveOwStepBound` reduces to seeded OW-CPA (`liveOwStepBound_le_owCpa_sqrt`). | Computational / collision assumptions |
| `δInd` & `mFfpNgBitGuessAdv` | Fixed-candidate premise `∀ c, Pr_sec[Fail] ≤ δInd` (distinct from `pkeMaxKeyDfr`); `2⁻¹³⁶`/`2⁻¹⁶⁵` in `_stat_overhead_arith` / `_vs_hhk17_conditional_arith` / `canonical_mFfpNg_kopis_no_cliff` are **external unproved assumptions**. | External assumption |
| `γ`-spreadness (`γ ≤ 255`) | `kopis{768,1024}_randmat_cbd_helper` is a random-matrix CBD helper only and does **not** prove fixed-key `H_FO`-seed spreadness (`AdmissibleKeySeededSpreadAssumptionA4`). | External assumption |
| `samplerDistAdvantage`, `mlwrAdvantage (ofSeeded)`, `aeadIndCpaAdvantage`, `aeadIntCtxtAdvantage`, `εFresh` | Option 2 XOF, seed-visible Decision-MLWR, and symmetric AEAD assumptions. | Computational assumptions |
| Selective challenge & independent `(s, matSeed, z)` | Fixed `(pt0, pt1, challengeIdx, epkStar)` in `HonestQromConfig`; idealized `H_kg`. | Scope restriction / assumption |

### 2.4 Leakage-Augmented ROM & QROM Transfer
- `Xiphos.Leakage.leakage_augmented_rom_ind_cca2_prob_le`
- `Xiphos.Leakage.leakage_augmented_qrom_ind_cca2_prob_le` (`SideChannelBridge.lean:918`)

| Hypothesis / Term | Exact Lean Role / Statement | Known Satisfiable? |
|---|---|---|
| `contracts : Stage1LeafCTContracts T` | External per-leaf constant-time trace assumptions (`SHAKE256`, `BLAKE2b`, `ChaCha20-Poly1305`, `genMat`/`genSecret`, bit-packers). Empty contracts emit `[]` (`vacuous_empty_contracts_leak_nil`). | External hardware/compiler assumption |
| Shallow `CTComp` / `IsCT` model | Tracks *only* explicitly emitted `LeakEvent`s (`isCT_pure_accepts_secret_branch`). Does **not** verify compiled Rust/LLVM machine code. | Scope boundary |
| Inherits underlying game hypotheses | ROM transfer inherits §2.1; QROM transfer inherits §2.3 (including `W12`, unreduced `εTable13`/`εTable32`, and `hMatchCap`). | Same as §2.1 / §2.3 |

---

## 3. Attempted and Not Achieved

1. **Internal elimination of `LiveHop12Witness` / C3 witness-chosen fields:** `ffpGame` and `kdfG`/`kdfH` were pinned structurally in Wave 10, but `kdfAlg`/`kdfProj`, `intOtherDecap`/`intRealDecap`, `diffOtherDecap`/`diffRealDecap`, `extSpecs`/`extFinalSteps`/`extProj`/`extInit`, and `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand` remain witness-chosen rather than compiled from `A` and `cfg.alg`.
2. **Reduction of Fable C2 table-programming gaps (`εTable13`, `εTable32`):** Separated honestly outside `liveQromStatOverhead` (with old statistical-only gap disproved by `legacy_liveHop12_c2_gap_unsat`), but not reduced to OW-CPA / Decision-MLWR in Lean.
3. **Non-degenerate `qD ≥ 1` live QROM witness:** `c1_honest_live_qrom_inst` stays a `qD = 0` structural smoke test. (`c2Adv` fails `0 < qFO + qss` and has zero PKE failure rate, so constructing a witness from it would not be genuine.) Component-level `qD = 1` witness remains `canonicalWeakFfp_recorded_hybrid_q1_inst`.
4. **Replacing unbounded brute-force `liveSimOracleFull`:** Unused `hMsgComplete` was dropped, but `liveSimOracleFull` still searches `msgEnum × Fin M` over a total `H_FO` table. Both external repos surveyed in [wave10-external-qrom-survey.md](wave10-external-qrom-survey.md) show the path to eliminate this in Wave 11 (SXY18/JZCWM18 implicit `H_q(ct)` + Zhandry `2q`-wise polynomial simulation).
5. **Proof of `pkeMaxKeyDfr` / `δInd ≤ 2⁻¹³⁶ / 2⁻¹⁶⁵` or `AdmissibleKeySeededSpreadAssumptionA4` for real Kopis:** Unchanged from Wave 9 (`Kopis.DFR` proves conditional fixed-message `2⁻¹³¹`/`2⁻¹⁵⁹`, union `2⁻¹¹¹`/`2⁻¹³⁹`; repaired A4 unproved).
6. **Live execution of Rust prototype / LLVM CT verification in CI:** CI verifies the tracked `vectors/xiphos768.json` snapshot (SHA-256 pinned), not live Rust compilation or LLVM/hardware constant-time checks.

---

## 4. Summary of External QROM Survey ([wave10-external-qrom-survey.md](wave10-external-qrom-survey.md))

- **`spitters/CatCrypt-core`** (`8c0a0cc86699fcd02c455d4f8392cf48868caf66`, MIT, Lean `v4.37.0`, `-E hasSorry`): proves single-key FIPS 203 FO⊥̸ QROM IND-CCA (`mlkem512_qindcca_fips_two_pow`, `mlkem512_qindcca_prf_two_pow[_136]`, `MLKEM768QROM`, `MLKEM1024QROM`) with classical decap, proved semi-classical O2H (`4√(q·Pr[Find])`), `√δ` failure loss, no hop witness struct, implicit `H_q(c)` + Zhandry `2q`-wise polynomial simulation, and key-averaged `collWeight` (`≤ 2⁻¹³⁷` / `2⁻⁷¹` / `2⁻⁶⁹⁴`, replacing worst-case `γ`-spreadness). Source audit caught `native_decide` in `CorrectnessCompressed.lean:661` (reaches `MLKEM768QROM` and `MLKEM512QROMNumericWitness`, *not* `MLKEM512QROMNumeric` or `CollisionSpreadIdeal`).
- **`kpdemetriou/gamgee`** (`76326b990de7bc3c0ccc9f9f71d6579b6b72e17b`, MIT, Lean `v4.37.0-rc1`): 0 `sorry`/`admit`/`axiom`/`native_decide`/`@[csimp]` in `GamgeeProof/` (excl. comparator `Claims.lean`) and `GamgeeRustProof/`. Proves generic salted FO⊥̸ QROM IND-CCA `qIndCcaBound_polyBSim` with zero hop hypotheses, linear-in-`δ` failure term (`8(qG+qD+1)²δ + 8(qG+1)²δ` matching **key-averaged** `DeltaCorrect`), `seededProgramming`, and `2q`-wise polynomial simulation (`polyBSim`).
- **Top Wave 11 takeaways (no external code vendored; toolchain mismatch):** (1) adopt `collWeight` to replace worst-case `γ`-spreadness on collision hops; (2) adopt `absDiff_sum_ite_triangle_le` for subset-masked resampling; (3) adopt SXY18/JZCWM18 implicit `H_q(ct)` + Zhandry `2q`-wise polynomial simulation (handling Xiphos's multi-key cross-collisions and U-12 check) to eliminate `liveSimOracleFull` and `LiveHop12Witness`; (4) keep `gamgee`'s key-averaged `goodCoinsIn`/`goodCoinsOut` in reserve if `M-FFP-NG`'s fixed-candidate vs. key-averaged gap remains open.

---

## 5. Exact CI Guarantees & `TrustBoundary.lean` Diff

### CI Gates (All Passing)
1. **Pinned GitHub Actions** (`.github/workflows/lean.yml`): `actions/checkout@11d5960a326750d5838078e36cf38b85af677262` (`v4.4.0`), `leanprover/lean-action@841eaf6e2f0625d0822542fb7d8c2ebde453927c` (`v1.8.0`).
2. `lake build --wfail Xiphos MetaCheck CensusCheck`: **PASS** (`3,104` jobs, 0 errors, 0 warnings).
3. `./scripts/check_endpoint_census.sh`: **PASS** (`208 endpoint declaration(s), all pinned.`).
4. `./scripts/check_csimp_census.sh`: **PASS** (`0 csimp declaration(s), all covered.`).
5. `./scripts/check_no_umbrella_imports.sh`: **PASS** (0 violations).
6. `./scripts/check_build_coverage.sh`: **PASS** (`3 target(s)`, `54 module(s), all covered`).
7. `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref`: **PASS** (`EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`).

*(Limits unchanged from Wave 9: CI checks the committed `vectors/xiphos768.json` snapshot rather than compiling `ref/`; non-marker declarations like `_arith`, `_helper`, `_conditional_of_hop12` are checked only because they are **explicitly pinned** in `Xiphos/TrustBoundary.lean`; census guards accidental drift, not a hostile committer.)*

### `Xiphos/TrustBoundary.lean` Pin Diff (`654844b` → Wave 10)
- **Before (`654844b`):** `736` pins (`542 assert_axioms` [`T0=103, T1=79, T2=360`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`).
- **After (Wave 10):** **`751` pins** (`557 assert_axioms` [`T0=104, T1=77, T2=376`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`).
- **Removed (13 — all renamed):** `kopis{768,1024}_qrom_spread_bridge`, `xiphos{768,1024}_live_qrom_ind_cca2_u12_capstone` (`QROM.Capstones` + `TrustedDefs`), `xiphos{768,1024}_qrom_finite_security` (`QROM.Capstones` + `TrustedDefs`), `xiphos768_hhm22_escapes_hhk17_cliff_capstone` (`QROM.Capstones` + `TrustedDefs`), `live_hop12_zero_residual_prob_le`.
- **Added (28 — 13 renamed replacements + 15 new pins):**
  - Renamed replacements (13): `kopis{768,1024}_randmat_cbd_helper`, `xiphos{768,1024}_live_qrom_ind_cca2_u12_conditional_of_hop12` (`QROM.Capstones` + `TrustedDefs`), `xiphos{768,1024}_qrom_stat_overhead_arith` (`QROM.Capstones` + `TrustedDefs`), `xiphos768_hhm22_vs_hhk17_conditional_arith` (`QROM.Capstones` + `TrustedDefs`), `live_hop12_conditional_prob_le`.
  - New `QROM` / test pins (7): `canonicalMFfpNgGameOfCfg`, `canonicalMFfpNgGameOfCfg_alg`, `canonicalMFfpNgGameOfCfg_keyDist_w`, `LiveHop12Witness.ffpGame`, `legacy_liveHop12_c2_gap_unsat`, `legacy_liveHop12_c2_gap_hyps_sat`, `Meta.InhabitanceTests.c1_ffpGame_pinned_eq`.
  - New `TrustedDefs` alias pins (8): `canonicalMFfpNgGameOfCfg`, `kopis{768,1024}_randmat_cbd_helper`, `legacy_liveHop12_c2_gap_unsat`, `legacy_liveHop12_c2_gap_hyps_sat`, `live_hop12_conditional_prob_le`, `xiphos{768,1024}_qrom_unlinkability_capstone`.
