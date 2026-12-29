# Wave 11 Status & Residual-Assumptions Ledger (`wave11-qrom-redesign`, base `39550b4`)

This document is the authoritative status ledger for Wave 11 (`wave11-qrom-redesign`, base commit `39550b4`). It extends [wave10-status.md](wave10-status.md) with the new witness-free implicit-`H_q(ct)` QROM stack, Zhandry `2q`-wise polynomial simulation, subset-masked resampling, and unconditional Kopis `collWeight` bounds.

**Headline scope (unchanged, zero regressions):**
- **Headline theorems (Tier 1):** **Classical-ROM IND-CCA2 + Berik U-12** (`xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone*`) and **wire-PK `(ρ, b)` unlinkability** (`adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le`, `xiphos{768,1024}_qrom_unlinkability_capstone`). Zero files defining or proving these theorems were modified.
- **Wave 11 live QROM stack (Tier 2 — witness-free structural closure, conditional on explicit PKE/AEAD/spread/DFR hypotheses):** `honest_implicit_hq_ind_cca2_u12_prob_le`, `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le`, `probImplG3_bitVecPolyOracle_eq`, `leakage_augmented_implicit_hq_ind_cca2_u12_prob_le`, and `leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le`.
- **Is `LiveHop12Witness` gone?** **Yes on the new `ImplicitHq` QROM path** — `Xiphos/QROM/ImplicitHq.lean` has **zero** code references to `LiveHop12Witness`, `liveSimOracleFull`, `hMsgComplete`, `hMatchCap`, `εTable13`, or `εTable32`, and neither do the new `leakage_augmented_implicit_hq_*` theorems. **`Xiphos/QROM/LiveCapstone.lean` is intentionally retained** (not deleted) to preserve the Wave 9–10 mechanized counterexamples (`legacy_liveHop12_{kdf_mismatch,coll_drop,c2_gap}_unsat`, `legacy_liveHop12_c2_gap_hyps_sat`, `colliding_pke_simCandSsSet_ge_two`), `HonestMlwrBridge`, and the legacy `liveQromStatOverhead` comparison (`xiphos{768,1024}_qrom_stat_overhead_arith`).

> **Verification snapshot:** `lake build --wfail Xiphos MetaCheck CensusCheck` **PASS** (`3,187` jobs, 0 errors, 0 warnings); `endpoint census: 231 endpoint declaration(s), all pinned.`; `csimp census: 0 csimp declaration(s), all covered.`; `build surface: 3 target(s), lakefile.toml and .github/workflows/lean.yml agree.`; `build coverage: 59 module(s), all covered by the default targets.`; `check_no_umbrella_imports.sh` **PASS**; `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref` **PASS** (`EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`). `Xiphos/TrustBoundary.lean`: **`858` pins** (`664 assert_axioms` [`T0=104, T1=77, T2=483`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`; **`0` removed, `+107` added** vs. `39550b4`). Mutation suite: **`21/21 KILLED`, `0 SURVIVED`** (`17/17` across `Resampling`/`CollWeight`/`PolyOracle`/`ImplicitHq` + `4/4` on `section GoodCoinsHybrid`). All headline and new Wave 11 declarations use standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

---

## 1. Per-Workstream Status Table

Allowed statuses: `CLOSED`, `CONDITIONAL`, `PARTIAL`, `OPEN`.

| Workstream / Item | Commit | Status | Justifying Lean Declaration(s) & `file:line` | Notes / Caveats |
|---|---|---|---|---|
| **P0 Part A**: Zhandry `2q`-wise polynomial oracle simulation & Riesz–Bernstein `goodCoins` | `2567bf4` | **CLOSED** | `KWiseUniform`, `kWiseUniform_iff_inj`, `polyOraclePMF_kWiseUniform`, `galoisFieldToBitVec_isRegularMap`, `bitVecPolyOraclePMF_kWiseUniform`, `simPerfect_of_kWiseUniform`, `simPerfect_xorOracle_of_kWiseUniform`, `simPerfect_xiphos_multi_of_kWiseUniform`, `simPerfect_with_classical_service_of_kWiseUniform`, `poly_step_bound_of_bounded`, `goodCoins_distinguish_prob_le`, `goodCoins_poly_bound_prob_le`, `goodCoins_bitVec_poly_bound_prob_le` (`Xiphos/QROM/PolyOracle.lean`) | Built from scratch in Lean `v4.35.0` (MIT-inspired; no external code vendored, zero `native_decide`). `KWiseUniform` uses the non-vacuous `Finset` form; `poly_step_bound_of_bounded` proves `|p(1) - p(0)| ≤ (3/2) d² δ` via Riesz trigonometric interpolation. |
| **P0 Part B**: SXY18/JZCWM18 implicit `H_q(ct)` + multi-key cross-collisions + U-12 AEAD/div check | `44a5351` | **CLOSED** (structural) / **CONDITIONAL** (explicit PKE/AEAD/spread/DFR hypotheses) | `hSsSlot_injective`, `hSsOfQ_uniform_eq`, `avg_hSsOfQ_eq`, `implicitHqRecordedOracle_eq_validHq_of_good`, `impl_game0_to_game1a_prob_le`, `impl_game1a_to_game1b_prob_le`, `impl_game1b_to_game1c_eq`, `impl_game1c_to_game1d_prob_le`, `impl_game1d_to_game1e_prob_le`, `impl_game1e_to_noXStar_prob_le`, `probImplG3_eq_game3Gen`, `impl_hop3_genSecret_prob_le`, `impl_hop34_mlwr_prob_le`, `impl_game4_aead_indCpa_prob_eq`, `honest_implicit_hq_ind_cca2_u12_prob_le` (`Xiphos/QROM/ImplicitHq.lean`) | **Eliminates `liveSimOracleFull`, `hMsgComplete`, `hMatchCap`, `εTable13`, `εTable32`, and `LiveHop12Witness` completely** on this path. Handles multi-key cross-collisions unconditionally (`hSsSlot_injective` recovers `(msg, cth)` via `pkeDecrypt` + `H_ct`) and enforces U-12 `extractDiv` / published-key `D_FO` check (`implicitHqRecordedOracle`). All 6 explicit adversaries (`implOwCpaAdversary`, `implIntCtxtAdversary`, `implGame3GenSecretDist`, `implGame34KeysDist`, `implGame34CtDist`, `implAeadIndCpaAdv`) contain zero `∃` and leak no secrets. **Caveat:** `badFo` `√(2·εDfr)` term exceeds `1` at `q ≥ 2⁴⁸` (improved by `goodCoins` below). |
| **P0 Wiring (`ImplicitHqPoly`)**: Exact `0`-loss Zhandry `2q`-wise replacement on Game 3 / Game 4 + `Resampling`–`CollWeight` bridges | M4 | **CLOSED** | `isIndPoly_g3_{hDiv,hFb,hSs,hKdf,hQ,hCt}`, `implSampleRunPoly_eq`, `probImplG3_poly_eq`, `probImplG3_eq_poly_expect`, `implGame34{Keys,Ct}DistPoly_eq`, `implAeadIndCpaAdvPoly_game_eq`, `probImplG3_bitVecPolyOracle_eq`, `abs_pmf_tsum_sub_ite_mask_collWeight_le`, `kopis{768,1024}_resampling_collWeight_error_bound` (`Xiphos/QROM/ImplicitHqPoly.lean`) | Replaces **6 of 7** Game 3/4 random oracles (`H_div` at `2·q_div`, `H_fb` at `2·q_fb`, `H_ss` at `2·q_ss`, `H_KDF` at `2·(q_KDF+qD)`, `H_q` at `2·(q_ss+qD)`, `H_ct` at `2·(q_ct+M·q_ss)`) with `0` error. `H_pk` stays uniform for the `pkHashNoCollPub` guard; `H_FO` stays compressed (`D_FO`). |
| **P0/P2 Tightening (`GoodCoinsHybrid`)**: Linear-in-`δ` DFR bound (`48·M·(q_FO+q_ss)²·εDfr`) | M4 | **CLOSED** (at 3 of 4 regimes) / **PARTIAL** (`768` `q=2⁶⁴` & `Qct³` `q=2⁶⁴`) | `implicitHqGoodCoinsPerBitBound`, `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le`, `honest_implicit_hq_goodCoins_nondegenerate_qD1_inst` (`Xiphos/QROM/ImplicitHq.lean:18374,18418,18765`) | Replaces `√(2·εDfr)` with linear-in-`δ` `48·M·(q_FO+q_ss)²·εDfr` (`M` linear, not squared!) via `PolyOracle.poly_step_bound_of_bounded`. Drops `badFo` DFR by `2^62.92` (`768`) / `2^77.42` (`1024`). See §2 numerical table: strictly `< 1` at `768 q=2⁴⁸`, `1024 q=2⁴⁸`, and `1024 q=2⁶⁴`; `768 q=2⁶⁴` stays `2^+19.52 > 1` (OPEN) and `Qct³` stays `2^+2.79 > 1` at `q=2⁶⁴` (OPEN). |
| **P0 Leakage Transfer**: Witness-free interactive-QROM zero-leakage transfer | M4 | **CLOSED** (structural) / **CONDITIONAL** (`Stage1LeafCTContracts`) | `leakage_augmented_implicit_hq_ind_cca2_u12_prob_le`, `leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le` (`Xiphos/Leakage/SideChannelBridge.lean:979,1013`) | Eliminates `LiveHop12Witness` / `liveSimOracleFull` from QROM leakage transfer; inherits external `Stage1LeafCTContracts` and the `ImplicitHq` spread/DFR/AEAD hypotheses. |
| **P1.1**: Key-averaged `collWeight` & unconditional Kopis bounds | `2890d5d` | **CLOSED** (uniform-`A` `collWeight`) / **OPEN** (fixed-key seeded A4) | `collProb`, `pairCollProb`, `coinSpreadWeight_eq_collWeight`, `pairCollWeight_le_collWeight`, `collWeight_le_of_isSpread`, `collWeight_le_of_admissible_and_bad`, `kopis_collWeight_prob_le`, `kopis768_collWeight_error_bound`, `kopis1024_collWeight_error_bound`, `kopis768_pairCollWeight_error_bound`, `kopis1024_pairCollWeight_error_bound`, `kopis1024_id_mat_vecBPrime_const` (`Xiphos/Kopis/CollWeight.lean`) | Unconditional (zero MLWR, zero `native_decide`) shared-`A` Kopis bounds: `≤ 2⁻¹⁴³⁵` (768) and `≤ 2⁻¹⁷¹⁷` (1024) via `t = X - 1`, `t^n = 2·unit`. **Caveat:** `kopis1024_id_mat_vecBPrime_const` proves even the invertible identity matrix `I` collapses `compressToR10` on all of `cbdSecretPMF xiphos1024Params`. Does **not** discharge `AdmissibleKeySeededSpreadAssumptionA4`. |
| **P1.2**: Subset-masked resampling triangle (`absDiff_sum_ite_triangle_le`) | `2890d5d` | **CLOSED** | `ennAbsDiff`, `absDiff_sum_ite_triangle_le`, `absDiff_tsum_ite_triangle_le`, `absDiff_sum_ite_mask_le`, `pmf_absDiff_ite_triangle_le`, `pmf_bind_absDiff_ite_triangle_le`, `abs_pmf_tsum_sub_ite_mask_le`, `abs_pmf_tsum_sub_of_goodCoins_le`, `absDiff_resample_coord_le`, `abs_pmf_resample_coord_le`, `resampling_fin2_tight_example` (`Xiphos/QROM/Resampling.lean`) | Uses `ennAbsDiff := max (a - b) (b - a)` (no truncated-subtraction bug) and keeps `μ x` weight explicit on `¬ p`. |
| **Structural `qD = 1` satisfiability witnesses** | `44a5351`, M4 | **CLOSED** (satisfiability only) | `honest_implicit_hq_nondegenerate_qD1_inst`, `honest_implicit_hq_goodCoins_nondegenerate_qD1_inst` (`Xiphos/QROM/ImplicitHq.lean:18639,18765`) | Concrete `M = 2, m = 1, qD = 1, q_FO = 1, q_KDF = 1`, published + unpublished diversifiers, MAC-checked AEAD, zero manual witness struct. Uses `LinearMap.id` (`|LHS| = 0`), so it witnesses joint hypothesis satisfiability, not an active distinguishing attack. |
| **Legacy `LiveCapstone.lean` (`LiveHop12Witness` / `liveSimOracleFull`)** | `39550b4` | **CONDITIONAL** (legacy reference only) | `LiveHop12Witness`, `live_hop12_conditional_prob_le`, `legacy_liveHop12_*_unsat`, `xiphos{768,1024}_qrom_stat_overhead_arith` | Retained untouched to keep Wave 9–10 mechanized counterexamples and `liveQromStatOverhead` comparison intact. Superseded structurally by `ImplicitHq.lean`. |
| **Real Kopis fixed-key seeded spreadness (`AdmissibleKeySeededSpreadAssumptionA4`) & worst-case `PublishedKeySpreadBound` / `PublishedKeyDfrBound`** | carried | **OPEN** | `AdmissibleKeySeededSpreadAssumptionA4` (`Xiphos/Kopis/Spread.lean:474`), `PublishedKeySpreadBound`, `PublishedKeyDfrBound`, `SeedAvgUnpubSpreadBound` (`Xiphos/QROM/ImplicitHq.lean`) | `FixedKeySeededSpreadAssumptionA4` remains disproved at `pk = ⟨0, 0⟩`. `PublishedKeySpreadBound` has no `admissiblePk` filter (same `pk = ⟨0, 0⟩` / `A = I` vulnerability on real Kopis unless restricted); `PublishedKeyDfrBound` is worst-case over `(s, rhoOf)` (stricter than `UnifiedROM`'s key-averaged `pkeMaxKeyDfr`, unproved for real Kopis); `SeedAvgUnpubSpreadBound` averages over `(rho, r)` but stays worst-case over `(s, msg, ct)`. |
| **Headline Classical-ROM IND-CCA2 + U-12 & Wire-PK `(ρ, b)` Unlinkability** | `39550b4` | **CLOSED** (unchanged) | `xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone*`, `adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le`, `xiphos{768,1024}_qrom_unlinkability_capstone` | Zero edits, zero regressions, zero deleted pins. Carry same external assumptions documented in [wave10-status.md](wave10-status.md) §2.1–2.2 (`hDFR`, `hSpread`, MLWR, AEAD, `genSecret`, idealized `H_kg`, selective challenge). |

---

## 2. Concrete Numerical Evaluation of `implicitHqGoodCoinsPerBitBound`

Evaluated at `M = 10⁶`, `m = 256`, `γ = 255` (`εSpread = 2⁻²⁵⁵`), `q_FO = q_ss = q_ct = q_pk = q_div = q_fb = q_KDF = q`, excluding computational assumptions (OW-CPA, AEAD INT-CTXT, AEAD IND-CPA, `εFresh`, `genSecret`, seeded Decision-MLWR) and assuming external `εDfr ∈ {2⁻¹³⁶, 2⁻¹⁶⁵}` (**not** proved for Kopis in Lean):

| Term | 768 (`q=2⁴⁸, qD=2³², δ=2⁻¹³⁶`) | 768 (`q=2⁶⁴, qD=2⁴⁰, δ=2⁻¹³⁶`) | 1024 (`q=2⁴⁸, qD=2³², δ=2⁻¹⁶⁵`) | 1024 (`q=2⁶⁴, qD=2⁴⁰, δ=2⁻¹⁶⁵`) |
|---|---|---|---|---|
| `G0 → G1a` (`2(q_div+q_fb)/2¹²⁸ + M(M-1)/2²⁵⁶`) | `2⁻⁷⁸.⁰` | `2⁻⁶².⁰` | `2⁻⁷⁸.⁰` | `2⁻⁶².⁰` |
| `G1a → G1b` (unpub div) | `2⁻⁴⁶.⁰` | `2⁻²².⁰` | `2⁻⁴⁶.⁰` | `2⁻²².⁰` |
| `16·Qct³/2²⁵⁶` (`Qct = q + 2(M+1)q`) | **`2⁻⁴⁵.²¹`** | `2⁺².⁷⁹` (**> 1**) | **`2⁻⁴⁵.²¹`** | `2⁺².⁷⁹` (**> 1**) |
| `144·qD(M+1)/2²⁵⁶` | `2⁻¹⁹⁶.⁹` | `2⁻¹⁸⁸.⁹` | `2⁻¹⁹⁶.⁹` | `2⁻¹⁸⁸.⁹` |
| `G1d → G1e` + `G1e → G1e'` (`(M-1+2qD)·εSpread`) | `2⁻²²².⁰` | `2⁻²¹⁴.⁰` | `2⁻²²².⁰` | `2⁻²¹⁴.⁰` |
| `2·qD·√(2·εSpread)` | `2⁻⁹⁴.⁰` | `2⁻⁸⁶.⁰` | `2⁻⁹⁴.⁰` | `2⁻⁸⁶.⁰` |
| Old `badFo` `√(2·εDfr)` (`ImplicitHq.lean:15465`) | `2⁺⁵⁰.⁴³` (**> 1**) | `2⁺⁸².⁴³` (**> 1**) | `2⁺³⁵.⁹³` (**> 1**) | `2⁺⁶⁷.⁹³` (**> 1**) |
| **New `goodCoins` `48·M·(q_FO+q_ss)²·εDfr`** | **`2⁻¹².⁴⁸`** | `2⁺¹⁹.⁵²` (**> 1**) | **`2⁻⁴¹.⁴⁸`** | **`2⁻⁹.⁴⁸`** |
| `G2b → G2d` (`2qD/2²⁵⁶ + 10q_KDF/2¹²⁸`) | `2⁻⁷⁶.⁷` | `2⁻⁶⁰.⁷` | `2⁻⁷⁶.⁷` | `2⁻⁶⁰.⁷` |
| `3·pkeChallengeDfr` (at `δ`) | `2⁻¹³⁴.⁴` | `2⁻¹³⁴.⁴` | `2⁻¹⁶³.⁴` | `2⁻¹⁶³.⁴` |

*(At `q = 2⁴⁸, qD = 2³², M = 10⁶`, **every** statistical, collision, spread, and DFR term in `implicitHqGoodCoinsPerBitBound` is strictly `< 1` for both Xiphos-768 and Xiphos-1024; at `q = 2⁶⁴`, `Qct³` and `768` `goodCoins` exceed `1` and remain OPEN.)*

---

## 3. Residual Gaps & Open Work

1. **Concrete worst-case vs. key-averaged/admissible hypotheses in `ImplicitHq.lean`:**
   - `PublishedKeySpreadBound` lacks an `admissiblePk` filter (vulnerable to `pk = ⟨0, 0⟩` and Kopis-1024 `A = I` per `kopis1024_id_mat_vecBPrime_const`).
   - `PublishedKeyDfrBound` is worst-case `∀ s rhoOf, pkeMaxKeyDfr ≤ εDfr` (stricter than `UnifiedROM`'s key-averaged `𝔼[pkeMaxKeyDfr]`).
   - `SeedAvgUnpubSpreadBound` averages over `(rho, r)` but remains worst-case `∀ s msg ct`.
   - Real Kopis `AdmissibleKeySeededSpreadAssumptionA4` and `pkeMaxKeyDfr ≤ 2⁻¹³⁶ / 2⁻¹⁶⁵` remain unproved (`Kopis.DFR` gives conditional fixed-message `2⁻¹³¹ / 2⁻¹⁵⁹`).
2. **Asymptotic `M` factors at `q = 2⁶⁴`:**
   - `Qct = q_ct + 2(M+1)q_ss` drives `16·Qct³/2²⁵⁶ = 2⁺²·⁷⁹ > 1` at `q = 2⁶⁴`. Removing `M` from `Qct³` requires bounding `hCt` collisions against `H_FO`-randomness spreadness rather than `hctCompileUpTo` expansion.
   - `48·M·(q_FO+q_ss)²·εDfr` gives `2⁺¹⁹·⁵² > 1` for Xiphos-768 at `q = 2⁶⁴, δ = 2⁻¹³⁶`.
3. **Active `qD ≥ 1` distinguishing test:** `honest_implicit_hq_{,goodCoins_}nondegenerate_qD1_inst` use `LinearMap.id` (`|LHS| = 0`), proving hypothesis satisfiability without an active distinguisher.
4. **Docstring hygiene backlog:** 73 `private` helper defs/lemmas in `section GoodCoinsHybrid` (`ImplicitHq.lean:15587+`) lack docstrings (all public theorems are documented).
5. **External computational / CT assumptions:** `mlwrAdvantage` / `seededMlwrAdvantage`, `samplerDistAdvantage`, `aeadIndCpaAdvantage`, `aeadIntCtxtAdvantage`, `εFresh`, `H_kg` independence, selective challenge, `Stage1LeafCTContracts`, and live Rust/LLVM CT verification remain outside Lean proofs.
6. **`H_pk` in `ImplicitHqPoly.lean`:** stays uniform (not polynomial-simulated) due to the `pkHashNoCollPub` mask; `H_FO` stays compressed (`D_FO`).

---

## 4. Diff, Pin Census, CI Gates & Mutation Suite

### LOC Delta (`39550b4` → Wave 11)
| File | Delta | Role |
|---|---:|---|
| `Xiphos/QROM/ImplicitHq.lean` | `+18,862` | Witness-free implicit `H_q(ct)` + `D_FO` U-12 stack + `section GoodCoinsHybrid` |
| `Xiphos/QROM/PolyOracle.lean` | `+2,673` | Zhandry `2q`-wise polynomial simulation + Riesz–Bernstein `goodCoins` |
| `Xiphos/QROM/ImplicitHqPoly.lean` | `+1,558` | Exact `0`-loss Game 3/4 polynomial replacement + `Resampling`–`CollWeight` bridges |
| `Xiphos/Kopis/CollWeight.lean` | `+1,367` | Generic `collWeight` + unconditional Kopis `2⁻¹⁴³⁵` / `2⁻¹⁷¹⁷` + `A = I` witness |
| `Xiphos/QROM/Resampling.lean` | `+577` | `absDiff_sum_ite_triangle_le` + subset-masked `PMF`/`ℝ≥0∞`/`ℝ` resampling |
| `Xiphos/TrustBoundary.lean` | `+118` | `107` new Tier 2 `assert_axioms` pins + `5` module imports (`0` removed) |
| `Xiphos/Leakage/SideChannelBridge.lean` | `+71` | Witness-free `leakage_augmented_implicit_hq{,_goodCoins}_ind_cca2_u12_prob_le` |
| `Xiphos.lean` | `+5` | 5 new module imports |
| **Total Lean delta** | **`+25,231 / -0`** | **Zero deletions to existing Lean files** |

### `Xiphos/TrustBoundary.lean` Pin Census (`39550b4` → Wave 11)
- **Before (`39550b4`):** `751` pins (`557 assert_axioms` [`T0=104, T1=77, T2=376`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`).
- **After (Wave 11):** **`858` pins** (`664 assert_axioms` [`T0=104, T1=77, T2=483`] + `194 assert_computable` [`T0=57, T1=0, T2=137`], `0 +native`).
- **Diff:** **`+107` Tier 2 `assert_axioms` pins, `0` removed/renamed.** (`+15` `CollWeight`, `+13` `Resampling`, `+22` `PolyOracle`, `+39` `ImplicitHq` incl. both `goodCoins` theorems, `+16` `ImplicitHqPoly`, `+2` `SideChannelBridge`.)

### CI Gates (All Passing)
1. `lake build --wfail Xiphos MetaCheck CensusCheck`: **PASS** (`3,187` jobs, 0 errors, 0 warnings).
2. `./scripts/check_endpoint_census.sh`: **PASS** (`231 endpoint declaration(s), all pinned.`).
3. `./scripts/check_csimp_census.sh`: **PASS** (`0 csimp declaration(s), all covered.`).
4. `./scripts/check_no_umbrella_imports.sh`: **PASS** (0 violations).
5. `./scripts/check_build_coverage.sh`: **PASS** (`3 target(s)`, `59 module(s), all covered`).
6. `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref`: **PASS** (`EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`).

### Mutation Suite (`21/21 KILLED`, `0 SURVIVED`, detached scratch worktrees cleaned up)
- `Resampling.lean`: `M01` (tightness `7 → 6`), `M02` (drop `¬ p`).
- `CollWeight.lean`: `M03` (`768` `2⁻¹⁴³⁵ → 2⁻¹⁴³⁷`), `M04` (`1024` `2⁻¹⁷¹⁷ → 2⁻¹⁷¹⁹`), `M05` (`idMat` `0 → 1`), `M06` (`pairCollWeight ≤ collWeight` doubled).
- `PolyOracle.lean`: `M07` (`2*q → q`), `M08` (drop `henc`), `M09` (`6q²δ → qδ`), `M10` (`(3/2)d²δ → (1/2)dδ`).
- `ImplicitHq.lean`: `M11` (drop `pkeDecrypt = msg` in `firstGoodPublishedIdx`), `M12` (drop `findPublishedDivIdx` U-12 check), `M13` (drop `q.ctX = qStar.ctX` rejection), `M14` (drop `pkHashNoColl`), `M15` (drop `qD·εFresh`), `M16` (drop `pkeChallengeDfr`), `M17` (drop `hspread`).
- `section GoodCoinsHybrid`: `G01` (drop `M` factor), `G02` (halve `48 → 24`), `G03` (halve `24 → 12`), `G04` (drop `pkeChallengeDfr`).
