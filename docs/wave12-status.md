# Wave 12 Status & Residual-Assumptions Ledger (`wave12-gap-closing`, base `98f2955`)

This document is the authoritative, honest status ledger for Wave 12 (`wave12-gap-closing`, base commit `98f2955` on `origin/main`). It extends [wave11-status.md](wave11-status.md) and [wave10-status.md](wave10-status.md) §2 with:
- Fourier/Bahadur–Rao single-key DFR bounds (`2⁻¹³⁶` / `2⁻¹⁶⁵`), unconditional message-independence (`0` bits lost over `2²⁵⁶` messages), and honest `M`-key `pkeMaxKeyDfr` / `PublishedKeyDfrBound` bridges (`2⁻¹¹⁶` / `2⁻¹⁴⁵` with sharpness counterexample);
- Kopis admissible-key spread bounds (`γ = 255`, `εBadKey ≤ 2⁻⁹²³` / `2⁻¹²⁰⁵` at `τ = 2⁻⁵¹²`) and discharges in both classical ROM (via bad-matrix clamping) and live QROM;
- Tightened `q = 2⁶⁴` implicit-`H_q(ct)` QROM bounds bypassing `hctCompileOracle` and scaling all `M` keys simultaneously on `.H_FO` (`2⁻¹·⁴²` on Kopis-768 at `δ = 2⁻¹³⁶`, `2⁻²⁰·⁹⁷` on Kopis-1024 at `δ = 2⁻¹⁶⁵`, and `2⁻¹⁰·⁴¹` on Kopis-1024 even at `δ = 2⁻¹⁴⁵`);
- Promotion of `ImplicitHqPoly` from `PARTIAL` to **`CLOSED`** (all 7 non-`H_FO` oracles across all 6 Game 3/4 reductions on explicit `bitVecPolyOraclePMF`, plus wired `Resampling`–`CollWeight` bridge) and executable `SparseDB` / `implicitHqRecordedOracleSparse` with quantum support-size bounds;
- Non-degenerate active `qD = 1` witnesses with `1/32 < |LHS| ≤ RHS < 1/4 < 1` (`goodCoins`) and `< 1/2 < 1` (`√(2·εDfr)`);
- Seeded single-guess OW → `mKeyOwCpaGame` / `seededMlwrAdvantage` bridge, `LiveHop12Witness` shrunk `66 → 28` fields, `DOMSEP_FO` projection uniformity, and `kopis_serializePk_bijective`.

**Local commits only — not pushed, no PR opened, not merged.** A read-only committee audit (Fable 5.2, Astra GPT-6.3, Gemini 4 Carbon) precedes any push approval.

**Headline scope (zero regressions on Wave 11 / Tier 1):**
- **Tier 1 (unchanged, zero edits to any defining file):** Classical-ROM IND-CCA2 + Berik U-12 (`xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone*`) and wire-PK `(ρ, b)` unlinkability (`adaptive_seeded_unlinkability_prob_le`, `xiphos_interactive_qrom_seeded_unlinkability_prob_le`, `xiphos{768,1024}_qrom_unlinkability_capstone`). All `77` Tier 1 pins are untouched.
- **Tier 2 (Wave 11 + Wave 12 live QROM stack and Kopis bridges):** Conditional on explicit computational, XOF, and DFR-independence assumptions itemized in §3 below. Zero `sorry`, zero `admit`, zero `native_decide`, zero `@[csimp]`/`@[extern]`/`@[implemented_by]`/`unsafe`/`partial`/`opaque`, zero umbrella imports; standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).

---

## 1. Per-Workstream Status Table

Allowed statuses: `CLOSED`, `CONDITIONAL`, `PARTIAL`, `OPEN`.

| Workstream / Item | Local Commit(s) | Status | Justifying Lean Declaration(s) | What Closed vs. Honest Caveats |
|---|---|---|---|---|
| **P0 DFR Bridge** (`Xiphos/Kopis/DFRBridge.lean`) | `8fbc06a` | **CLOSED** (5–6 bit Chernoff gap & `⨆ m`) / **CONDITIONAL** (`KopisDfrIndependenceAssumption`, `M`-key `20`-bit gap **OPEN**) | `kopis_single_coeff_bahadur_rao_prob_le`, `kopis{768,1024}_single_coeff_dfr_tight_bound` (`≤ 2⁻¹⁴⁴ / 2⁻¹⁷³`), `kopis{768,1024}_cbd_dfr_tight_bound` (`≤ 2⁻¹³⁶ / 2⁻¹⁶⁵`), `kopis{768,1024}_pke_decrypt_fail_prob_le_of_independence_tight`, `kopis_pkeKeyDfr_eq_zero_msg`, `kopis{768,1024}_publishedKeyDfrBound_of_independence` (`≤ 2⁻¹¹⁶ / 2⁻¹⁴⁵`), `max_key_expect_sharp_counterexample`, `kopis{768,1024}_dfr_bridge_{rom_arith,qrom_goodCoins_arith}` | **Closed without `native_decide`:** Fourier/Bahadur–Rao closes single-coeff `2⁻¹³⁹→2⁻¹⁴⁴` (768) and `2⁻¹⁶⁷→2⁻¹⁷³` (1024), giving full-poly `2⁻¹³⁶` / `2⁻¹⁶⁵`. Exact message independence closes `⨆ m : T.Msg` (`2²⁵⁶` messages) with **0 bits lost**. **Still OPEN:** (1) `KopisDfrIndependenceAssumption` remains unproved for real `pkeNoiseQ`; (2) `PublishedKeyDfrBound` (`ImplicitHq.lean:5166`) and `UnifiedROM.hDFR` (`UnifiedROM.lean:5346`) put `⨆ j : Fin M` **inside** `𝔼_{s, rhoOf}`, so per-key marginals honestly give only **`2⁻¹¹⁶`** (768) and **`2⁻¹⁴⁵`** (1024) at `M = 10⁶` — sharp by `max_key_expect_sharp_counterexample`. |
| **P0 Spread Bound** (`Xiphos/Kopis/SpreadBridge.lean`) | `a769687`, `82d203b` | **CLOSED** (Markov + `γ=255` + ROM/QROM discharge) / **CONDITIONAL** (`samplerDistAdvantage`, non-PPT `genMatDistAdvantage`) | `admissibleKopis{Pk,Mat}`, `kopis{768,1024}_bad{Key,Mat}_prob_le_tau512` (`≤ 2⁻⁹²³ / 2⁻¹²⁰⁵`), `kopis{768,1024}_admissibleKeySeededSpreadA4_255`, `kopis_publishedKeySpreadBound_of_sampler`, `kopis_badPublishedKeyProb_le`, `kopis_seedAvgUnpubSpreadBound_of_published`, `kopis{768,1024}_implicit_hq{,_goodCoins}_spread_discharged_prob_le`, `clampKopisUnifiedConfig`, `kopis{768,1024}_unified_rom_spread_discharged`, `kopis_spread_rom_arith` | Markov at `τ = 2⁻⁵¹²` (`√τ = 2⁻²⁵⁶`) over `kopis{768,1024}_collWeight_error_bound` (`2⁻¹⁴³⁵ / 2⁻¹⁷¹⁷`) yields **`εBadKey, εBadMat ≤ 2⁻⁹²³` (768) / `2⁻¹²⁰⁵` (1024)** (`M·εBadMat ≤ 2⁻⁹⁰³ / 2⁻¹¹⁸⁵`). Discharges spread in **both** live QROM and classical ROM (clamping bad matrices to injective `vecMap (castQP P) s'`; real `ucfg` on LHS, tail cost `≤ 2⁻⁸³³ / 2⁻¹¹¹⁵` at `2⁶⁴, 2⁴⁰`). **Caveats:** (1) `samplerDistAdvantage` family indexed by `(A, c)` (resp. `c`) at `εSam ≤ 2⁻²⁵⁶` with `γ = 255` effectively asserts **injectivity** of `r ↦ compressToR10(A · genSecret r)` (resp. `castQP(genSecret r)`) on every admissible `A`, not merely PPT PRG security; (2) `kopisBadMat{,Multi}Dist` evaluate `¬ admissibleKopisMat` (`vecBPrimeCollProb > τ`) via `Classical.propDecidable` — statistical (non-PPT) XOF assumptions. |
| **P1 `q = 2⁶⁴` Tightening** (`Xiphos/QROM/ImplicitHqTight.lean` + 18 `private` removals in `ImplicitHq.lean`) | `890f551` (+ polish) | **CLOSED** (at single-key `δ` and 1024 `2⁻¹⁴⁵`) / **OPEN** (768 at `M`-union `2⁻¹¹⁶` or old `2⁻¹³¹`) | `norm_decompList_firstMatch_sub_le`, `norm_ctHssCompOp_sub_clean_le`, `impl_game1c_to_game1d_tight_prob_le`, `impl_compDiag_to_compRecorded_tight_prob_le`, `implicitHqTightPerBitBound`, `honest_implicit_hq_tight_ind_cca2_u12_prob_le`, `xiphos{768,1024}_implicit_hq_{goodCoins_wave11,tight}_stat_arith` | Bypasses `hctCompileOracle` via compressed `D_ct` (`16·Qct³/2ᵐ` → `32·q_ct³/2ᵐ + 288·qD(M+1)/2ᵐ + 64(M+1)q_ss²/2ᵐ`, **−61.8 bits** at `q=2⁶⁴`), and drops `decompPubOp` from `.H_ss` to scale **all `M` keys simultaneously** on `.H_FO` (`48·M(q_FO+q_ss)²·εDfr` → `48·q_FO²·εDfr` + `2⁻²⁸·⁵⁰` cross-terms, **−21.9 bits** on 768). Pays `4·εBadKey` (vs `3·εBadKey`). Clears `q = 2⁶⁴, qD = 2⁴⁰` two-bit `< 1` for **768 at `δ=2⁻¹³⁶` (`2⁻¹·⁴²`)** and **1024 at `δ=2⁻¹⁶⁵` (`2⁻²⁰·⁹⁷`), `2⁻¹⁵⁹` (`2⁻²⁰·⁸⁴`), and `2⁻¹⁴⁵` (`2⁻¹⁰·⁴¹`)**. Sole `set_option`: `maxHeartbeats 400000` at `ImplicitHqTight.lean:928`. |
| **P1 `ImplicitHqPoly` Promotion** (`Xiphos/QROM/ImplicitHqPoly.lean`) | `45b7238` | **CLOSED** (all 7 non-`H_FO` oracles, all 6 reductions) | `isIndPoly_g3_hPk` (degree `2·q_pk + M`), `implBind7TablesAllPoly_eq_of_isIndPoly`, `implSampleRunAllPoly_eq`, `impl{OwCpaAdversary,IntCtxtAdversary,Game3GenSecretDist,Game34KeysDist,Game34CtDist,AeadIndCpaAdv}AllPoly*_eq`, `honest_implicit_hq{,_goodCoins}_poly_ind_cca2_u12_prob_le`, `kopis{768,1024}_collWeight_markov_badKey_le`, `kopis{768,1024}_implSampleRun_bitVecPolyOracle_collWeight_bridge` | Promoted from `PARTIAL` → **`CLOSED`**: lifts 7th oracle `H_pk` (via `patchOnSet`, degree `2·q_pk + M` with no `M·(q_ss+qD)` blowup), lifts remaining 3 of 6 reductions (`implOwCpaAdversary`, `implIntCtxtAdversary`, `implGame3GenSecretDist`), adds end-to-end `*Poly` IND-CCA2 capstones on explicit `bitVecPolyOraclePMF` (zero loss, no vacuous `∃ μ`), and wires `kopis{768,1024}_resampling_collWeight_error_bound` into `implSampleRunAllPoly`. Requires `m ≤ d*` and injective `enc*` into `GaloisField 2 d*` (e.g. `dCt ≥ 8704` for Kopis-768). `H_FO` stays compressed as `D_FO` because `none`/`some` tagging requires online recording. |
| **P1 Executable Sparse `D_FO`** (`Xiphos/QROM/SparseDFO.lean`) | `45b7238` | **CLOSED** | `SparseDB.{empty,lookup,set,NoDupKeys,Represents,length_eq_dbSize}`, `sparseSupport`, `implicitHqRecordedOracleSparse` (computable `+choice`), `implicitHqRecordedOracleSparse_eq`, `implicitHqRecordedOracle_eq_sparseSupport`, `foMatchChecks`, `foMatchChecks_le_dbSize`, `implSupportSizeLe_mixedStateAtAux2_pure` (`≤ q_FO`), `implSupportSizeLe_implG3StateRaw` (`≤ q_FO + M·q_ss`), `pure_compO_sparse_cost_le`, `implG3StateRaw_sparse_cost_le` | Eliminates `Classical.propDecidable` and `Fintype T.Msg` from the `D_FO` lookup oracle. Proves exact equivalence to `implicitHqRecordedOracle` and honest quantum support-size bounds: `≤ q_FO` for pure `compO`, and `≤ q_FO + M·q_ss` for Game 2b/3 (`implCompHssStepOpt` runs `decompPubOp` on `M` coordinates twice). |
| **P1 Active `qD = 1` Witness** (`Xiphos/QROM/ImplicitHqActiveTest.lean`) | `b2272aa` | **CLOSED** | `active{Types,Alg,Cfg,Bridge,AdmissiblePk,Tweak,Query,Adv,NoDecapAdv}`, `activeNoDecapAdv_lhs_eq_zero`, `active_aeadIndCpaAdvantage_eq_zero`, `active_pkeChallengeDfr_eq`, `active_badPublishedKeyProb_eq`, `honest_implicit_hq_goodCoins_active_qD1_test`, `honest_implicit_hq_active_qD1_test` | Non-degenerate active witness: `M=2, m=32, qD=1`, all 7 `qRO i = 1`, `activeQuery ≠ pv.challenge`, OTP+MAC AEAD (`aeadIndCpaAdvantage = 0`, `aeadIntCtxtAdvantage ≤ 1/16`), `pkeChallengeDfr = εDfr = 1/2²⁰`, `activeAdmissiblePk` rejects `(0#32, 0#32)` with `badPublishedKeyProb = 2047/1048576 ≤ 1/512`, mutation control `|LHS_noDecap| = 0`. **`1/32 < |LHS| ≤ RHS < 1/4 < 1`** (`goodCoins`, `RHS ≈ 0.138248`) and **`< 1/2 < 1`** (`√(2·εDfr)`, `RHS ≈ 0.225904`). Caveats: signal flows via the U-12 `dq.ctX = ct*` forgery channel; `blockUnitariesOf = LinearMap.id`. |
| **P2 Residual Reductions & Ledger** (`Xiphos/QROM/ResidualReductions.lean`) | `4fe7dcc`, `a8a5acd` | **CLOSED** (OW bridge, `66→28`, `DOMSEP_FO`, `pk_d` bijectivity) / **CONDITIONAL** (28 legacy `LiveHop12Witness` fields, unreduced `εTable13`/`εTable32`) | `seededOwCpaGame`, `pmfDist_seededOwCpaGame_mKeyOwCpaGame_eq`, `seededOwCpaGame_le_seededMlwr`, `honest_implicit_hq{,_goodCoins}_ind_cca2_u12_mKeyOwCpa_prob_le`, `liveOwStepBound_le_mKeyOwCpa_sqrt`, `ReducedLiveHop12Witness` (`28` fields), `reduced_live_hop12_conditional_prob_le`, `uniform_fo{Output,Table}_pkeRand_eq`, `kopis_serializePk_bijective` | Bridges seeded single-guess OW inside `implicitHq{,GoodCoins}PerBitBound` verbatim (`rfl`) to `mKeyOwCpaGame` + `samplerDistAdvantage` and `seededMlwrAdvantage + |Msg|⁻¹` (matrix-only bridge inapplicable to wire-PK distinguishers). Cuts `LiveHop12Witness` from **`66 → 28` fields** (`-38`, `-1` type `Z_int`; `a8a5acd` drops the `0#m` sentinel in `canonicalKdfAlg` `.H_ss`). Removing `εTable13`/`εTable32` binders drops slack only and does **not** bound the Game-1 ↔ Game-3 gap (bypassed by Wave 11 `ImplicitHq`). |
| **Integration, Aliases & Pins** (`Xiphos.lean`, `TrustedDefs.lean`, `TrustBoundary.lean`) | `87d729c` (+ polish) | **CLOSED** | `280/280` endpoints pinned, `1,146` total pins (`+260 / -0`), `65/65` modules covered | Zero deleted pins, zero edits to Tier 1 theorems or Wave 9–10 counterexamples. |

---

## 2. Headline Bounds: Wave 11 vs. Wave 12 (`M = 10⁶, m = 256, γ = 255`)

All entries below are **two-bit statistical subtotals** (`perBit false + perBit true`) pinned in Lean by `xiphos{768,1024}_implicit_hq_{goodCoins_wave11,tight}_stat_arith` and `kopis{768,1024}_dfr_bridge_*_arith`, evaluated at `q_FO = q_ss = q_ct = q_pk = q_div = q_fb = q_KDF = q`, `qD = 2³²` (at `q = 2⁴⁸`) / `qD = 2⁴⁰` (at `q = 2⁶⁴`), **excluding** `εBadKey` (`4·εBadKey` in tight vs `3·εBadKey` in Wave 11; discharged to `≤ 2⁻⁹⁰¹ / 2⁻¹¹⁸³` plus `genMatDistAdvantage` by `SpreadBridge`), `qD·εFresh`, and computational terms (`2(q_FO+q_ss)·√Adv_OW`, `aeadIntCpa/IntCtxt`, `samplerDistAdvantage`, `mlwrAdvantage`).

### 2.1 Live QROM `ImplicitHqTight` (Two-Bit Statistical Subtotal)

| Parameter Set & Assumed `δ` | W11 `q=2⁴⁸` | W11 `q=2⁶⁴` | W11 Max `q` (`< 1`) | **W12 Tight `q=2⁴⁸`** | **W12 Tight `q=2⁶⁴`** | **W12 Max `q` (`< 1`)** |
|---|---:|---:|---:|---:|---:|---:|
| **Kopis-768** (`δ = 2⁻¹³⁶`, proved single-key BR under `hInd`) | `2⁻¹¹·⁴⁸` | `2⁺²⁰·⁵²` (> 1) | `2⁵³` (`53.74`) | **`2⁻³³·⁴¹`** | **`2⁻¹·⁴²` (< 1)** | **`2⁶⁴`** (`64.71`) |
| **Kopis-768** (`δ = 2⁻¹³¹`, old Wave 10 Chernoff) | `2⁻⁶·⁴⁸` | `2⁺²⁵·⁵²` (> 1) | `2⁵¹` (`51.24`) | `2⁻²⁸·⁴²` | `2⁺³·⁵⁸` (> 1) | `2⁶²` (`62.21`) |
| **Kopis-768** (`δ = 2⁻¹¹⁶`, honest `M`-union under `hInd` per key) | `2⁺⁸·⁵²` (> 1) | `2⁺⁴⁰·⁵²` (> 1) | `2⁴³` (`43.74`) | **`2⁻¹³·⁴²`** | `2⁺¹⁸·⁵⁸` (> 1) | **`2⁵⁴`** (`54.71`) |
| **Kopis-1024** (`δ = 2⁻¹⁶⁵`, proved single-key BR under `hInd`) | `2⁻⁴⁰·³²` | `2⁺³·⁸⁰` (> 1) | `2⁶²` (`62.73`) | **`2⁻⁴⁴·⁹⁷`** | **`2⁻²⁰·⁹⁷` (< 1)** | **`2⁷⁹`** (`79.14`) |
| **Kopis-1024** (`δ = 2⁻¹⁵⁹`, old Wave 10 Chernoff) | `2⁻³⁴·⁴⁸` | `2⁺³·⁸¹` (> 1) | `2⁶²` (`62.72`) | **`2⁻⁴⁴·⁹⁷`** | **`2⁻²⁰·⁸⁴` (< 1)** | **`2⁷⁶`** (`76.20`) |
| **Kopis-1024** (`δ = 2⁻¹⁴⁵`, honest `M`-union under `hInd` per key) | `2⁻²⁰·⁴⁸` | `2⁺¹¹·⁵²` (> 1) | `2⁵⁸` (`58.24`) | **`2⁻⁴²·¹⁹`** | **`2⁻¹⁰·⁴¹` (< 1)** | **`2⁶⁹`** (`69.21`) |

*(Where the two big wins came from: `G1c → G1d` bypassed `hctCompileOracle` via compressed `D_ct`, cutting `16·Qct³/2²⁵⁶ = 2⁺²·⁷⁹` to `32·q_ct³/2²⁵⁶ + 288·qD(M+1)/2²⁵⁶ + 64(M+1)q_ss²/2²⁵⁶ = 2⁻⁵⁹·⁰⁰` (**−61.8 bits**); `G1f_diag → G1g_rec` dropped `decompPubOp` from `.H_ss` and scaled all `M` keys simultaneously on `.H_FO`, cutting `48·M(q_FO+q_ss)²·εDfr` to `48·q_FO²·εDfr` plus `2⁻²⁸·⁵⁰` cross-terms (**−21.9 bits** on 768). Per-bit vs. two-bit note: `dfr-bridge` cited `2⁻¹¹·⁴²` per-bit for 1024 at `δ=2⁻¹⁴⁵, q=2⁶⁴`; two-bit total is `2⁻¹⁰·⁴¹`.)*

### 2.2 Classical-ROM Statistical Overhead (`kopis{768,1024}_dfr_bridge_rom_arith`, `kopis_spread_rom_arith`)
- **Single-key BR DFR (`2⁻¹³⁶` / `2⁻¹⁶⁵`, conditional on `hInd`):** Kopis-768 **`2⁻⁸²` (`2⁴⁸`) / `2⁻⁶⁶` (`2⁶⁴`)**; Kopis-1024 **`2⁻¹¹¹` (`2⁴⁸`) / `2⁻⁹⁵` (`2⁶⁴`)**.
- **Honest `M`-union `pkeMaxKeyDfr` (`2⁻¹¹⁶` / `2⁻¹⁴⁵`, conditional on `hInd` per key):** Kopis-768 **`2⁻⁶²` (`2⁴⁸`) / `2⁻⁴⁶` (`2⁶⁴`)**; Kopis-1024 **`2⁻⁹¹` (`2⁴⁸`) / `2⁻⁷⁵` (`2⁶⁴`)**.
- **Spread term (`γ = 255`):** `(32·qD + 2·qH)·2⁻²⁵⁵ ≤ 2⁻²⁰⁵` (`2⁴⁸, 2³²`) and `≤ 2⁻¹⁸⁹` (`2⁶⁴, 2⁴⁰`); bad-matrix clamping tails at `(2⁶⁴, 2⁴⁰)`: **`≤ 2⁻⁸³³` (768)** and **`≤ 2⁻¹¹¹⁵` (1024)**.

---

## 3. Updated Residual-Assumptions Ledger (Delta vs. [wave10-status.md](wave10-status.md) §2 & [wave11-status.md](wave11-status.md) §3)

| Assumption / Gap | Wave 10/11 Status | Wave 12 Status & Lean Anchor |
|---|---|---|
| Single-key Kopis DFR `2⁻¹³¹/2⁻¹⁵⁹` vs `2⁻¹³⁶/2⁻¹⁶⁵` | 5–6 bit gap | **CLOSED** via Fourier/Bahadur–Rao (`kopis{768,1024}_pke_decrypt_fail_prob_le_of_independence_tight`, `DFRBridge.lean`) |
| `⨆ m : T.Msg` (`2²⁵⁶` messages) inside `pkeKeyDfr` | Open | **CLOSED** unconditionally, 0 bits lost (`kopis_pkeKeyDfr_eq_zero_msg`, `DFRBridge.lean`) |
| `KopisDfrIndependenceAssumption` (real `pkeNoiseQ`) | Assumed | **OPEN** (unchanged; `Kopis/DFR.lean:573`) |
| `⨆ j : Fin M` inside `𝔼_{s, rhoOf}` (`PublishedKeyDfrBound`, `UnifiedROM.hDFR`) | Unbridged | **PARTIAL / SHARP:** per-key marginals prove **`2⁻¹¹⁶` (768) / `2⁻¹⁴⁵` (1024)** (`DFRBridge.lean`); 20-bit gap is sharp (`max_key_expect_sharp_counterexample`), leaving Kopis-768 `> 1` at `q=2⁶⁴` (`2⁺¹⁸·⁵⁸`, max `2⁵⁴`) while Kopis-1024 clears `q=2⁶⁴` (`2⁻¹⁰·⁴¹`, max `2⁶⁹`) |
| `UnifiedROM.hSpread` (`pk = ⟨0,0⟩`) | Understated as "assumed" | **CORRECTED & DISCHARGED (clamped):** original `UnifiedROM.hSpread` (`:4512,5417`) is **unsatisfiable for Kopis** (`Kopis/Spread.lean:461`); `kopis{768,1024}_unified_rom_spread_discharged` clamps bad matrices to injective `castQP` (`SpreadBridge.lean`) |
| `AdmissibleKeySeededSpreadAssumptionA4` / `PublishedKeySpreadBound` / `εBadKey` | Unproved for Kopis | **DISCHARGED** at `γ = 255`, `εBadKey/εBadMat ≤ 2⁻⁹²³ / 2⁻¹²⁰⁵` (`SpreadBridge.lean`), **conditional on:** (a) `(A, c)`/`c`-indexed `samplerDistAdvantage ≤ 2⁻²⁵⁶` (asserts injectivity on admissible `A`), (b) non-PPT `genMatDistAdvantage` deciding `vecBPrimeCollProb > 2⁻⁵¹²` |
| `q = 2⁶⁴` `Qct³` & `goodCoins` | `2⁺²·⁷⁹` / `2⁺¹⁹·⁵²` (**OPEN**) | **CLOSED** at single-key `2⁻¹³⁶/2⁻¹⁶⁵` (`2⁻¹·⁴²` / `2⁻²⁰·⁹⁷`) and 1024 `2⁻¹⁴⁵` (`2⁻¹⁰·⁴¹`) via `ImplicitHqTight.lean`; **OPEN** for 768 under `2⁻¹¹⁶` (max `2⁵⁴`) or `2⁻¹³¹` (max `2⁶²`) |
| `ImplicitHqPoly` (7th oracle `H_pk`, 3/6 reductions, `*Poly` capstone, `CollWeight` wiring) | `PARTIAL` | **CLOSED** (`ImplicitHqPoly.lean`); `H_FO` stays compressed as `D_FO`; requires `m ≤ d*` and injective `enc*` into `GaloisField 2 d*` |
| Non-executable `implicitHqRecordedOracle` (`Classical.propDecidable`) | Open | **CLOSED** (`SparseDFO.lean`: computable `implicitHqRecordedOracleSparse`, `≤ q_FO` pure `compO`, `≤ q_FO + M·q_ss` Game 2b/3) |
| Active `qD ≥ 1` live QROM witness | Satisfiability only (`|LHS|=0, εDfr=0`) | **CLOSED** (`ImplicitHqActiveTest.lean`: `1/32 < |LHS| ≤ RHS < 1/4 < 1`, `εDfr = 1/2²⁰`, `badPublishedKeyProb = 2047/1048576 ≤ 1/512`, `aeadIndCpaAdvantage = 0`, mutation control `|LHS_noDecap| = 0`) |
| Seeded single-guess OW vs `mKeyOwCpaGame` | Unbridged | **CLOSED** (`ResidualReductions.lean`: bridged to `mKeyOwCpaGame` + `samplerDistAdvantage` and `seededMlwrAdvantage + |Msg|⁻¹`) |
| `LiveHop12Witness` C3 witness-chosen fields | 66 fields (legacy) | **REDUCED** `66 → 28` fields (`ReducedLiveHop12Witness`); `εTable13`/`εTable32` remain unreduced (bypassed by Wave 11 `ImplicitHq`) |
| `DOMSEP_FO` 64-byte split | Outside Lean | **PARTIAL** (`uniform_fo{Output,Table}_pkeRand_eq` in `ResidualReductions.lean`; `TurboSHAKE256`/`BLAKE2b-256` RO stays external) |
| Kopis `pk_d` encoding vs note-layer `checkNote` | Conflated | **CLARIFIED** (`kopis_serializePk_bijective` proves zero invalid Kopis wire `pk_d`; note-layer `checkNote` stays external) |
| Selective challenge, `H_kg`, `mlwrAdvantage`/`seededMlwrAdvantage`, `aeadIndCpa`/`IntCtxt`, `εFresh`, `mat_seed` (F-01), `Stage1LeafCTContracts`/`CTComp`, live Rust/LLVM CT | External / scope | **UNCHANGED** (see [wave10-status.md](wave10-status.md) §2.1–2.4) |

---

## 4. Commits, Pin Census, CI Gates & Mutation Suite

### Local Commits on `wave12-gap-closing` (base `98f2955`)
1. `8fbc06a` — `Xiphos/Kopis/DFRBridge.lean` (`+2,525`): Fourier/Bahadur–Rao, msg independence, `pkeMaxKeyDfr` bridge & sharpness.
2. `a769687`, `82d203b` — `Xiphos/Kopis/SpreadBridge.lean` (`+3,750`): Markov on `collWeight`, repaired A4 (`γ=255`), QROM/ROM discharges, zero warnings under `-DwarningAsError=true`.
3. `890f551` — `Xiphos/QROM/ImplicitHq.lean` (`18` `private` removals, zero logic changes) + `Xiphos/QROM/ImplicitHqTight.lean` (`+8,608`).
4. `45b7238` — `Xiphos/QROM/ImplicitHqPoly.lean` (`+2,782` appended) + `Xiphos/QROM/SparseDFO.lean` (`+1,088`).
5. `b2272aa` — `Xiphos/QROM/ImplicitHqActiveTest.lean` (`+2,453`).
6. `4fe7dcc`, `a8a5acd` — `Xiphos/QROM/ResidualReductions.lean` (`+1,250`).
7. `87d729c` — `Xiphos.lean`, `Xiphos/TrustedDefs.lean`, `Xiphos/TrustBoundary.lean` (`+395 / -2`).
8. Final polish commit — 5 missing 1-line docstrings + `abel_nf` cleanup in `ImplicitHqTight.lean`, header clarification in `TrustedDefs.lean`/`TrustBoundary.lean`, and `docs/wave12-status.md`.

### `Xiphos/TrustBoundary.lean` Pin Census
- **`98f2955` (Wave 11):** `886` pins (`690 assert_axioms` [`T0=113, T1=77, T2=500`] + `196 assert_computable` [`T0=59, T1=0, T2=137`], `0 +native`).
- **`wave12-gap-closing`:** **`1,146` pins** (`935 assert_axioms` [`T0=113, T1=77, T2=745`] + `211 assert_computable` [`T0=59, T1=0, T2=152`], `0 +native`).
- **Delta vs `98f2955`:** **`+260 / -0`** (`+245 assert_axioms`, `+15 assert_computable` [12 with `+choice` for erased `HonestQromConfig` fields], `0` deletions, `T0` and `T1` unchanged).

### CI Gates (All Passing)
1. `lake build --wfail Xiphos MetaCheck CensusCheck`: **PASS** (`3,261` jobs, 0 errors, 0 warnings).
2. `./scripts/check_endpoint_census.sh`: **PASS** (`280 endpoint declaration(s), all pinned.`, up from `235`).
3. `./scripts/check_csimp_census.sh`: **PASS** (`0 csimp declaration(s), all covered.`).
4. `./scripts/check_no_umbrella_imports.sh`: **PASS** (0 violations).
5. `./scripts/check_build_coverage.sh`: **PASS** (`3 target(s)`, `65 module(s), all covered`, up from `59`).
6. `python3 scripts/check_rust_vectors.py --vectors-json vectors/xiphos768.json --require-ref`: **PASS** (`EXTERNAL-REF VERIFIED`, SHA-256 `a81e00db0d3b33c5ea32dbc3b1887545ec8dfc0a02e4e164609363363cae87b7`).

### Audits & Mutation Suite (`87d729c`)
- **`fv-preflight` & `spec-fidelity-audit` (independent `auditor`):** **PASS** — 0 deleted pins, 0 forbidden tokens (`sorry`/`admit`/`native_decide`/`@[csimp]`/`@[extern]`/`@[implemented_by]`/`unsafe`/`partial`/`opaque`/umbrella imports), sole `set_option maxHeartbeats 400000` at `ImplicitHqTight.lean:928`.
- **`proof-comment-style`:** `undoc=0, red_flags=0` across all 6 new modules (after final 5-docstring polish in `ImplicitHqTight.lean`), appended `ImplicitHqPoly.lean`, and `TrustedDefs.lean` §9.
- **Wave 12 Mutation Suite (detached scratch worktree, cleaned up):** **`23 / 23 KILLED`, `0 SURVIVED`** across all 6 new modules (`DFR1–4`, `SPR1–4`, `Q64_1–4`, `PLY1–3`, `SDF1–2`, `ACT1–3`, `RES1–3`; 6 exponent-tightening mutations hit `maximum recursion depth`, 17 failed with type/goal/`linarith` errors). Combined with Wave 11's `34 / 34 KILLED` (baseline unchanged), total verified coverage is `57` distinct mutations (`0 SURVIVED`).
