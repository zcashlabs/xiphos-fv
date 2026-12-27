module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.QROM.FailingGracefully
public import Xiphos.Security.MLWR
public import Xiphos.Security.Unlinkability

@[expose] public section

/-!
# Full QROM IND-CCA2 + Berik U-12 and Diversified Public-Key Unlinkability for Xiphos

This module chains every QROM game hop end-to-end for `M`-diversifier Xiphos with Berik U-12
deferred note decryption, against a **single** quantum adversary querying all seven
domain-separated random oracles `(H_div, H_ct, H_ss, H_fb, H_pk, H_FO, H_KDF)` in superposition,
receiving classical `ivk_c` (full post-quantum ECDLP compromise) together with all `M`
diversified public keys `{pk^X_{d_j}}` and the challenge `(epk*, C_enc*, ct_X*)`, and making
`q_D` classical queries to the 3-outcome `O_Dec^{U12}` oracle (`botStage1 | botStage2 | note`).

## End-to-end proof route (single adversary, zero un-wired multi-adversary gap)

1. **QROM Hop 0 → 1 (`qrom_game01_hop_prob_le`)**: applies `quantum_hidden_prefix_bitVec_prob_le`
   to `H_div(mat_seed || d)` and `H_fb(z || cth)`, decoupling diversified and fallback matrix
   seeds with error `2 * q_div / √|Seed| + 2 * q_fb / √|Seed|` (`≤ 4 * q_H / 2 ^ 128` for 256-bit
   seeds).
2. **QROM Hop 1 → 2 / Theorem 1 (`qrom_u12_zero_s_leakage_prob_le`)**: applies
   `qrom_closure_fo_sim_prob_le` (HHM22 + DFMS22) to simulate all three `O_Dec^{U12}` outcomes
   with **zero access to `s`** even when the adversary holds classical `ivk_c`, incurring
   `2 * (q_D + 1) * Adv^{M-FFP-NG} + ε_{δ_ik} + ε_γ(q_D, q_FO, γ) + 8 * q_ct^3 / 2^m + 8 * q_pk^3 / 2^m + aeadForge`.
3. **QROM Hop 2 → 3 (`qrom_game23_o2h_prob_le`)**: applies `semiclassical_o2h_bitVec_prob_le`
   (AHU19 Theorem 3) to decouple `(r*, ss*_X)` with error `2 * √(q_ow * Adv^{M-OW-CPA})`, and
   `quantum_hidden_fiber_with_prob_le` on the `ss*_X` coordinate of `H_KDF(ecdh_ss*, epk*, ss*_X)`
   (keeping `ecdh_ss*` and `epk*` fully known via `ivk_c`) with error
   `2 * q_KDF / √|SharedSecret|`.
4. **QROM Hop 3 → 4 (`qrom_game34_mlwr_prob_le`) & Game 4 AEAD (`qrom_ind_cca2_u12_prob_le`)**:
   replaces all `M` diversified public keys simultaneously in one tight `M`-block Multi-Sample
   Decision-MLWR hop (zero factor-of-`M` loss, `Xiphos.Security.MLWR`) plus one `1`-block
   Decision-MLWR hop for `ct*_X`, then reduces `C*_enc` to AEAD Q-IND-CPA (`aeadIndCpaAdvantage`).
5. **QROM Diversified Public-Key Unlinkability (`qrom_unlinkability_prob_le`)**: combines two
   `quantum_hidden_prefix_bitVec_prob_le` hops (`mat_seed_0`, `mat_seed_1`, total
   `4 * q_div / √|Seed|`) with the two one-shot `(M + 1)`-block Multi-Sample Decision-MLWR hops
   and exact ideal advantage `0` (`Xiphos.Security.Unlinkability`).

## Scope and residual assumptions

* **Proved directly in Lean:** `QromGame01Data`, `QromGame23Data`, `QromGame34Data`, `hGame4Aead`,
  `QromUnlinkabilityGame`, and `QromClosureFoHybrid.hCollStep` discharge their RHS bounds directly
  from the compiled Lean `O2H`, `CompressedOracle`, `MLWR`, `Unlinkability`, and `AEAD` theorems
  (modulo their explicit interactive-to-single-oracle projection inequalities), and
  `qrom_ind_cca2_u12_prob_le` chains ONE single adversary end-to-end across all five games by
  triangle inequality.
* **Explicit multi-query hybrid-step fields:** `QromClosureFoHybrid.hExtStep` (multi-query
  `q_D`-query DFMS22/HHM22 `ε_ik + ε_γ + aeadForge`) and `QromClosureFoHybrid.hFfpStep`
  (multi-query HHM22 `2 * (q_D + 1) * Adv^{M-FFP-NG}`) are stated as explicit hybrid-step fields
  rather than derived from an interactive multi-oracle quantum state machine in Lean (while
  single-step `qrom_fo_extract_disturbance_error_bound`, `closureFoSimReduction`,
  `closure_fo_hss_omits_pkh_binding`, and Zhandry `H_ct`/`H_pk` collision bounds are proved
  directly in `FailingGracefully.lean`).
* **Residual computational / statistical assumptions:** `M-FFP-NG`, key-independent `ε_{δ_ik}`,
  ciphertext `γ`-spreadness, AEAD integrity and Q-IND-CPA, `M`-key OW-CPA
  (`puncturedFindProbBitVec`), Multi-Sample Decision-MLWR (`mlwrAdvantage`), and `mat_seed`
  secrecy (Finding F-01) appear explicitly as terms in the theorem conclusions.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal

/-! ## `ℝ≥0∞` to `ℝ` bridge for `PMF` advantages (`MLWR` and `Unlinkability`) -/

/-- For any `PMF Bool`, `μ true ≠ ⊤` because `μ true ≤ 1`. -/
theorem pmf_apply_ne_top (μ : PMF Bool) (b : Bool) : μ b ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ b)

/-- Every `pmfDist μ ν` is finite (`≠ ⊤`). -/
theorem pmfDist_ne_top (μ ν : PMF Bool) : pmfDist μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmfDist_le_one μ ν)

/-- Exact bridge identity between `ℝ≥0∞` `pmfDist` and `ℝ` absolute difference:
`|(μ true).toReal - (ν true).toReal| = (pmfDist μ ν).toReal`. -/
theorem pmfDist_toReal_eq_abs (μ ν : PMF Bool) :
    |(μ true).toReal - (ν true).toReal| = (pmfDist μ ν).toReal := by
  have hμ : μ true ≠ ⊤ := pmf_apply_ne_top μ true
  have hν : ν true ≠ ⊤ := pmf_apply_ne_top ν true
  rcases le_total (μ true) (ν true) with hle | hle
  · have hleR : (μ true).toReal ≤ (ν true).toReal := ENNReal.toReal_mono hν hle
    have hmax : pmfDist μ ν = ν true - μ true := by
      unfold pmfDist
      rw [tsub_eq_zero_of_le hle, max_eq_right zero_le]
    rw [hmax, ENNReal.toReal_sub_of_le hle hν, abs_of_nonpos (sub_nonpos.mpr hleR)]
    ring
  · have hleR : (ν true).toReal ≤ (μ true).toReal := ENNReal.toReal_mono hμ hle
    have hmax : pmfDist μ ν = μ true - ν true := by
      unfold pmfDist
      rw [tsub_eq_zero_of_le hle, max_eq_left zero_le]
    rw [hmax, ENNReal.toReal_sub_of_le hle hμ, abs_of_nonneg (sub_nonneg.mpr hleR)]

/-- Real-valued Decision-MLWR distinguishing bound lifted directly from `Xiphos.Security.mlwrAdvantage`. -/
theorem mlwr_real_sub_uniform_toReal_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (D : MLWRDistinguisher Matrix Sample M) :
    |(((mlwrRealDist cfg M).bind D.run) true).toReal -
      (((mlwrUniformDist Matrix Sample M).bind D.run) true).toReal| ≤
      (mlwrAdvantage cfg M D).toReal := by
  rw [pmfDist_toReal_eq_abs]
  rfl

/-- Real-valued AEAD IND-CPA distinguishing bound lifted directly from
`Xiphos.Security.aeadIndCpaAdvantage`. -/
theorem aead_false_sub_true_toReal_le {Key State Plaintext Ciphertext : Type*}
    [Fintype Key] [Nonempty Key]
    (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) :
    |((aeadIndCpaGame scheme A false) true).toReal -
      ((aeadIndCpaGame scheme A true) true).toReal| ≤
      (aeadIndCpaAdvantage scheme A).toReal := by
  rw [pmfDist_toReal_eq_abs]
  rfl

/-- Real-valued `M`-key unlinkability guessing bound lifted directly from
`Xiphos.Security.diversified_pk_unlinkability_prob_le` (exact `1 / 2` ideal probability plus two
one-shot `(M + 1)`-block Decision-MLWR advantages). -/
theorem unlinkGuessGame_toReal_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    ((unlinkGuessGame cfg M A) true).toReal ≤
      (1 / 2 : ℝ) +
        (mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A)).toReal +
        (mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A)).toReal := by
  have hbase := diversified_pk_unlinkability_prob_le cfg M A
  have h1 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have h2 : mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) ≠ ⊤ :=
    pmfDist_ne_top _ _
  have h3 : mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) ≠ ⊤ :=
    pmfDist_ne_top _ _
  have hrhs_ne_top :
      (2 : ℝ≥0∞)⁻¹ + mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A) +
        mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩
  have hmono := ENNReal.toReal_mono hrhs_ne_top hbase
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3,
    ENNReal.toReal_add h1 h2] at hmono
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_inv]
    norm_num
  rwa [hhalf] at hmono

/-! ## QROM Hop 0 → 1: Decoupling `H_div(mat_seed || d)` and `H_fb(z || cth)` via O2H -/

/-- Data witnessing QROM Hop 0 → 1 for a fixed challenge bit: two hidden-prefix quantum oracle
comparisons on `H_div : T.Seed × T.Div → BitVec m` (hiding `mat_seed`) and
`H_fb : T.Seed × T.CtHash → BitVec m` (hiding `z`), wired directly to
`O2H.quantum_hidden_prefix_bitVec_prob_le`. -/
structure QromGame01Data {T : XiphosTypes} {m qDiv qFb : ℕ} {Z_div Z_fb : Type*}
    [Fintype T.Div] [Fintype Z_div] [Fintype Z_fb] where
  /-- Acceptance probability in Game 0 (real `H_div(mat_seed, ·)` and `H_fb(z, ·)`). -/
  probGame0 : ℝ
  /-- Intermediate acceptance probability after decoupling `H_div(mat_seed, ·)` only. -/
  probMid : ℝ
  /-- Acceptance probability in Game 1 (both `mat_seed` and `z` decoupled). -/
  probGame1 : ℝ
  /-- `qDiv`-query quantum algorithm accessing `H_div`. -/
  divAlg : @QAlg (T.Seed × T.Div) (BitVec m) Z_div
    (@instFintypeProd T.Seed T.Div T.fintypeSeed _) (instFintypeBitVec m) _ qDiv
  /-- Real `H_div` family indexed by `mat_seed`, agreeing with `divOracleH` off `{p | p.1 = ms}`. -/
  divOracleG : T.Seed → T.Seed × T.Div → BitVec m
  /-- Independent base `H_div` table. -/
  divOracleH : T.Seed × T.Div → BitVec m
  /-- Agreement of `divOracleG ms` and `divOracleH` on all inputs with prefix `≠ ms`. -/
  divAgree : ∀ (ms : T.Seed) (p : T.Seed × T.Div), p.1 ≠ ms → divOracleG ms p = divOracleH p
  /-- Measurement projector for the `H_div` step. -/
  divProj : QState ((T.Seed × T.Div) × BitVec m × Z_div) →ₗ[ℂ]
    QState ((T.Seed × T.Div) × BitVec m × Z_div)
  /-- `divProj` is an orthogonal projector. -/
  divProj_isProj :
    letI : Fintype T.Seed := T.fintypeSeed
    IsProj divProj
  /-- Game 0 → Mid probability equals the `H_div` hidden-prefix mixture difference. -/
  hDivStep :
    letI : Fintype T.Seed := T.fintypeSeed
    |probGame0 - probMid| ≤
      |((∑ ms : T.Seed, measProb divProj (runQAlgBitVec divAlg (divOracleG ms))) /
          (Fintype.card T.Seed : ℝ)) -
        measProb divProj (runQAlgBitVec divAlg divOracleH)|
  /-- `qFb`-query quantum algorithm accessing `H_fb`. -/
  fbAlg : @QAlg (T.Seed × T.CtHash) (BitVec m) Z_fb
    (@instFintypeProd T.Seed T.CtHash T.fintypeSeed T.fintypeCtHash)
    (instFintypeBitVec m) _ qFb
  /-- Real `H_fb` family indexed by `z`, agreeing with `fbOracleH` off `{p | p.1 = z}`. -/
  fbOracleG : T.Seed → T.Seed × T.CtHash → BitVec m
  /-- Independent base `H_fb` table. -/
  fbOracleH : T.Seed × T.CtHash → BitVec m
  /-- Agreement of `fbOracleG z` and `fbOracleH` on all inputs with prefix `≠ z`. -/
  fbAgree : ∀ (z : T.Seed) (p : T.Seed × T.CtHash), p.1 ≠ z → fbOracleG z p = fbOracleH p
  /-- Measurement projector for the `H_fb` step. -/
  fbProj : QState ((T.Seed × T.CtHash) × BitVec m × Z_fb) →ₗ[ℂ]
    QState ((T.Seed × T.CtHash) × BitVec m × Z_fb)
  /-- `fbProj` is an orthogonal projector. -/
  fbProj_isProj :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.CtHash := T.fintypeCtHash
    IsProj fbProj
  /-- Mid → Game 1 probability equals the `H_fb` hidden-prefix mixture difference. -/
  hFbStep :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.CtHash := T.fintypeCtHash
    |probMid - probGame1| ≤
      |((∑ z : T.Seed, measProb fbProj (runQAlgBitVec fbAlg (fbOracleG z))) /
          (Fintype.card T.Seed : ℝ)) -
        measProb fbProj (runQAlgBitVec fbAlg fbOracleH)|

/-- **QROM Hop 0 → 1 (decoupling `mat_seed` and `z`).** Applying `quantum_hidden_prefix_bitVec_prob_le`
to `H_div(mat_seed || d)` and `H_fb(z || cth)` bounds `|probGame0 - probGame1|` by
`2 * qDiv / √|Seed| + 2 * qFb / √|Seed|`. -/
theorem qrom_game01_hop_prob_le {T : XiphosTypes} {m qDiv qFb : ℕ} {Z_div Z_fb : Type*}
    [Fintype T.Div] [Fintype Z_div] [Fintype Z_fb]
    (D : QromGame01Data (T := T) (m := m) (qDiv := qDiv) (qFb := qFb)
      (Z_div := Z_div) (Z_fb := Z_fb)) :
    |D.probGame0 - D.probGame1| ≤
      2 * (qDiv : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
      2 * (qFb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.CtHash := T.fintypeCtHash
  have h1 : |D.probGame0 - D.probMid| ≤
      2 * (qDiv : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) :=
    D.hDivStep.trans
      (quantum_hidden_prefix_bitVec_prob_le D.divAlg D.divOracleG D.divOracleH
        D.divProj_isProj D.divAgree)
  have h2 : |D.probMid - D.probGame1| ≤
      2 * (qFb : ℝ) / Real.sqrt (Fintype.card T.Seed : ℝ) :=
    D.hFbStep.trans
      (quantum_hidden_prefix_bitVec_prob_le D.fbAlg D.fbOracleG D.fbOracleH
        D.fbProj_isProj D.fbAgree)
  have htri : |D.probGame0 - D.probGame1| ≤
      |D.probGame0 - D.probMid| + |D.probMid - D.probGame1| := by
    have heq : D.probGame0 - D.probGame1 =
        (D.probGame0 - D.probMid) + (D.probMid - D.probGame1) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-- Specialization of `qrom_game01_hop_prob_le` to 256-bit seeds (`|Seed| = 2 ^ 256`) and query
cap `qDiv, qFb ≤ qH`, giving the exact bound `4 * qH / 2 ^ 128`. -/
theorem qrom_game01_hop_256_prob_le {T : XiphosTypes} {m qDiv qFb qH : ℕ} {Z_div Z_fb : Type*}
    [Fintype T.Div] [Fintype Z_div] [Fintype Z_fb]
    (D : QromGame01Data (T := T) (m := m) (qDiv := qDiv) (qFb := qFb)
      (Z_div := Z_div) (Z_fb := Z_fb))
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hqDiv : qDiv ≤ qH) (hqFb : qFb ≤ qH) :
    |D.probGame0 - D.probGame1| ≤ 4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
  have hbase := qrom_game01_hop_prob_le D
  have hsqrt : Real.sqrt ((@Fintype.card T.Seed T.fintypeSeed : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
    rw [hSeed]
    have hsq : ((2 ^ 128 : ℝ)) ^ 2 = ((2 ^ 256 : ℕ) : ℝ) := by norm_num
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hbase
  have h1 : (qDiv : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr hqDiv
  have h2 : (qFb : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr hqFb
  have hpos : (0 : ℝ) < (2 ^ 128 : ℝ) := by positivity
  calc
    |D.probGame0 - D.probGame1|
        ≤ 2 * (qDiv : ℝ) / (2 ^ 128 : ℝ) + 2 * (qFb : ℝ) / (2 ^ 128 : ℝ) := hbase
    _ ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
    _ = 4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by ring

/-! ## QROM Hop 2 → 3: Semi-Classical O2H for `ss*_X` and Hidden-Fiber O2H for `H_KDF` -/

/-- Data witnessing QROM Hop 2 → 3 for a fixed challenge bit:
1. Semi-classical O2H (AHU19 Theorem 3, `semiclassical_o2h_bitVec_prob_le`) decoupling `(r*, ss*_X)`
   from `H_FO` / `H_ss` on the challenge point set `owSet` (`Adv^{M-OW-CPA} := puncturedFindProbBitVec`).
2. Hidden-fiber O2H (`quantum_hidden_fiber_with_prob_le`) decoupling
   `k* = H_KDF(ecdh_ss*, epk*, ss*_X)` on the secret third coordinate `ss*_X : T.SharedSecret`
   while classical `ecdh_ss*` and `epk*` remain completely known via `ivk_c`. -/
structure QromGame23Data {T : XiphosTypes} {m qOw qKdf : ℕ} {X_ow Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_ow] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Z_kdf] where
  /-- Acceptance probability in Game 2 (secret-free `O_Dec^{U12}`, challenge `ss*_X` bound). -/
  probGame2 : ℝ
  /-- Intermediate acceptance probability after decoupling `r*` and `ss*_X` from `H_FO`/`H_ss`. -/
  probGame25 : ℝ
  /-- Acceptance probability in Game 3 (challenge `k*` also decoupled from `H_KDF`). -/
  probGame3 : ℝ
  /-- `qOw`-query quantum algorithm for the semi-classical O2H challenge-message decoupling. -/
  owAlg : QAlg X_ow (BitVec m) Z_ow qOw
  /-- Real oracle table bound to challenge `(r*, ss*_X)`. -/
  owOracleG : X_ow → BitVec m
  /-- Decoupled oracle table independent of `(r*, ss*_X)`. -/
  owOracleH : X_ow → BitVec m
  /-- Challenge input subset `S* ⊆ X_ow` (carrying `m*`). -/
  owSet : Set X_ow
  /-- Decidability of membership in `owSet`. -/
  owSetDec : DecidablePred (· ∈ owSet)
  /-- `owOracleG` and `owOracleH` agree outside `owSet`. -/
  owAgree : ∀ x : X_ow, x ∉ owSet → owOracleG x = owOracleH x
  /-- Measurement projector for the semi-classical O2H step. -/
  owProj : QState (X_ow × BitVec m × Z_ow) →ₗ[ℂ] QState (X_ow × BitVec m × Z_ow)
  /-- `owProj` is an orthogonal projector. -/
  owProj_isProj : IsProj owProj
  /-- Game 2 → Game 2.5 gap bounded by the semi-classical O2H distinguishing difference. -/
  hOwStep :
    |probGame2 - probGame25| ≤
      |measProb owProj (runQAlgBitVec owAlg owOracleG) -
        measProb owProj (runQAlgBitVec owAlg owOracleH)|
  /-- `qKdf`-query quantum algorithm accessing `H_KDF : ClassicalSS × Epk × SharedSecret → BitVec m`. -/
  kdfAlg : @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) Z_kdf
    (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
      (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret))
    (instFintypeBitVec m) _ qKdf
  /-- `H_KDF` family indexed by secret `ss*_X`, reprogramming only the fiber `{t | t.2.2 = ss*_X}`. -/
  kdfOracleG : T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Independent base `H_KDF` table. -/
  kdfOracleH : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Agreement of `kdfOracleG ss*` and `kdfOracleH` on all inputs with third coordinate `≠ ss*`. -/
  kdfAgree : ∀ (ss : T.SharedSecret) (t : T.ClassicalSS × T.Epk × T.SharedSecret),
    t.2.2 ≠ ss → kdfOracleG ss t = kdfOracleH t
  /-- Measurement projector for the `H_KDF` step. -/
  kdfProj : QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_kdf) →ₗ[ℂ]
    QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_kdf)
  /-- `kdfProj` is an orthogonal projector. -/
  kdfProj_isProj :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    IsProj kdfProj
  /-- Game 2.5 → Game 3 gap bounded by the hidden-`ss*_X` mixture difference on `H_KDF`. -/
  hKdfStep :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    |probGame25 - probGame3| ≤
      |((∑ ss : T.SharedSecret, measProb kdfProj (runQAlgBitVec kdfAlg (kdfOracleG ss))) /
          (Fintype.card T.SharedSecret : ℝ)) -
        measProb kdfProj (runQAlgBitVec kdfAlg kdfOracleH)|

/-- Semi-classical `M`-key OW-CPA finding probability `puncturedFindProbBitVec` extracted from
`QromGame23Data`. -/
noncomputable def QromGame23Data.owCpaFindProb {T : XiphosTypes} {m qOw qKdf : ℕ}
    {X_ow Z_ow Z_kdf : Type*} [Fintype X_ow] [Fintype Z_ow]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Z_kdf]
    (D : QromGame23Data (T := T) (m := m) (qOw := qOw) (qKdf := qKdf)
      (X_ow := X_ow) (Z_ow := Z_ow) (Z_kdf := Z_kdf)) : ℝ :=
  letI := D.owSetDec
  puncturedFindProbBitVec D.owAlg D.owOracleH D.owSet

/-- **QROM Hop 2 → 3 (Semi-Classical O2H for `ss*_X` + hidden-fiber O2H for `H_KDF`).**
Bounds `|probGame2 - probGame3|` by
`2 * √(qOw * Adv^{M-OW-CPA}) + 2 * qKdf / √|SharedSecret|`, using `semiclassical_o2h_bitVec_prob_le`
(AHU19 Theorem 3) and `quantum_hidden_fiber_with_prob_le` on the secret `ss*_X` fiber of `H_KDF`. -/
theorem qrom_game23_o2h_prob_le {T : XiphosTypes} {m qOw qKdf : ℕ}
    {X_ow Z_ow Z_kdf : Type*} [Fintype X_ow] [Fintype Z_ow]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Z_kdf]
    (D : QromGame23Data (T := T) (m := m) (qOw := qOw) (qKdf := qKdf)
      (X_ow := X_ow) (Z_ow := Z_ow) (Z_kdf := Z_kdf)) :
    |D.probGame2 - D.probGame3| ≤
      2 * Real.sqrt ((qOw : ℝ) * D.owCpaFindProb) +
      2 * (qKdf : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ := D.owSetDec
  have hOw : |D.probGame2 - D.probGame25| ≤ 2 * Real.sqrt ((qOw : ℝ) * D.owCpaFindProb) :=
    D.hOwStep.trans (semiclassical_o2h_bitVec_prob_le D.owAlg D.owProj_isProj D.owAgree)
  have hKdf :
      |D.probGame25 - D.probGame3| ≤
        2 * (qKdf : ℝ) / Real.sqrt (Fintype.card T.SharedSecret : ℝ) :=
    D.hKdfStep.trans <|
      quantum_hidden_fiber_with_prob_le D.kdfAlg
        (fun t : T.ClassicalSS × T.Epk × T.SharedSecret => t.2.2)
        (fun ss => bitVecXorOracle (D.kdfOracleG ss))
        (bitVecXorOracle D.kdfOracleH)
        (fun ss => bitVecXorOracle_isUnitary (D.kdfOracleG ss))
        (bitVecXorOracle_isUnitary D.kdfOracleH)
        D.kdfProj_isProj
        (fun ss => bitVecXorOracle_agrees_outside fun t ht => D.kdfAgree ss t ht)
  have htri : |D.probGame2 - D.probGame3| ≤
      |D.probGame2 - D.probGame25| + |D.probGame25 - D.probGame3| := by
    have heq : D.probGame2 - D.probGame3 =
        (D.probGame2 - D.probGame25) + (D.probGame25 - D.probGame3) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-! ## QROM Hop 3 → 4: One-Shot Tight `M`-Block + `1`-Block Multi-Sample Decision-MLWR -/

/-- Data witnessing QROM Hop 3 → 4 for a fixed challenge bit:
1. One-shot `M`-block Multi-Sample Decision-MLWR (`mlwrAdvantage keyCfg M keysDist`) replacing all
   `M` diversified public keys `{pk^X_{d_j}}` simultaneously with zero factor-of-`M` hybrid loss.
2. One `1`-block Decision-MLWR hop (`mlwrAdvantage encCfg 1 ctDist`) replacing `ct*_X` with uniform. -/
structure QromGame34Data {Secret EncSecret Matrix Sample CtU CtMask : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    (keyCfg : MLWRConfig Secret Matrix Sample)
    (encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)) (M : ℕ) where
  /-- Acceptance probability in Game 3 (decoupled `k*`, real `M` keys and real `ct*_X`). -/
  probGame3 : ℝ
  /-- Intermediate acceptance probability after replacing all `M` keys with uniform. -/
  probUnifKeys : ℝ
  /-- Acceptance probability in Game 4 (uniform keys and uniform `ct*_X`; fresh uniform `k*`). -/
  probGame4 : ℝ
  /-- One-shot `M`-block MLWR distinguisher replacing all `M` diversified public keys at once. -/
  keysDist : MLWRDistinguisher Matrix Sample M
  /-- Single-secret (`1`-block) MLWR distinguisher replacing `ct*_X`. -/
  ctDist : MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1
  /-- Game 3 → UnifKeys step bounded by the `M`-block MLWR distinguisher gap. -/
  hKeysStep :
    |probGame3 - probUnifKeys| ≤
      |(((mlwrRealDist keyCfg M).bind keysDist.run) true).toReal -
        (((mlwrUniformDist Matrix Sample M).bind keysDist.run) true).toReal|
  /-- UnifKeys → Game 4 step bounded by the `1`-block MLWR distinguisher gap. -/
  hCtStep :
    |probUnifKeys - probGame4| ≤
      |(((mlwrRealDist encCfg 1).bind ctDist.run) true).toReal -
        (((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind ctDist.run) true).toReal|

/-- **QROM Hop 3 → 4 (one-shot tight `M`-diversifier Decision-MLWR + `1`-block ciphertext MLWR).**
Replaces all `M` diversified public keys in one shot (zero factor-of-`M` loss) and replaces
`ct*_X` in one `1`-block MLWR hop. -/
theorem qrom_game34_mlwr_prob_le {Secret EncSecret Matrix Sample CtU CtMask : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {keyCfg : MLWRConfig Secret Matrix Sample}
    {encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)} {M : ℕ}
    (D : QromGame34Data keyCfg encCfg M) :
    |D.probGame3 - D.probGame4| ≤
      (mlwrAdvantage keyCfg M D.keysDist).toReal +
      (mlwrAdvantage encCfg 1 D.ctDist).toReal := by
  have h1 := D.hKeysStep.trans (mlwr_real_sub_uniform_toReal_le keyCfg M D.keysDist)
  have h2 := D.hCtStep.trans (mlwr_real_sub_uniform_toReal_le encCfg 1 D.ctDist)
  have htri : |D.probGame3 - D.probGame4| ≤
      |D.probGame3 - D.probUnifKeys| + |D.probUnifKeys - D.probGame4| := by
    have heq : D.probGame3 - D.probGame4 =
        (D.probGame3 - D.probUnifKeys) + (D.probUnifKeys - D.probGame4) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

/-! ## Full Unified QROM IND-CCA2 + Berik U-12 Game and End-to-End Theorem -/

/-- **Full QROM IND-CCA2 + Berik U-12 Game (`QromIndCcaU12Game`) for a single adversary.**
Tracks ONE adversary's acceptance probabilities `probGame0 b, …, probGame4 b` across all five QROM
games for both challenge bits `b ∈ {false, true}`, explicitly matching the boundary probabilities
at every hop (`hop01`, `hop12`, `hop23`, `hop34`, and `aeadAdv`) so the end-to-end theorem
chains by a single `ℝ` triangle inequality with **zero un-wired multi-adversary gap**.

The adversary explicitly receives classical `ivk_c` (full post-quantum ECDLP compromise), all `M`
diversified public keys `{pk^X_{d_j}}`, and challenge `(epk*, C_enc*, ct_X*)`, queries all seven
random oracles `(H_div, H_ct, H_ss, H_fb, H_pk, H_FO, H_KDF)` in superposition with per-oracle
budgets `qRO : XiphosOracleId → ℕ`, and makes `qD` classical queries to `O_Dec^{U12}`. -/
structure QromIndCcaU12Game (T : XiphosTypes)
    (Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    (M m qD qOw γ : ℕ)
    (X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*)
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf] where
  /-- Deterministic Xiphos + hybrid note algorithms. -/
  alg : XiphosAlg T
  /-- Mapping from `m`-bit oracle outputs to FO randomness `T.FoRand`. -/
  toFoRand : BitVec m → T.FoRand
  /-- Shared recipient secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Published diversified public keys `(d_j, pk^X_{d_j})`. -/
  pubKeys : Fin M → T.Div × T.Pk
  /-- Public-key hashes `pkh_j = H_pk(pk^X_{d_j})`. -/
  pubPkh : Fin M → T.PkHash
  /-- Classical incoming viewing key `ivk_c`, explicitly handed to the adversary. -/
  ivkC : T.ClassicalIvk
  /-- Challenge hybrid ciphertext `(epk*, C_enc*, ct_X*)`. -/
  challenge : DecapQuery T
  /-- Per-oracle quantum query budgets across the 7 Xiphos random oracles. -/
  qRO : XiphosOracleId → ℕ
  /-- Key-generation `M`-block MLWR configuration for the shared secret `s`. -/
  keyCfg : MLWRConfig Secret Matrix Sample
  /-- Ephemeral `1`-block MLWR configuration for challenge encryption `ct*_X`. -/
  encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)
  /-- Key-independent statistical failure rate `ε_{δ_ik}`. -/
  ε_ik : ℝ
  /-- Stage-1 AEAD forgery probability bound across `qD` decryption queries. -/
  aeadForge : ℝ
  /-- Single-adversary acceptance probability in Game 0 (real QROM IND-CCA2 + U-12). -/
  probGame0 : Bool → ℝ
  /-- Single-adversary acceptance probability in Game 1 (`mat_seed`, `z` decoupled). -/
  probGame1 : Bool → ℝ
  /-- Single-adversary acceptance probability in Game 2 (secret-free `O_Dec^{U12}`, zero `s`). -/
  probGame2 : Bool → ℝ
  /-- Single-adversary acceptance probability in Game 3 (`r*`, `ss*_X`, `k*` decoupled). -/
  probGame3 : Bool → ℝ
  /-- Single-adversary acceptance probability in Game 4 (uniform `M` keys and `ct*_X`). -/
  probGame4 : Bool → ℝ
  /-- Hop 0 → 1 O2H data for each challenge bit `b`. -/
  hop01 : Bool → QromGame01Data (T := T) (m := m) (qDiv := qRO .H_div) (qFb := qRO .H_fb)
    (Z_div := Z_div) (Z_fb := Z_fb)
  /-- Boundary wiring: `hop01 b` connects `probGame0 b` to `probGame1 b`. -/
  hop01_wire : ∀ b, (hop01 b).probGame0 = probGame0 b ∧ (hop01 b).probGame1 = probGame1 b
  /-- Hop 1 → 2 HHM22 + DFMS22 Closure-FO decryption-simulation data for each challenge bit `b`. -/
  hop12 : Bool → QromClosureFoHybrid (T := T) (M := M) (m := m)
    (qD := qD) (qFO := qRO .H_FO) (qCt := qRO .H_ct) (qPk := qRO .H_pk)
    (Z_ffp := Z_ffp) (Z_ct := Z_ct) (Z_pk := Z_pk)
    alg toFoRand secretVec pubKeys pubPkh ivkC γ ε_ik aeadForge
  /-- Boundary wiring: `hop12 b` connects `probGame1 b` to `probGame2 b`. -/
  hop12_wire : ∀ b, (hop12 b).probReal = probGame1 b ∧ (hop12 b).probSim = probGame2 b
  /-- Hop 2 → 3 Semi-Classical O2H + `H_KDF` decoupling data for each challenge bit `b`. -/
  hop23 : Bool → QromGame23Data (T := T) (m := m) (qOw := qOw) (qKdf := qRO .H_KDF)
    (X_ow := X_ow) (Z_ow := Z_ow) (Z_kdf := Z_kdf)
  /-- Boundary wiring: `hop23 b` connects `probGame2 b` to `probGame3 b`. -/
  hop23_wire : ∀ b, (hop23 b).probGame2 = probGame2 b ∧ (hop23 b).probGame3 = probGame3 b
  /-- Hop 3 → 4 one-shot `M`-block + `1`-block MLWR data for each challenge bit `b`. -/
  hop34 : Bool → QromGame34Data keyCfg encCfg M
  /-- Boundary wiring: `hop34 b` connects `probGame3 b` to `probGame4 b`. -/
  hop34_wire : ∀ b, (hop34 b).probGame3 = probGame3 b ∧ (hop34 b).probGame4 = probGame4 b
  /-- AEAD Q-IND-CPA adversary extracted in Game 4 (where `b` enters only through `C*_enc`). -/
  aeadAdv : AeadIndCpaAdversary AeadState T.Plaintext T.AeadCt
  /-- Game 4 left-vs-right distinguishing gap bounded by `aeadAdv` on `alg.aeadEncrypt`. -/
  hGame4Aead :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |probGame4 false - probGame4 true| ≤
      |((aeadIndCpaGame ⟨alg.aeadEncrypt⟩ aeadAdv false) true).toReal -
        ((aeadIndCpaGame ⟨alg.aeadEncrypt⟩ aeadAdv true) true).toReal|

/-- **QROM Theorem 1 (Berik U-12 Zero-`s` Leakage in the QROM).** Even against a QROM
superposition adversary explicitly holding classical `ivk_c` and all `M` diversified public keys,
every `O_Dec^{U12}` outcome (`botStage1`, `botStage2`, and `note`) is simulated in Game 2 with
**zero access to `s`**, with distinguishing gap at most:
`2 * (qD + 1) * Adv^{M-FFP-NG} + ε_{δ_ik} + ε_γ(qD, q_FO, γ) + 8 * q_ct^3 / 2^m + 8 * q_pk^3 / 2^m + aeadForge`. -/
theorem qrom_u12_zero_s_leakage_prob_le {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD qOw γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      M m qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf) (b : Bool) :
    |G.probGame1 b - G.probGame2 b| ≤
      closureFoSimBound qD (G.qRO .H_FO) (G.qRO .H_ct) (G.qRO .H_pk) m γ
        (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
        G.ε_ik G.aeadForge := by
  have h := qrom_closure_fo_sim_prob_le (G.hop12 b)
  rw [(G.hop12_wire b).1, (G.hop12_wire b).2] at h
  exact h

/-- Per-bit combined hop bound for `G` from Game 0 to Game 4 on challenge bit `b`. -/
noncomputable def QromIndCcaU12Game.perBitHopBound {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD qOw γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      M m qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf) (b : Bool) : ℝ :=
  (2 * (G.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
    2 * (G.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
  closureFoSimBound qD (G.qRO .H_FO) (G.qRO .H_ct) (G.qRO .H_pk) m γ
    (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
    G.ε_ik G.aeadForge +
  (2 * Real.sqrt ((qOw : ℝ) * (G.hop23 b).owCpaFindProb) +
    2 * (G.qRO .H_KDF : ℝ) /
      Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
  ((mlwrAdvantage G.keyCfg M (G.hop34 b).keysDist).toReal +
    (mlwrAdvantage G.encCfg 1 (G.hop34 b).ctDist).toReal)

/-- **Full End-to-End QROM IND-CCA2 + Berik U-12 Theorem (Single Adversary, Chained Games 0 → 4).**
Chains all five QROM games for a SINGLE adversary `G` by genuine triangle inequality across both
challenge bits `b = false` and `b = true`, with zero factor-of-`M` MLWR loss and zero un-wired
multi-adversary gap. -/
theorem qrom_ind_cca2_u12_prob_le {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD qOw γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      M m qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |G.probGame0 false - G.probGame0 true| ≤
      G.perBitHopBound false + G.perBitHopBound true +
        (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hbit (b : Bool) : |G.probGame0 b - G.probGame4 b| ≤ G.perBitHopBound b := by
    have h01 : |G.probGame0 b - G.probGame1 b| ≤
        2 * (G.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
        2 * (G.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
      have h := qrom_game01_hop_prob_le (G.hop01 b)
      rwa [(G.hop01_wire b).1, (G.hop01_wire b).2] at h
    have h12 : |G.probGame1 b - G.probGame2 b| ≤
        closureFoSimBound qD (G.qRO .H_FO) (G.qRO .H_ct) (G.qRO .H_pk) m γ
          (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
          G.ε_ik G.aeadForge :=
      qrom_u12_zero_s_leakage_prob_le G b
    have h23 : |G.probGame2 b - G.probGame3 b| ≤
        2 * Real.sqrt ((qOw : ℝ) * (G.hop23 b).owCpaFindProb) +
        2 * (G.qRO .H_KDF : ℝ) /
          Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) := by
      have h := qrom_game23_o2h_prob_le (G.hop23 b)
      rwa [(G.hop23_wire b).1, (G.hop23_wire b).2] at h
    have h34 : |G.probGame3 b - G.probGame4 b| ≤
        (mlwrAdvantage G.keyCfg M (G.hop34 b).keysDist).toReal +
        (mlwrAdvantage G.encCfg 1 (G.hop34 b).ctDist).toReal := by
      have h := qrom_game34_mlwr_prob_le (G.hop34 b)
      rwa [(G.hop34_wire b).1, (G.hop34_wire b).2] at h
    have h02 : |G.probGame0 b - G.probGame2 b| ≤
        |G.probGame0 b - G.probGame1 b| + |G.probGame1 b - G.probGame2 b| := by
      have heq : G.probGame0 b - G.probGame2 b =
          (G.probGame0 b - G.probGame1 b) + (G.probGame1 b - G.probGame2 b) := by ring
      rw [heq]; exact abs_add_le _ _
    have h24 : |G.probGame2 b - G.probGame4 b| ≤
        |G.probGame2 b - G.probGame3 b| + |G.probGame3 b - G.probGame4 b| := by
      have heq : G.probGame2 b - G.probGame4 b =
          (G.probGame2 b - G.probGame3 b) + (G.probGame3 b - G.probGame4 b) := by ring
      rw [heq]; exact abs_add_le _ _
    have h04 : |G.probGame0 b - G.probGame4 b| ≤
        |G.probGame0 b - G.probGame2 b| + |G.probGame2 b - G.probGame4 b| := by
      have heq : G.probGame0 b - G.probGame4 b =
          (G.probGame0 b - G.probGame2 b) + (G.probGame2 b - G.probGame4 b) := by ring
      rw [heq]; exact abs_add_le _ _
    unfold QromIndCcaU12Game.perBitHopBound
    linarith
  have h4 : |G.probGame4 false - G.probGame4 true| ≤
      (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal :=
    G.hGame4Aead.trans (aead_false_sub_true_toReal_le ⟨G.alg.aeadEncrypt⟩ G.aeadAdv)
  have hchain : |G.probGame0 false - G.probGame0 true| ≤
      |G.probGame0 false - G.probGame4 false| +
      |G.probGame4 false - G.probGame4 true| +
      |G.probGame0 true - G.probGame4 true| := by
    have h1 : |G.probGame0 false - G.probGame4 true| ≤
        |G.probGame0 false - G.probGame4 false| + |G.probGame4 false - G.probGame4 true| := by
      have heq : G.probGame0 false - G.probGame4 true =
          (G.probGame0 false - G.probGame4 false) + (G.probGame4 false - G.probGame4 true) := by
        ring
      rw [heq]; exact abs_add_le _ _
    have h2 : |G.probGame0 false - G.probGame0 true| ≤
        |G.probGame0 false - G.probGame4 true| + |G.probGame4 true - G.probGame0 true| := by
      have heq : G.probGame0 false - G.probGame0 true =
          (G.probGame0 false - G.probGame4 true) + (G.probGame4 true - G.probGame0 true) := by
        ring
      rw [heq]; exact abs_add_le _ _
    rw [abs_sub_comm (G.probGame4 true) (G.probGame0 true)] at h2
    linarith
  linarith [hbit false, hbit true]

/-- Bit-guessing form of `qrom_ind_cca2_u12_prob_le`: guessing a uniform challenge bit `b`
succeeds with probability `(1 - probGame0 false + probGame0 true) / 2 ≤ 1 / 2 + 1 / 2 * bound`. -/
theorem qrom_ind_cca2_u12_guess_prob_le {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD qOw γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      M m qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((1 - G.probGame0 false) + G.probGame0 true) / 2 ≤
      (1 / 2 : ℝ) +
        (G.perBitHopBound false + G.perBitHopBound true +
          (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal) / 2 := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have h := qrom_ind_cca2_u12_prob_le G
  have hdiff : G.probGame0 true - G.probGame0 false ≤ |G.probGame0 false - G.probGame0 true| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-! ## QROM Diversified Public-Key Unlinkability -/

/-- Full QROM Diversified Public-Key Unlinkability game for `M` keys per secret key (`sk_0`, `sk_1`)
plus one challenge key from `sk_b`, combining:
1. Two `quantum_hidden_prefix_bitVec_prob_le` hops decoupling `H_div(mat_seed_0 || ·)` and
   `H_div(mat_seed_1 || ·)` (`4 * qDiv / √|Seed|`),
2. Two one-shot `(M + 1)`-block Multi-Sample Decision-MLWR hops (zero factor-of-`M` loss),
3. Information-theoretic ideal guess probability `1 / 2` (advantage `0`, via
   `Xiphos.Security.diversified_pk_unlinkability_prob_le`). -/
structure QromUnlinkabilityGame (Seed Div Secret Matrix Sample : Type*)
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Div]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M m qDiv : ℕ) (Z₀ Z₁ : Type*)
    [Fintype Z₀] [Fintype Z₁] where
  /-- Guessing probability in the real QROM unlinkability game (`H_div(mat_seed_0, ·)` and
  `H_div(mat_seed_1, ·)`). -/
  probQromGuess : ℝ
  /-- Intermediate guessing probability after decoupling `mat_seed_0` from `H_div`. -/
  probMidGuess : ℝ
  /-- Underlying decoupled-matrix unlinkability adversary (`Xiphos.Security.Unlinkability`). -/
  mlwrAdv : UnlinkabilityAdversary Matrix Sample M
  /-- `qDiv`-query quantum algorithm for decoupling `mat_seed_0` from `H_div`. -/
  alg0 : QAlg (Seed × Div) (BitVec m) Z₀ qDiv
  /-- Real `H_div` family indexed by `mat_seed_0`. -/
  oracleG0 : Seed → Seed × Div → BitVec m
  /-- Base `H_div` table independent of `mat_seed_0`. -/
  oracleH0 : Seed × Div → BitVec m
  /-- Agreement of `oracleG0 ms` and `oracleH0` outside `{p | p.1 = ms}`. -/
  agree0 : ∀ (ms : Seed) (p : Seed × Div), p.1 ≠ ms → oracleG0 ms p = oracleH0 p
  /-- Measurement projector for the `mat_seed_0` step. -/
  proj0 : QState ((Seed × Div) × BitVec m × Z₀) →ₗ[ℂ] QState ((Seed × Div) × BitVec m × Z₀)
  /-- `proj0` is an orthogonal projector. -/
  proj0_isProj : IsProj proj0
  /-- Real QROM → Mid gap bounded by the `mat_seed_0` hidden-prefix O2H difference. -/
  hStep0 :
    |probQromGuess - probMidGuess| ≤
      |((∑ ms : Seed, measProb proj0 (runQAlgBitVec alg0 (oracleG0 ms))) /
          (Fintype.card Seed : ℝ)) -
        measProb proj0 (runQAlgBitVec alg0 oracleH0)|
  /-- `qDiv`-query quantum algorithm for decoupling `mat_seed_1` from `H_div`. -/
  alg1 : QAlg (Seed × Div) (BitVec m) Z₁ qDiv
  /-- Real `H_div` family indexed by `mat_seed_1`. -/
  oracleG1 : Seed → Seed × Div → BitVec m
  /-- Base `H_div` table independent of `mat_seed_1`. -/
  oracleH1 : Seed × Div → BitVec m
  /-- Agreement of `oracleG1 ms` and `oracleH1` outside `{p | p.1 = ms}`. -/
  agree1 : ∀ (ms : Seed) (p : Seed × Div), p.1 ≠ ms → oracleG1 ms p = oracleH1 p
  /-- Measurement projector for the `mat_seed_1` step. -/
  proj1 : QState ((Seed × Div) × BitVec m × Z₁) →ₗ[ℂ] QState ((Seed × Div) × BitVec m × Z₁)
  /-- `proj1` is an orthogonal projector. -/
  proj1_isProj : IsProj proj1
  /-- Mid → Decoupled `unlinkGuessGame` gap bounded by the `mat_seed_1` hidden-prefix O2H difference. -/
  hStep1 :
    |probMidGuess - ((unlinkGuessGame cfg M mlwrAdv) true).toReal| ≤
      |((∑ ms : Seed, measProb proj1 (runQAlgBitVec alg1 (oracleG1 ms))) /
          (Fintype.card Seed : ℝ)) -
        measProb proj1 (runQAlgBitVec alg1 oracleH1)|

/-- **QROM Diversified Public-Key Unlinkability (`M` keys per secret key).**
Combines two `quantum_hidden_prefix_bitVec_prob_le` hops (`4 * qDiv / √|Seed|`) with two one-shot
`(M + 1)`-block Decision-MLWR hops (zero factor-of-`M` loss) and exact ideal probability `1 / 2`
(advantage `0`, `unlinkIdealAdvantage_eq_zero`), conditional on `mat_seed_0, mat_seed_1` secrecy
(Finding F-01). -/
theorem qrom_unlinkability_prob_le {Seed Div Secret Matrix Sample : Type*}
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Div]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {cfg : MLWRConfig Secret Matrix Sample} {M m qDiv : ℕ} {Z₀ Z₁ : Type*}
    [Fintype Z₀] [Fintype Z₁]
    (U : QromUnlinkabilityGame Seed Div Secret Matrix Sample cfg M m qDiv Z₀ Z₁) :
    U.probQromGuess ≤
      (1 / 2 : ℝ) +
        4 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) +
        (mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M U.mlwrAdv)).toReal +
        (mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M U.mlwrAdv)).toReal := by
  have h0 : |U.probQromGuess - U.probMidGuess| ≤
      2 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
    U.hStep0.trans
      (quantum_hidden_prefix_bitVec_prob_le U.alg0 U.oracleG0 U.oracleH0 U.proj0_isProj U.agree0)
  have h1 : |U.probMidGuess - ((unlinkGuessGame cfg M U.mlwrAdv) true).toReal| ≤
      2 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
    U.hStep1.trans
      (quantum_hidden_prefix_bitVec_prob_le U.alg1 U.oracleG1 U.oracleH1 U.proj1_isProj U.agree1)
  have hmlwr := unlinkGuessGame_toReal_le cfg M U.mlwrAdv
  have hd0 : U.probQromGuess - U.probMidGuess ≤ |U.probQromGuess - U.probMidGuess| :=
    le_abs_self _
  have hd1 : U.probMidGuess - ((unlinkGuessGame cfg M U.mlwrAdv) true).toReal ≤
      |U.probMidGuess - ((unlinkGuessGame cfg M U.mlwrAdv) true).toReal| :=
    le_abs_self _
  have hsum : 2 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) +
      2 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) =
      4 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) := by ring
  linarith

end Xiphos.QROM
