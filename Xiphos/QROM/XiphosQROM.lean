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

Chains all QROM game hops end-to-end for `M`-diversifier Xiphos with Berik U-12 deferred note
decryption against a **single** quantum adversary querying
`(H_div, H_ct, H_ss, H_fb, H_pk, H_FO, H_KDF)` in superposition, holding classical `ivk_c` and all
`M` diversified public keys, and making `qD` classical queries to `O_Dec^{U12}`.

## Proof route

1. **Hop 0 → 1** (`qrom_game01_hop_prob_le`): hidden-prefix O2H on `H_div(mat_seed || d)` and
   `H_fb(z || cth)`.
2. **Hop 1 → 2 / Theorem 1** (`qrom_u12_zero_s_leakage_prob_le`): HHM22 + DFMS22 secret-free
   `O_Dec^{U12}` simulation (zero access to `s`).
3. **Hop 2 → 3** (`qrom_game23_o2h_prob_le`): semi-classical O2H (AHU19 Theorem 3) for `(r*, ss*_X)`
   plus hidden-fiber O2H on the `ss*_X` coordinate of `H_KDF(ecdh_ss*, epk*, ss*_X)`.
4. **Hop 3 → 4 & Game 4** (`qrom_game34_mlwr_prob_le`, `qrom_ind_cca2_u12_prob_le`): one-shot
   `M`-block + `1`-block Multi-Sample Decision-MLWR (zero factor-of-`M` loss) and AEAD Q-IND-CPA.
5. **Unlinkability** (`qrom_unlinkability_prob_le`): two hidden-prefix O2H hops on `mat_seed_0,
   mat_seed_1` plus two one-shot `(M + 1)`-block Decision-MLWR hops and ideal advantage `0`.

## Scope and residual assumptions

`QromGame01Data`, `QromGame23Data`, `QromGame34Data`, `hGame4Aead`, `QromUnlinkabilityGame`, and
`QromClosureFoHybrid.hCollStep` discharge their bounds directly from the compiled `O2H`,
`CompressedOracle`, `MLWR`, `Unlinkability`, and `AEAD` theorems modulo their explicit projection
inequalities. `QromClosureFoHybrid.hExtStep` and `hFfpStep` remain explicit multi-query hybrid
fields; `M-FFP-NG`, `ε_ik`, `γ`-spreadness, AEAD integrity/Q-IND-CPA, `M`-key OW-CPA, Multi-Sample
Decision-MLWR, and `mat_seed` secrecy (Finding F-01) appear explicitly as terms in the bounds.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal

/-! ## `ℝ≥0∞` to `ℝ` bridge for `PMF` advantages (`MLWR` and `Unlinkability`) -/

/-- For any `μ : PMF Bool`, `μ b ≠ ⊤` because `μ b ≤ 1`. -/
theorem pmf_apply_ne_top (μ : PMF Bool) (b : Bool) : μ b ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ b)

/-- Every `pmfDist μ ν` is finite. -/
theorem pmfDist_ne_top (μ ν : PMF Bool) : pmfDist μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmfDist_le_one μ ν)

/-- Exact bridge: `|(μ true).toReal - (ν true).toReal| = (pmfDist μ ν).toReal`. -/
theorem pmfDist_toReal_eq_abs (μ ν : PMF Bool) :
    |(μ true).toReal - (ν true).toReal| = (pmfDist μ ν).toReal := by
  rcases le_total (μ true) (ν true) with hle | hle
  · have hmax : pmfDist μ ν = ν true - μ true := by
      unfold pmfDist; rw [tsub_eq_zero_of_le hle, max_eq_right zero_le]
    rw [hmax, ENNReal.toReal_sub_of_le hle (pmf_apply_ne_top ν true),
      abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono (pmf_apply_ne_top ν true) hle))]
    ring
  · have hmax : pmfDist μ ν = μ true - ν true := by
      unfold pmfDist; rw [tsub_eq_zero_of_le hle, max_eq_left zero_le]
    rw [hmax, ENNReal.toReal_sub_of_le hle (pmf_apply_ne_top μ true),
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (pmf_apply_ne_top μ true) hle))]

/-- Real-valued Decision-MLWR distinguishing bound from `Xiphos.Security.mlwrAdvantage`. -/
theorem mlwr_real_sub_uniform_toReal_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) (D : MLWRDistinguisher Matrix Sample M) :
    |(((mlwrRealDist cfg M).bind D.run) true).toReal -
      (((mlwrUniformDist Matrix Sample M).bind D.run) true).toReal| ≤
      (mlwrAdvantage cfg M D).toReal := by
  rw [pmfDist_toReal_eq_abs]; rfl

/-- Real-valued AEAD IND-CPA distinguishing bound from `Xiphos.Security.aeadIndCpaAdvantage`. -/
theorem aead_false_sub_true_toReal_le {Key State Plaintext Ciphertext : Type*}
    [Fintype Key] [Nonempty Key] (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) :
    |((aeadIndCpaGame scheme A false) true).toReal -
      ((aeadIndCpaGame scheme A true) true).toReal| ≤
      (aeadIndCpaAdvantage scheme A).toReal := by
  rw [pmfDist_toReal_eq_abs]; rfl

/-- Real-valued `M`-key unlinkability bound from `diversified_pk_unlinkability_prob_le`. -/
theorem unlinkGuessGame_toReal_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) (A : UnlinkabilityAdversary Matrix Sample M) :
    ((unlinkGuessGame cfg M A) true).toReal ≤
      (1 / 2 : ℝ) +
        (mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A)).toReal +
        (mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A)).toReal := by
  have h1 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have h2 := pmfDist_ne_top ((mlwrRealDist cfg (M + 1)).bind (unlinkDist0 cfg M A).run)
    ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist0 cfg M A).run)
  have h3 := pmfDist_ne_top ((mlwrRealDist cfg (M + 1)).bind (unlinkDist1 Matrix Sample M A).run)
    ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist1 Matrix Sample M A).run)
  have hmono := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩)
    (diversified_pk_unlinkability_prob_le cfg M A)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3, ENNReal.toReal_add h1 h2] at hmono
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by rw [ENNReal.toReal_inv]; norm_num
  rwa [hhalf] at hmono

/-! ## QROM Hop 0 → 1: Decoupling `H_div(mat_seed || d)` and `H_fb(z || cth)` via O2H -/

/-- Data witnessing QROM Hop 0 → 1 via two hidden-prefix comparisons on `H_div` and `H_fb`. -/
structure QromGame01Data {T : XiphosTypes} {m qDiv qFb : ℕ} {Z_div Z_fb : Type*}
    [Fintype T.Div] [Fintype Z_div] [Fintype Z_fb] where
  /-- Acceptance probability in Game 0. -/
  probGame0 : ℝ
  /-- Intermediate acceptance probability after decoupling `H_div`. -/
  probMid : ℝ
  /-- Acceptance probability in Game 1 (both `mat_seed` and `z` decoupled). -/
  probGame1 : ℝ
  /-- `qDiv`-query quantum algorithm accessing `H_div`. -/
  divAlg : @QAlg (T.Seed × T.Div) (BitVec m) Z_div
    (@instFintypeProd T.Seed T.Div T.fintypeSeed _) (instFintypeBitVec m) _ qDiv
  /-- Real `H_div` family indexed by `mat_seed`. -/
  divOracleG : T.Seed → T.Seed × T.Div → BitVec m
  /-- Base `H_div` table. -/
  divOracleH : T.Seed × T.Div → BitVec m
  /-- Agreement off `{p | p.1 = ms}`. -/
  divAgree : ∀ (ms : T.Seed) (p : T.Seed × T.Div), p.1 ≠ ms → divOracleG ms p = divOracleH p
  /-- Measurement projector for the `H_div` step. -/
  divProj : QState ((T.Seed × T.Div) × BitVec m × Z_div) →ₗ[ℂ]
    QState ((T.Seed × T.Div) × BitVec m × Z_div)
  /-- `divProj` is an orthogonal projector. -/
  divProj_isProj : letI : Fintype T.Seed := T.fintypeSeed; IsProj divProj
  /-- Game 0 → Mid gap bounded by the `H_div` hidden-prefix mixture difference. -/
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
  /-- Real `H_fb` family indexed by `z`. -/
  fbOracleG : T.Seed → T.Seed × T.CtHash → BitVec m
  /-- Base `H_fb` table. -/
  fbOracleH : T.Seed × T.CtHash → BitVec m
  /-- Agreement off `{p | p.1 = z}`. -/
  fbAgree : ∀ (z : T.Seed) (p : T.Seed × T.CtHash), p.1 ≠ z → fbOracleG z p = fbOracleH p
  /-- Measurement projector for the `H_fb` step. -/
  fbProj : QState ((T.Seed × T.CtHash) × BitVec m × Z_fb) →ₗ[ℂ]
    QState ((T.Seed × T.CtHash) × BitVec m × Z_fb)
  /-- `fbProj` is an orthogonal projector. -/
  fbProj_isProj :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
    IsProj fbProj
  /-- Mid → Game 1 gap bounded by the `H_fb` hidden-prefix mixture difference. -/
  hFbStep :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
    |probMid - probGame1| ≤
      |((∑ z : T.Seed, measProb fbProj (runQAlgBitVec fbAlg (fbOracleG z))) /
          (Fintype.card T.Seed : ℝ)) -
        measProb fbProj (runQAlgBitVec fbAlg fbOracleH)|

/-- **QROM Hop 0 → 1 (decoupling `mat_seed` and `z`).** Bounds `|probGame0 - probGame1|` by
`2 * qDiv / √|Seed| + 2 * qFb / √|Seed|`. -/
theorem qrom_game01_hop_prob_le {T : XiphosTypes} {m qDiv qFb : ℕ} {Z_div Z_fb : Type*}
    [Fintype T.Div] [Fintype Z_div] [Fintype Z_fb]
    (D : QromGame01Data (T := T) (m := m) (qDiv := qDiv) (qFb := qFb)
      (Z_div := Z_div) (Z_fb := Z_fb)) :
    |D.probGame0 - D.probGame1| ≤
      2 * (qDiv : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
      2 * (qFb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Seed := T.decEqSeed
  let _ : Nonempty T.Seed := T.nonemptySeed; let _ : Fintype T.CtHash := T.fintypeCtHash
  have h1 := D.hDivStep.trans
    (quantum_hidden_prefix_bitVec_prob_le D.divAlg D.divOracleG D.divOracleH
      D.divProj_isProj D.divAgree)
  have h2 := D.hFbStep.trans
    (quantum_hidden_prefix_bitVec_prob_le D.fbAlg D.fbOracleG D.fbOracleH
      D.fbProj_isProj D.fbAgree)
  linarith [abs_sub_le D.probGame0 D.probMid D.probGame1]

/-- Specialization of `qrom_game01_hop_prob_le` to 256-bit seeds and `qDiv, qFb ≤ qH`. -/
theorem qrom_game01_hop_256_prob_le {T : XiphosTypes} {m qDiv qFb qH : ℕ} {Z_div Z_fb : Type*}
    [Fintype T.Div] [Fintype Z_div] [Fintype Z_fb]
    (D : QromGame01Data (T := T) (m := m) (qDiv := qDiv) (qFb := qFb)
      (Z_div := Z_div) (Z_fb := Z_fb))
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256) (hqDiv : qDiv ≤ qH) (hqFb : qFb ≤ qH) :
    |D.probGame0 - D.probGame1| ≤ 4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
  have hbase := qrom_game01_hop_prob_le D
  have hsqrt : Real.sqrt ((@Fintype.card T.Seed T.fintypeSeed : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
    rw [hSeed, show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hbase
  have h1 : (qDiv : ℝ) ≤ qH := Nat.cast_le.mpr hqDiv
  have h2 : (qFb : ℝ) ≤ qH := Nat.cast_le.mpr hqFb
  calc
    |D.probGame0 - D.probGame1|
        ≤ 2 * (qDiv : ℝ) / (2 ^ 128 : ℝ) + 2 * (qFb : ℝ) / (2 ^ 128 : ℝ) := hbase
    _ ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
    _ = 4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by ring

/-! ## QROM Hop 2 → 3: Semi-Classical O2H for `ss*_X` and Hidden-Fiber O2H for `H_KDF` -/

/-- Data witnessing QROM Hop 2 → 3: semi-classical O2H (AHU19 Theorem 3) on `owSet` and
hidden-fiber O2H on the secret `ss*_X` coordinate of `H_KDF(ecdh_ss*, epk*, ss*_X)`. -/
structure QromGame23Data {T : XiphosTypes} {m qOw qKdf : ℕ} {X_ow Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_ow] [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Z_kdf] where
  /-- Acceptance probability in Game 2. -/
  probGame2 : ℝ
  /-- Intermediate acceptance probability after decoupling `r*` and `ss*_X`. -/
  probGame25 : ℝ
  /-- Acceptance probability in Game 3 (`k*` also decoupled). -/
  probGame3 : ℝ
  /-- `qOw`-query quantum algorithm for challenge-message decoupling. -/
  owAlg : QAlg X_ow (BitVec m) Z_ow qOw
  /-- Real oracle table bound to `(r*, ss*_X)`. -/
  owOracleG : X_ow → BitVec m
  /-- Decoupled oracle table. -/
  owOracleH : X_ow → BitVec m
  /-- Challenge input subset `S* ⊆ X_ow`. -/
  owSet : Set X_ow
  /-- Decidability of `owSet`. -/
  owSetDec : DecidablePred (· ∈ owSet)
  /-- Agreement outside `owSet`. -/
  owAgree : ∀ x : X_ow, x ∉ owSet → owOracleG x = owOracleH x
  /-- Measurement projector for the semi-classical O2H step. -/
  owProj : QState (X_ow × BitVec m × Z_ow) →ₗ[ℂ] QState (X_ow × BitVec m × Z_ow)
  /-- `owProj` is an orthogonal projector. -/
  owProj_isProj : IsProj owProj
  /-- Game 2 → Game 2.5 gap bounded by the semi-classical O2H difference. -/
  hOwStep :
    |probGame2 - probGame25| ≤
      |measProb owProj (runQAlgBitVec owAlg owOracleG) -
        measProb owProj (runQAlgBitVec owAlg owOracleH)|
  /-- `qKdf`-query quantum algorithm accessing `H_KDF`. -/
  kdfAlg : @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) Z_kdf
    (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
      (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret))
    (instFintypeBitVec m) _ qKdf
  /-- `H_KDF` family indexed by secret `ss*_X`. -/
  kdfOracleG : T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Base `H_KDF` table. -/
  kdfOracleH : T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m
  /-- Agreement off the fiber `{t | t.2.2 = ss}`. -/
  kdfAgree : ∀ (ss : T.SharedSecret) (t : T.ClassicalSS × T.Epk × T.SharedSecret),
    t.2.2 ≠ ss → kdfOracleG ss t = kdfOracleH t
  /-- Measurement projector for the `H_KDF` step. -/
  kdfProj : QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_kdf) →ₗ[ℂ]
    QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_kdf)
  /-- `kdfProj` is an orthogonal projector. -/
  kdfProj_isProj : letI : Fintype T.SharedSecret := T.fintypeSharedSecret; IsProj kdfProj
  /-- Game 2.5 → Game 3 gap bounded by the hidden-`ss*_X` mixture difference. -/
  hKdfStep :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    |probGame25 - probGame3| ≤
      |((∑ ss : T.SharedSecret, measProb kdfProj (runQAlgBitVec kdfAlg (kdfOracleG ss))) /
          (Fintype.card T.SharedSecret : ℝ)) -
        measProb kdfProj (runQAlgBitVec kdfAlg kdfOracleH)|

/-- Semi-classical `M`-key OW-CPA finding probability from `QromGame23Data`. -/
noncomputable def QromGame23Data.owCpaFindProb {T : XiphosTypes} {m qOw qKdf : ℕ}
    {X_ow Z_ow Z_kdf : Type*} [Fintype X_ow] [Fintype Z_ow]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype Z_kdf]
    (D : QromGame23Data (T := T) (m := m) (qOw := qOw) (qKdf := qKdf)
      (X_ow := X_ow) (Z_ow := Z_ow) (Z_kdf := Z_kdf)) : ℝ :=
  letI := D.owSetDec; puncturedFindProbBitVec D.owAlg D.owOracleH D.owSet

/-- **QROM Hop 2 → 3 (Semi-Classical O2H + hidden-fiber `H_KDF`).** Bounds
`|probGame2 - probGame3|` by `2 * √(qOw * owCpaFindProb) + 2 * qKdf / √|SharedSecret|`. -/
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
  have hOw := D.hOwStep.trans (semiclassical_o2h_bitVec_prob_le D.owAlg D.owProj_isProj D.owAgree)
  have hKdf : |D.probGame25 - D.probGame3| ≤
      2 * (qKdf : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) :=
    D.hKdfStep.trans <|
      quantum_hidden_fiber_with_prob_le D.kdfAlg (fun t => t.2.2)
        (fun ss => bitVecXorOracle (D.kdfOracleG ss)) (bitVecXorOracle D.kdfOracleH)
        (fun ss => bitVecXorOracle_isUnitary _) (bitVecXorOracle_isUnitary _)
        D.kdfProj_isProj (fun ss => bitVecXorOracle_agrees_outside fun t ht => D.kdfAgree ss t ht)
  unfold QromGame23Data.owCpaFindProb
  linarith [abs_sub_le D.probGame2 D.probGame25 D.probGame3]

/-! ## QROM Hop 3 → 4: One-Shot Tight `M`-Block + `1`-Block Multi-Sample Decision-MLWR -/

/-- Data witnessing QROM Hop 3 → 4: one-shot `M`-block key MLWR plus `1`-block ciphertext MLWR. -/
structure QromGame34Data {Secret EncSecret Matrix Sample CtU CtMask : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    (keyCfg : MLWRConfig Secret Matrix Sample)
    (encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)) (M : ℕ) where
  /-- Acceptance probability in Game 3. -/
  probGame3 : ℝ
  /-- Intermediate acceptance probability with uniform `M` keys. -/
  probUnifKeys : ℝ
  /-- Acceptance probability in Game 4 (uniform keys and `ct*_X`). -/
  probGame4 : ℝ
  /-- One-shot `M`-block key MLWR distinguisher. -/
  keysDist : MLWRDistinguisher Matrix Sample M
  /-- `1`-block ciphertext MLWR distinguisher. -/
  ctDist : MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1
  /-- Game 3 → UnifKeys gap bounded by `keysDist`. -/
  hKeysStep :
    |probGame3 - probUnifKeys| ≤
      |(((mlwrRealDist keyCfg M).bind keysDist.run) true).toReal -
        (((mlwrUniformDist Matrix Sample M).bind keysDist.run) true).toReal|
  /-- UnifKeys → Game 4 gap bounded by `ctDist`. -/
  hCtStep :
    |probUnifKeys - probGame4| ≤
      |(((mlwrRealDist encCfg 1).bind ctDist.run) true).toReal -
        (((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind ctDist.run) true).toReal|

/-- **QROM Hop 3 → 4 (one-shot tight `M`-block + `1`-block Decision-MLWR).** -/
theorem qrom_game34_mlwr_prob_le {Secret EncSecret Matrix Sample CtU CtMask : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {keyCfg : MLWRConfig Secret Matrix Sample}
    {encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)} {M : ℕ}
    (D : QromGame34Data keyCfg encCfg M) :
    |D.probGame3 - D.probGame4| ≤
      (mlwrAdvantage keyCfg M D.keysDist).toReal + (mlwrAdvantage encCfg 1 D.ctDist).toReal := by
  have h1 := D.hKeysStep.trans (mlwr_real_sub_uniform_toReal_le keyCfg M D.keysDist)
  have h2 := D.hCtStep.trans (mlwr_real_sub_uniform_toReal_le encCfg 1 D.ctDist)
  linarith [abs_sub_le D.probGame3 D.probUnifKeys D.probGame4]

/-! ## Full Unified QROM IND-CCA2 + Berik U-12 Game and End-to-End Theorem -/

/-- **Full QROM IND-CCA2 + Berik U-12 Game for a single adversary.** Tracks `probGame0 .. probGame4`
for both challenge bits with matching boundary wiring across all four hops and Game 4 AEAD. -/
structure QromIndCcaU12Game (T : XiphosTypes)
    (Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    (M m qD qOw γ : ℕ) (X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*)
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf] where
  /-- Xiphos + hybrid note algorithms. -/
  alg : XiphosAlg T
  /-- Decoder from `BitVec m` to `T.FoRand`. -/
  toFoRand : BitVec m → T.FoRand
  /-- Shared recipient secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Published diversified public keys `(d_j, pk^X_{d_j})`. -/
  pubKeys : Fin M → T.Div × T.Pk
  /-- Public-key hashes `pkh_j = H_pk(pk^X_{d_j})`. -/
  pubPkh : Fin M → T.PkHash
  /-- Classical incoming viewing key `ivk_c` exposed to the adversary. -/
  ivkC : T.ClassicalIvk
  /-- Challenge hybrid ciphertext. -/
  challenge : DecapQuery T
  /-- Per-oracle quantum query budgets. -/
  qRO : XiphosOracleId → ℕ
  /-- `M`-block key MLWR configuration. -/
  keyCfg : MLWRConfig Secret Matrix Sample
  /-- `1`-block ciphertext MLWR configuration. -/
  encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)
  /-- Key-independent failure rate `ε_{δ_ik}`. -/
  ε_ik : ℝ
  /-- Stage-1 AEAD forgery bound. -/
  aeadForge : ℝ
  /-- Game 0 probability. -/
  probGame0 : Bool → ℝ
  /-- Game 1 probability. -/
  probGame1 : Bool → ℝ
  /-- Game 2 probability (secret-free `O_Dec^{U12}`). -/
  probGame2 : Bool → ℝ
  /-- Game 3 probability (`r*, ss*_X, k*` decoupled). -/
  probGame3 : Bool → ℝ
  /-- Game 4 probability (uniform keys and `ct*_X`). -/
  probGame4 : Bool → ℝ
  /-- Hop 0 → 1 data. -/
  hop01 : Bool → QromGame01Data (T := T) (m := m) (qDiv := qRO .H_div) (qFb := qRO .H_fb)
    (Z_div := Z_div) (Z_fb := Z_fb)
  /-- Hop 0 → 1 boundary wiring. -/
  hop01_wire : ∀ b, (hop01 b).probGame0 = probGame0 b ∧ (hop01 b).probGame1 = probGame1 b
  /-- Hop 1 → 2 Closure-FO data. -/
  hop12 : Bool → QromClosureFoHybrid (T := T) (M := M) (m := m)
    (qD := qD) (qFO := qRO .H_FO) (qCt := qRO .H_ct) (qPk := qRO .H_pk)
    (Z_ffp := Z_ffp) (Z_ct := Z_ct) (Z_pk := Z_pk)
    alg toFoRand secretVec pubKeys pubPkh ivkC γ ε_ik aeadForge
  /-- Hop 1 → 2 boundary wiring. -/
  hop12_wire : ∀ b, (hop12 b).probReal = probGame1 b ∧ (hop12 b).probSim = probGame2 b
  /-- Hop 2 → 3 O2H + `H_KDF` data. -/
  hop23 : Bool → QromGame23Data (T := T) (m := m) (qOw := qOw) (qKdf := qRO .H_KDF)
    (X_ow := X_ow) (Z_ow := Z_ow) (Z_kdf := Z_kdf)
  /-- Hop 2 → 3 boundary wiring. -/
  hop23_wire : ∀ b, (hop23 b).probGame2 = probGame2 b ∧ (hop23 b).probGame3 = probGame3 b
  /-- Hop 3 → 4 MLWR data. -/
  hop34 : Bool → QromGame34Data keyCfg encCfg M
  /-- Hop 3 → 4 boundary wiring. -/
  hop34_wire : ∀ b, (hop34 b).probGame3 = probGame3 b ∧ (hop34 b).probGame4 = probGame4 b
  /-- Game 4 AEAD Q-IND-CPA adversary. -/
  aeadAdv : AeadIndCpaAdversary AeadState T.Plaintext T.AeadCt
  /-- Game 4 left-vs-right gap bounded by `aeadAdv`. -/
  hGame4Aead :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |probGame4 false - probGame4 true| ≤
      |((aeadIndCpaGame ⟨alg.aeadEncrypt⟩ aeadAdv false) true).toReal -
        ((aeadIndCpaGame ⟨alg.aeadEncrypt⟩ aeadAdv true) true).toReal|

section IndCcaTheorems

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {M m qD qOw γ : ℕ} {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
  [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
  [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
  (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
    M m qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)

/-- **QROM Theorem 1 (Berik U-12 Zero-`s` Leakage).** Simulates all three `O_Dec^{U12}` outcomes
in Game 2 with zero access to `s` despite classical `ivk_c`, bounded by `closureFoSimBound`. -/
theorem qrom_u12_zero_s_leakage_prob_le (b : Bool) :
    |G.probGame1 b - G.probGame2 b| ≤
      closureFoSimBound qD (G.qRO .H_FO) (G.qRO .H_ct) (G.qRO .H_pk) m γ
        (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
        G.ε_ik G.aeadForge := by
  have h := qrom_closure_fo_sim_prob_le (G.hop12 b)
  rwa [(G.hop12_wire b).1, (G.hop12_wire b).2] at h

/-- Per-bit combined hop bound for `G` from Game 0 to Game 4 on challenge bit `b`. -/
noncomputable def QromIndCcaU12Game.perBitHopBound (b : Bool) : ℝ :=
  (2 * (G.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
    2 * (G.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
  closureFoSimBound qD (G.qRO .H_FO) (G.qRO .H_ct) (G.qRO .H_pk) m γ
    (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
    G.ε_ik G.aeadForge +
  (2 * Real.sqrt ((qOw : ℝ) * (G.hop23 b).owCpaFindProb) +
    2 * (G.qRO .H_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
  ((mlwrAdvantage G.keyCfg M (G.hop34 b).keysDist).toReal +
    (mlwrAdvantage G.encCfg 1 (G.hop34 b).ctDist).toReal)

/-- **Full End-to-End QROM IND-CCA2 + Berik U-12 Theorem (Single Adversary, Games 0 → 4).**
Chains all five games for one adversary `G` with zero factor-of-`M` MLWR loss. -/
theorem qrom_ind_cca2_u12_prob_le :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |G.probGame0 false - G.probGame0 true| ≤
      G.perBitHopBound false + G.perBitHopBound true +
        (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hbit (b : Bool) : |G.probGame0 b - G.probGame4 b| ≤ G.perBitHopBound b := by
    have h01 := qrom_game01_hop_prob_le (G.hop01 b)
    rw [(G.hop01_wire b).1, (G.hop01_wire b).2] at h01
    have h12 := qrom_u12_zero_s_leakage_prob_le G b
    have h23 := qrom_game23_o2h_prob_le (G.hop23 b)
    rw [(G.hop23_wire b).1, (G.hop23_wire b).2] at h23
    have h34 := qrom_game34_mlwr_prob_le (G.hop34 b)
    rw [(G.hop34_wire b).1, (G.hop34_wire b).2] at h34
    unfold QromIndCcaU12Game.perBitHopBound
    linarith [abs_sub_le (G.probGame0 b) (G.probGame1 b) (G.probGame2 b),
      abs_sub_le (G.probGame2 b) (G.probGame3 b) (G.probGame4 b),
      abs_sub_le (G.probGame0 b) (G.probGame2 b) (G.probGame4 b)]
  have h4 := G.hGame4Aead.trans (aead_false_sub_true_toReal_le ⟨G.alg.aeadEncrypt⟩ G.aeadAdv)
  have ht1 := abs_sub_le (G.probGame0 false) (G.probGame4 false) (G.probGame4 true)
  have ht2 := abs_sub_le (G.probGame0 false) (G.probGame4 true) (G.probGame0 true)
  rw [abs_sub_comm (G.probGame4 true) (G.probGame0 true)] at ht2
  linarith [hbit false, hbit true]

/-- Bit-guessing form of `qrom_ind_cca2_u12_prob_le`. -/
theorem qrom_ind_cca2_u12_guess_prob_le :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((1 - G.probGame0 false) + G.probGame0 true) / 2 ≤
      (1 / 2 : ℝ) +
        (G.perBitHopBound false + G.perBitHopBound true +
          (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal) / 2 := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hdiff : G.probGame0 true - G.probGame0 false ≤ |G.probGame0 false - G.probGame0 true| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith [qrom_ind_cca2_u12_prob_le G]

end IndCcaTheorems

/-! ## QROM Diversified Public-Key Unlinkability -/

/-- Full QROM Diversified Public-Key Unlinkability game for `M` keys per secret key plus one
challenge key, combining two hidden-prefix O2H hops on `mat_seed_0, mat_seed_1` with two one-shot
`(M + 1)`-block Decision-MLWR hops. -/
structure QromUnlinkabilityGame (Seed Div Secret Matrix Sample : Type*)
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Div]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M m qDiv : ℕ) (Z₀ Z₁ : Type*)
    [Fintype Z₀] [Fintype Z₁] where
  /-- Guessing probability in the real QROM unlinkability game. -/
  probQromGuess : ℝ
  /-- Intermediate guessing probability after decoupling `mat_seed_0`. -/
  probMidGuess : ℝ
  /-- Underlying decoupled-matrix unlinkability adversary. -/
  mlwrAdv : UnlinkabilityAdversary Matrix Sample M
  /-- `qDiv`-query quantum algorithm for decoupling `mat_seed_0`. -/
  alg0 : QAlg (Seed × Div) (BitVec m) Z₀ qDiv
  /-- Real `H_div` family indexed by `mat_seed_0`. -/
  oracleG0 : Seed → Seed × Div → BitVec m
  /-- Base `H_div` table for step 0. -/
  oracleH0 : Seed × Div → BitVec m
  /-- Agreement off `{p | p.1 = ms}`. -/
  agree0 : ∀ (ms : Seed) (p : Seed × Div), p.1 ≠ ms → oracleG0 ms p = oracleH0 p
  /-- Measurement projector for step 0. -/
  proj0 : QState ((Seed × Div) × BitVec m × Z₀) →ₗ[ℂ] QState ((Seed × Div) × BitVec m × Z₀)
  /-- `proj0` is an orthogonal projector. -/
  proj0_isProj : IsProj proj0
  /-- Real → Mid gap bounded by the `mat_seed_0` hidden-prefix difference. -/
  hStep0 :
    |probQromGuess - probMidGuess| ≤
      |((∑ ms : Seed, measProb proj0 (runQAlgBitVec alg0 (oracleG0 ms))) /
          (Fintype.card Seed : ℝ)) -
        measProb proj0 (runQAlgBitVec alg0 oracleH0)|
  /-- `qDiv`-query quantum algorithm for decoupling `mat_seed_1`. -/
  alg1 : QAlg (Seed × Div) (BitVec m) Z₁ qDiv
  /-- Real `H_div` family indexed by `mat_seed_1`. -/
  oracleG1 : Seed → Seed × Div → BitVec m
  /-- Base `H_div` table for step 1. -/
  oracleH1 : Seed × Div → BitVec m
  /-- Agreement off `{p | p.1 = ms}`. -/
  agree1 : ∀ (ms : Seed) (p : Seed × Div), p.1 ≠ ms → oracleG1 ms p = oracleH1 p
  /-- Measurement projector for step 1. -/
  proj1 : QState ((Seed × Div) × BitVec m × Z₁) →ₗ[ℂ] QState ((Seed × Div) × BitVec m × Z₁)
  /-- `proj1` is an orthogonal projector. -/
  proj1_isProj : IsProj proj1
  /-- Mid → decoupled `unlinkGuessGame` gap bounded by the `mat_seed_1` hidden-prefix difference. -/
  hStep1 :
    |probMidGuess - ((unlinkGuessGame cfg M mlwrAdv) true).toReal| ≤
      |((∑ ms : Seed, measProb proj1 (runQAlgBitVec alg1 (oracleG1 ms))) /
          (Fintype.card Seed : ℝ)) -
        measProb proj1 (runQAlgBitVec alg1 oracleH1)|

/-- **QROM Diversified Public-Key Unlinkability (`M` keys per secret key).** Bounds guessing
probability by `1 / 2 + 4 * qDiv / √|Seed|` plus two one-shot `(M + 1)`-block Decision-MLWR
advantages, conditional on `mat_seed_0, mat_seed_1` secrecy (Finding F-01). -/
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
  have h0 := U.hStep0.trans
    (quantum_hidden_prefix_bitVec_prob_le U.alg0 U.oracleG0 U.oracleH0 U.proj0_isProj U.agree0)
  have h1 := U.hStep1.trans
    (quantum_hidden_prefix_bitVec_prob_le U.alg1 U.oracleG1 U.oracleH1 U.proj1_isProj U.agree1)
  have hd0 := le_abs_self (U.probQromGuess - U.probMidGuess)
  have hd1 := le_abs_self (U.probMidGuess - ((unlinkGuessGame cfg M U.mlwrAdv) true).toReal)
  have hsum : 2 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) +
      2 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) =
      4 * (qDiv : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) := by ring
  linarith [unlinkGuessGame_toReal_le cfg M U.mlwrAdv]

end Xiphos.QROM
