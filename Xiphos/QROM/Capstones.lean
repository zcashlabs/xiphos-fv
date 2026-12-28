module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Capstones
public import Xiphos.Kopis.Spread
public import Xiphos.Params
public import Xiphos.QROM.XiphosQROM
public import Xiphos.Security.QROMBounds

@[expose] public section

/-!
# Concrete Deployed-Literal QROM Capstones for Xiphos-768 and Xiphos-1024

Specializes `Xiphos.QROM.XiphosQROM` to the deployed literal parameters of **Xiphos-768** and
**Xiphos-1024** (`M = 10 ^ 6`, 256-bit hashes/seeds with `√(2 ^ 256) = 2 ^ 128`, query profiles
`(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`, and spread thresholds `γ ∈ {224, 240, 256}` bridged to
`Xiphos.Kopis.Spread`).

* **Bridges**: `xiphos{768,1024}_qrom_bridge_eq`, `kopis{768,1024}_qrom_spread_bridge`.
* **No-go ceiling**: `gamma_le_m_of_nonempty`, `gamma_le_256_of_isGammaSpread` (`γ ≤ 256` is
  mandatory for any `256`-bit `H_FO` seed space; earlier `γ = 320, 360` entries were replaced).
* **Capstones**: `xiphos{768,1024}_qrom_{u12_zero_s_leakage,ind_cca2_u12,unlinkability}_capstone`,
  `xiphos768_hhm22_escapes_hhk17_cliff_capstone`, `xiphos{768,1024}_qrom_finite_security`.

`O2H`, `CompressedOracle`, `MLWR`, `Unlinkability`, `Kopis.Spread`, triangle chaining, and exact
arithmetic are proved directly; `QromClosureFoHybrid.{hExtStep,hFfpStep}`, `M-FFP-NG`, `ε_ik`,
fixed-key `γ`-spreadness, multi-sample MLWR, `M`-key OW-CPA, AEAD integrity/Q-IND-CPA, and
`mat_seed` secrecy remain explicit residual terms.
-/

namespace Xiphos.QROM.Capstones

open Xiphos Xiphos.Capstones Xiphos.Kopis Xiphos.QROM Xiphos.Security Xiphos.Security.QROMBounds
open scoped ENNReal

/-! ## Bridge equations and `γ ≤ 256` ceiling -/

/-- Exact square root of the 256-bit oracle cardinality: `√(2 ^ 256 : ℝ) = 2 ^ 128`. -/
theorem sqrt_two_pow_256_eq : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Bridge equation for Xiphos-768 QROM literals (`M = 10 ^ 6`, 256-bit hashes, Kopis-768 floors). -/
theorem xiphos768_qrom_bridge_eq :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      256 ^ xiphos768Params.skSize = 2 ^ 256 ∧
      Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ∧
      ((70 / 256 : ℚ) ^ 768 ≤ (1 / 2 : ℚ) ^ 1436) ∧
      IsGammaSpread (Xiphos.Oracle.uniform
        (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)) 7680 ∧
      IsGammaSpread (Xiphos.Oracle.uniform (PkeCiphertext xiphos768Params)) 8704 :=
  ⟨xiphos768_samples_eq, xiphos768_unlink_samples_eq, xiphos768_seed_card_eq, sqrt_two_pow_256_eq,
    kopis768_ephemeral_min_entropy_error_bound.1,
    kopis768_uniform_spread_error_bound.1, kopis768_uniform_spread_error_bound.2⟩

/-- Bridge equation for Xiphos-1024 QROM literals (`M = 10 ^ 6`, 256-bit hashes, Kopis-1024 floors). -/
theorem xiphos1024_qrom_bridge_eq :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      256 ^ xiphos1024Params.skSize = 2 ^ 256 ∧
      Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ∧
      ((20 / 64 : ℚ) ^ 1024 ≤ (1 / 2 : ℚ) ^ 1718) ∧
      IsGammaSpread (Xiphos.Oracle.uniform
        (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)) 10240 ∧
      IsGammaSpread (Xiphos.Oracle.uniform (PkeCiphertext xiphos1024Params)) 11776 :=
  ⟨xiphos1024_samples_eq, xiphos1024_unlink_samples_eq, xiphos1024_seed_card_eq,
    sqrt_two_pow_256_eq, kopis1024_ephemeral_min_entropy_error_bound.1,
    kopis1024_uniform_spread_error_bound.1, kopis1024_uniform_spread_error_bound.2⟩

/-- No-go ceiling: a nonempty bad fiber (`Γ ≥ 1`) over an `m`-bit output with `Γ / 2^m ≤ 2^(-γ)`
forces `γ ≤ m`. -/
theorem gamma_le_m_of_nonempty {Γ m γ : ℕ} (hΓ : 1 ≤ Γ)
    (hbound : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹) : γ ≤ m := by
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hγ_pos : (0 : ℝ) < (2 : ℝ) ^ γ := by positivity
  have h1 : (2 : ℝ) ^ γ ≤ (Γ : ℝ) * (2 : ℝ) ^ γ := by
    nlinarith [show (1 : ℝ) ≤ (Γ : ℝ) by exact_mod_cast hΓ]
  have h2 : (Γ : ℝ) * (2 : ℝ) ^ γ ≤ (2 : ℝ) ^ m := by
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm_pos).mp hbound) hγ_pos.le
    calc (Γ : ℝ) * (2 : ℝ) ^ γ
        ≤ (2 : ℝ) ^ m * (((2 : ℝ) ^ γ)⁻¹ * (2 : ℝ) ^ γ) := by linarith
      _ = (2 : ℝ) ^ m := by rw [inv_mul_cancel₀ hγ_pos.ne', mul_one]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by exact_mod_cast h1.trans h2)

/-- No-go ceiling: any `γ`-spread distribution over at most `2 ^ 256` elements satisfies `γ ≤ 256`. -/
theorem gamma_le_256_of_isGammaSpread {α : Type*} [Fintype α] (μ : PMF α) (γ : ℕ)
    (hcard : Fintype.card α ≤ 2 ^ 256) (h : IsGammaSpread μ γ) : γ ≤ 256 := by
  have hsum : (1 : ℝ≥0∞) ≤ (Fintype.card α : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
    calc (1 : ℝ≥0∞) = ∑ a : α, μ a := by simpa [tsum_fintype] using μ.tsum_coe.symm
      _ ≤ ∑ _a : α, ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun a _ => h a
      _ = _ := by simp
  have h2γ_le : ((2 ^ γ : ℕ) : ℝ≥0∞) ≤ (Fintype.card α : ℝ≥0∞) := by
    have hne0 : ((2 ^ γ : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos γ).ne'
    have hmul : (1 : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞) ≤
        (Fintype.card α : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ γ : ℕ) : ℝ≥0∞) := by gcongr
    rwa [one_mul, mul_assoc, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), mul_one] at hmul
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    ((Nat.cast_le (α := ℝ≥0∞).mp h2γ_le).trans hcard)

/-- Kopis-768 spread bridge for any QROM target `γ ≤ 256`. -/
theorem kopis768_qrom_spread_bridge
    (vecB : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params) (γ : ℕ) (hγ : γ ≤ 256)
    (hmlwr : ∀ c : PkeCiphertext xiphos768Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) 1
        (kopisSpreadDistinguisher xiphos768Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist xiphos768Params (cbdSecretPMF xiphos768Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos768Params (cbdSecretPMF xiphos768Params) vecB m γ
    (by have : xiphos768Params.logP * xiphos768Params.n * xiphos768Params.ℓ = 7680 := rfl; omega)
    hmlwr

/-- Kopis-1024 spread bridge for any QROM target `γ ≤ 256`. -/
theorem kopis1024_qrom_spread_bridge
    (vecB : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params) (γ : ℕ) (hγ : γ ≤ 256)
    (hmlwr : ∀ c : PkeCiphertext xiphos1024Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) 1
        (kopisSpreadDistinguisher xiphos1024Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m γ
    (by have : xiphos1024Params.logP * xiphos1024Params.n * xiphos1024Params.ℓ = 10240 := rfl; omega)
    hmlwr

/-! ## Parameterized 256-bit uniform-`qH` capstones -/

/-- Total two-bit statistical QROM overhead at 256-bit oracle widths. -/
noncomputable def qromStatOverhead (qH qD γ : ℕ) : ℝ :=
  12 * (qH : ℝ) / (2 ^ 128 : ℝ) +
    32 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) +
    2 * gammaSpreadError qD qH γ

section ParamCapstones

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {qD qOw qH γ : ℕ} {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
  [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
  [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
  (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
    (10 ^ 6) 256 qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)

/-- Parametric 256-bit upper bound on `closureFoSimBound` under `∀ i, qRO i ≤ qH`. -/
theorem closureFoSimBound_256_le {m : ℕ} (hm : m = 256)
    {qRO : XiphosOracleId → ℕ} (hqRO : ∀ i, qRO i ≤ qH) (adv ε_ik aeadForge : ℝ) :
    closureFoSimBound qD (qRO .H_FO) (qRO .H_ct) (qRO .H_pk) m γ adv ε_ik aeadForge ≤
      2 * ((qD : ℝ) + 1) * adv + ε_ik + gammaSpreadError qD qH γ +
        2 * qromCollBound qH 256 + aeadForge := by
  unfold closureFoSimBound
  have hfo := gammaSpreadError_mono_queries (qD₁ := qD) (qD₂ := qD) (γ := γ) le_rfl (hqRO .H_FO)
  have hct : qromCollBound (qRO .H_ct) m ≤ qromCollBound qH 256 := hm ▸ qromCollBound_mono (hqRO .H_ct)
  have hpk : qromCollBound (qRO .H_pk) m ≤ qromCollBound qH 256 := hm ▸ qromCollBound_mono (hqRO .H_pk)
  linarith

/-- Parametric 256-bit upper bound on `G.perBitHopBound b` under `∀ i, G.qRO i ≤ qH`. -/
theorem perBitHopBound_256_le
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, G.qRO i ≤ qH) (b : Bool) :
    G.perBitHopBound b ≤
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) +
      (2 * ((qD : ℝ) + 1) *
          mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv +
        G.ε_ik + G.aeadForge) +
      2 * Real.sqrt ((qOw : ℝ) * (G.hop23 b).owCpaFindProb) +
      ((mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 b).keysDist).toReal +
        (mlwrAdvantage G.encCfg 1 (G.hop34 b).ctDist).toReal) := by
  unfold QromIndCcaU12Game.perBitHopBound
  rw [hSeed, hSS, sqrt_two_pow_256_eq]
  have hdiv : (G.qRO .H_div : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_div)
  have hfb : (G.qRO .H_fb : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_fb)
  have hkdf : (G.qRO .H_KDF : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_KDF)
  have hfo := closureFoSimBound_256_le (qD := qD) (γ := γ) rfl hqRO
    (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
    G.ε_ik G.aeadForge
  have h01 : 2 * (G.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (G.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ) ≤
      4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
    calc _ ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
      _ = _ := by ring
  have hkdf_le : 2 * (G.qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
  linarith

private theorem qrom_u12_zero_s_leakage_256_le (hqRO : ∀ i, G.qRO i ≤ qH) (b : Bool) :
    |G.probGame1 b - G.probGame2 b| ≤
      2 * ((qD : ℝ) + 1) *
          mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv +
        G.ε_ik + gammaSpreadError qD qH γ + 16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) + G.aeadForge := by
  have h := (qrom_u12_zero_s_leakage_prob_le G b).trans
    (closureFoSimBound_256_le rfl hqRO _ G.ε_ik G.aeadForge)
  have h16 : 2 * qromCollBound qH 256 = 16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) := by
    unfold qromCollBound; ring
  linarith

private theorem qrom_ind_cca2_u12_256_le
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, G.qRO i ≤ qH) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    |G.probGame0 false - G.probGame0 true| ≤
      qromStatOverhead qH qD γ +
      2 * ((qD : ℝ) + 1) *
        (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 false).ffpAdv +
         mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 true).ffpAdv) +
      2 * G.ε_ik + 2 * G.aeadForge +
      (2 * Real.sqrt ((qOw : ℝ) * (G.hop23 false).owCpaFindProb) +
       2 * Real.sqrt ((qOw : ℝ) * (G.hop23 true).owCpaFindProb)) +
      ((mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
       (mlwrAdvantage G.encCfg 1 (G.hop34 false).ctDist).toReal +
       (mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
       (mlwrAdvantage G.encCfg 1 (G.hop34 true).ctDist).toReal) +
      (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hstat : 2 * (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
      2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) = qromStatOverhead qH qD γ := by
    unfold qromStatOverhead qromCollBound; ring
  linarith [qrom_ind_cca2_u12_prob_le G, perBitHopBound_256_le G hSeed hSS hqRO false,
    perBitHopBound_256_le G hSeed hSS hqRO true]

/-- **Xiphos-768 QROM Berik U-12 Zero-`s` Leakage capstone (`M = 10 ^ 6`, 256-bit oracles).** -/
theorem xiphos768_qrom_u12_zero_s_leakage_capstone (hqRO : ∀ i, G.qRO i ≤ qH) (b : Bool) :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |G.probGame1 b - G.probGame2 b| ≤
        2 * ((qD : ℝ) + 1) *
            mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv +
          G.ε_ik + gammaSpreadError qD qH γ + 16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) + G.aeadForge :=
  ⟨xiphos768_samples_eq, qrom_u12_zero_s_leakage_256_le G hqRO b⟩

/-- **Xiphos-1024 QROM Berik U-12 Zero-`s` Leakage capstone (`M = 10 ^ 6`, 256-bit oracles).** -/
theorem xiphos1024_qrom_u12_zero_s_leakage_capstone (hqRO : ∀ i, G.qRO i ≤ qH) (b : Bool) :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |G.probGame1 b - G.probGame2 b| ≤
        2 * ((qD : ℝ) + 1) *
            mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv +
          G.ε_ik + gammaSpreadError qD qH γ + 16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) + G.aeadForge :=
  ⟨xiphos1024_samples_eq, qrom_u12_zero_s_leakage_256_le G hqRO b⟩

/-- **Xiphos-768 Full QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`, 256-bit oracles).** -/
theorem xiphos768_qrom_ind_cca2_u12_capstone
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, G.qRO i ≤ qH) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |G.probGame0 false - G.probGame0 true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 false).ffpAdv +
           mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 true).ffpAdv) +
        2 * G.ε_ik + 2 * G.aeadForge +
        (2 * Real.sqrt ((qOw : ℝ) * (G.hop23 false).owCpaFindProb) +
         2 * Real.sqrt ((qOw : ℝ) * (G.hop23 true).owCpaFindProb)) +
        ((mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
         (mlwrAdvantage G.encCfg 1 (G.hop34 false).ctDist).toReal +
         (mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
         (mlwrAdvantage G.encCfg 1 (G.hop34 true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal :=
  ⟨xiphos768_samples_eq, qrom_ind_cca2_u12_256_le G hSeed hSS hqRO⟩

/-- **Xiphos-1024 Full QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`, 256-bit oracles).** -/
theorem xiphos1024_qrom_ind_cca2_u12_capstone
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, G.qRO i ≤ qH) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |G.probGame0 false - G.probGame0 true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 false).ffpAdv +
           mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 true).ffpAdv) +
        2 * G.ε_ik + 2 * G.aeadForge +
        (2 * Real.sqrt ((qOw : ℝ) * (G.hop23 false).owCpaFindProb) +
         2 * Real.sqrt ((qOw : ℝ) * (G.hop23 true).owCpaFindProb)) +
        ((mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
         (mlwrAdvantage G.encCfg 1 (G.hop34 false).ctDist).toReal +
         (mlwrAdvantage G.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
         (mlwrAdvantage G.encCfg 1 (G.hop34 true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal :=
  ⟨xiphos1024_samples_eq, qrom_ind_cca2_u12_256_le G hSeed hSS hqRO⟩

end ParamCapstones

/-! ## QROM diversified public-key unlinkability capstones (`M = 10 ^ 6`) -/

section UnlinkCapstones

variable {Seed Div Secret Matrix Sample : Type*}
  [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Div]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  {cfg : MLWRConfig Secret Matrix Sample} {qDiv : ℕ} {Z₀ Z₁ : Type*}
  [Fintype Z₀] [Fintype Z₁]
  (U : QromUnlinkabilityGame Seed Div Secret Matrix Sample cfg (10 ^ 6) 256 qDiv Z₀ Z₁)
  (hSeed : Fintype.card Seed = 2 ^ 256)

include hSeed in
/-- **Xiphos-768 QROM Diversified Public-Key Unlinkability Capstone (`M = 10 ^ 6`).** -/
theorem xiphos768_qrom_unlinkability_capstone :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      U.probQromGuess ≤ (1 / 2 : ℝ) + 4 * (qDiv : ℝ) / (2 ^ 128 : ℝ) +
        (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) U.mlwrAdv)).toReal +
        (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) U.mlwrAdv)).toReal :=
  ⟨xiphos768_unlink_samples_eq, by
    have h := qrom_unlinkability_prob_le U; rwa [hSeed, sqrt_two_pow_256_eq] at h⟩

include hSeed in
/-- **Xiphos-1024 QROM Diversified Public-Key Unlinkability Capstone (`M = 10 ^ 6`).** -/
theorem xiphos1024_qrom_unlinkability_capstone :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      U.probQromGuess ≤ (1 / 2 : ℝ) + 4 * (qDiv : ℝ) / (2 ^ 128 : ℝ) +
        (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) U.mlwrAdv)).toReal +
        (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) U.mlwrAdv)).toReal :=
  ⟨xiphos1024_unlink_samples_eq, by
    have h := qrom_unlinkability_prob_le U; rwa [hSeed, sqrt_two_pow_256_eq] at h⟩

end UnlinkCapstones

/-! ## Headline comparison and finite-security evaluations -/

/-- Split `(2 ^ (2 * k))⁻¹ = (2 ^ k)⁻¹ * (2 ^ k)⁻¹` inside `gammaSpreadError` for numeric checks. -/
private theorem gammaSpreadError_even_split (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) := by
  rw [gammaSpreadError_even, Nat.two_mul k, pow_add, mul_inv]

/-- Checker for `qromStatOverhead qH qD (2 * k) ≤ (2 ^ b)⁻¹`. -/
private theorem qromStatOverhead_even_le (qH qD k b : ℕ)
    (h : 12 * (qH : ℝ) / (2 ^ 128 : ℝ) + 32 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) +
      2 * (24 * (qD : ℝ) * ((qH : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹)) ≤ (2 ^ b : ℝ)⁻¹) :
    qromStatOverhead qH qD (2 * k) ≤ (2 ^ b : ℝ)⁻¹ := by
  unfold qromStatOverhead; rwa [gammaSpreadError_even_split]

/-- **Headline Comparative Capstone: HHM22 + DFMS22 escapes the naive HHK17 QROM DFR cliff for
Xiphos-768 at `(q_H = 2 ^ 64, q_D = 2 ^ 40)`** using only valid `γ ∈ {224, 240, 256}`. Excludes
residual computational/key-independent terms and assumes Kopis-768 `γ`-spreadness. -/
theorem xiphos768_hhm22_escapes_hhk17_cliff_capstone :
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) ∧
    (12 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 60 : ℝ)⁻¹) ∧
    (32 * ((2 ^ 64 : ℕ) : ℝ) ^ 3 / (2 ^ 256 : ℝ) = (2 ^ 59 : ℝ)⁻¹) ∧
    (gammaSpreadError (2 ^ 40) (2 ^ 64) 224 ≤ (2 ^ 3 : ℝ)⁻¹) ∧
    (gammaSpreadError (2 ^ 40) (2 ^ 64) 240 ≤ (2 ^ 11 : ℝ)⁻¹) ∧
    (gammaSpreadError (2 ^ 40) (2 ^ 64) 256 ≤ (2 ^ 19 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 224 ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 240 ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 18 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 240 < 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 < 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹) := by
  have hhhk := xiphos768_qrom_dfr_q64_error_bound.1
  have hg (k b : ℕ) (h : 24 * ((2 ^ 40 : ℕ) : ℝ) * (((2 ^ 64 : ℕ) : ℝ) + 2 * ((2 ^ 40 : ℕ) : ℝ)) *
      ((2 : ℝ) ^ k)⁻¹ + 4 * ((2 ^ 40 : ℕ) : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) ≤
      (2 ^ b : ℝ)⁻¹) : gammaSpreadError (2 ^ 40) (2 ^ 64) (2 * k) ≤ (2 ^ b : ℝ)⁻¹ := by
    rwa [gammaSpreadError_even_split]
  have hs240 := qromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 120 10 (by push_cast; norm_num)
  have hs256 := qromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 128 18 (by push_cast; norm_num)
  exact ⟨hhhk, by push_cast; norm_num, by push_cast; norm_num,
    hg 112 3 (by push_cast; norm_num), hg 120 11 (by push_cast; norm_num),
    hg 128 19 (by push_cast; norm_num),
    qromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 112 2 (by push_cast; norm_num), hs240, hs256,
    by rw [hhhk]; exact hs240.trans_lt (by norm_num),
    by rw [hhhk]; exact hs256.trans_lt (by norm_num)⟩

/-- Shared first 8 conjuncts of `xiphos{768,1024}_qrom_finite_security`. -/
private theorem qrom_finite_security_common :
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 224 ≤ (2 ^ 26 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 240 ≤ (2 ^ 34 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 42 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 224 ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 240 ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 18 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 78 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 62 : ℝ)⁻¹) := by
  have hc := xiphos768_hhm22_escapes_hhk17_cliff_capstone
  exact ⟨qromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 112 26 (by push_cast; norm_num),
    qromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 120 34 (by push_cast; norm_num),
    qromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 128 42 (by push_cast; norm_num),
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
    by push_cast; norm_num, by push_cast; norm_num⟩

/-- **Xiphos-768 QROM finite-security evaluations at `(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`.** -/
theorem xiphos768_qrom_finite_security :
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 224 ≤ (2 ^ 26 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 240 ≤ (2 ^ 34 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 42 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 224 ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 240 ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 18 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 78 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 62 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := qrom_finite_security_common
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    xiphos768_qrom_dfr_q48_error_bound.1, xiphos768_qrom_dfr_q64_error_bound.1⟩

/-- **Xiphos-1024 QROM finite-security evaluations at `(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`.** -/
theorem xiphos1024_qrom_finite_security :
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 224 ≤ (2 ^ 26 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 240 ≤ (2 ^ 34 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 42 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 224 ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 240 ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 18 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 78 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 62 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 66 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 34 : ℝ)⁻¹) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := qrom_finite_security_common
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    xiphos1024_qrom_dfr_q48_error_bound.1, xiphos1024_qrom_dfr_q64_error_bound.1⟩

end Xiphos.QROM.Capstones
