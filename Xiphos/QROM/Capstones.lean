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
`(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`, and spread thresholds `γ = 256, 320, 360` bridged to
`Xiphos.Kopis.Spread`).

## What is here

* **Bridge equations**: `xiphos768_qrom_bridge_eq`, `xiphos1024_qrom_bridge_eq`,
  `kopis768_qrom_spread_bridge`, and `kopis1024_qrom_spread_bridge`.
* **Theorem 1 (U-12 zero-`s` leakage)**: `xiphos{768,1024}_qrom_u12_zero_s_leakage_capstone`.
* **Full single-adversary IND-CCA2 + U-12**: `xiphos{768,1024}_qrom_ind_cca2_u12_capstone`.
* **Diversified public-key unlinkability**: `xiphos{768,1024}_qrom_unlinkability_capstone`.
* **Headline comparison and finite-security evaluations**:
  `xiphos768_hhm22_escapes_hhk17_cliff_capstone` and `xiphos{768,1024}_qrom_finite_security`.

## Honesty ledger

`O2H`, `CompressedOracle`, `MLWR`, `Unlinkability`, `Kopis.Spread`, triangle chaining, and exact
arithmetic are proved directly in Lean. `QromClosureFoHybrid.{hExtStep,hFfpStep}` remain explicit
multi-query hybrid fields; `M-FFP-NG`, `ε_ik`, fixed-key `γ`-spreadness, Multi-Sample
Decision-MLWR (`768,000,000` / `1,024,000,000` scalar samples), `M`-key OW-CPA, AEAD integrity
and Q-IND-CPA, and `mat_seed` secrecy (Finding F-01) remain explicit residual terms.
-/

namespace Xiphos.QROM.Capstones

open Xiphos Xiphos.Capstones Xiphos.Kopis Xiphos.QROM Xiphos.Security Xiphos.Security.QROMBounds
open scoped ENNReal

/-! ## Bridge equations tying abstract parameters and `Kopis.Spread` to deployed literals -/

/-- Exact square root of the 256-bit oracle cardinality: `√(2 ^ 256 : ℝ) = 2 ^ 128`. -/
theorem sqrt_two_pow_256_eq : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Bridge equation for Xiphos-768 QROM literals (`M = 10 ^ 6`, 256-bit hashes, Kopis-768
ephemeral min-entropy `1436` bits, and uniform ciphertext floors `7680` / `8704` bits). -/
theorem xiphos768_qrom_bridge_eq :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      256 ^ xiphos768Params.skSize = 2 ^ 256 ∧
      Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ∧
      ((70 / 256 : ℚ) ^ 768 ≤ (1 / 2 : ℚ) ^ 1436) ∧
      IsGammaSpread
        (Xiphos.Oracle.uniform
          (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)) 7680 ∧
      IsGammaSpread (Xiphos.Oracle.uniform (PkeCiphertext xiphos768Params)) 8704 :=
  ⟨xiphos768_samples_eq, xiphos768_unlink_samples_eq, xiphos768_seed_card_eq,
    sqrt_two_pow_256_eq, kopis768_ephemeral_min_entropy_error_bound.1,
    kopis768_uniform_spread_error_bound.1, kopis768_uniform_spread_error_bound.2⟩

/-- Bridge equation for Xiphos-1024 QROM literals (`M = 10 ^ 6`, 256-bit hashes, Kopis-1024
ephemeral min-entropy `1718` bits, and uniform ciphertext floors `10240` / `11776` bits). -/
theorem xiphos1024_qrom_bridge_eq :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      256 ^ xiphos1024Params.skSize = 2 ^ 256 ∧
      Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ∧
      ((20 / 64 : ℚ) ^ 1024 ≤ (1 / 2 : ℚ) ^ 1718) ∧
      IsGammaSpread
        (Xiphos.Oracle.uniform
          (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)) 10240 ∧
      IsGammaSpread (Xiphos.Oracle.uniform (PkeCiphertext xiphos1024Params)) 11776 :=
  ⟨xiphos1024_samples_eq, xiphos1024_unlink_samples_eq, xiphos1024_seed_card_eq,
    sqrt_two_pow_256_eq, kopis1024_ephemeral_min_entropy_error_bound.1,
    kopis1024_uniform_spread_error_bound.1, kopis1024_uniform_spread_error_bound.2⟩

/-- Kopis-768 spread bridge for any target `γ ≤ 360`. -/
theorem kopis768_qrom_spread_bridge
    (vecB : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params) (γ : ℕ) (hγ : γ ≤ 360)
    (hmlwr : ∀ c : PkeCiphertext xiphos768Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) 1
        (kopisSpreadDistinguisher xiphos768Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist xiphos768Params (cbdSecretPMF xiphos768Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos768Params (cbdSecretPMF xiphos768Params) vecB m γ
    (by have : xiphos768Params.logP * xiphos768Params.n * xiphos768Params.ℓ = 7680 := rfl; omega)
    hmlwr

/-- Kopis-1024 spread bridge for any target `γ ≤ 360`. -/
theorem kopis1024_qrom_spread_bridge
    (vecB : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params) (γ : ℕ) (hγ : γ ≤ 360)
    (hmlwr : ∀ c : PkeCiphertext xiphos1024Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) 1
        (kopisSpreadDistinguisher xiphos1024Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m γ
    (by have : xiphos1024Params.logP * xiphos1024Params.n * xiphos1024Params.ℓ = 10240 := rfl; omega)
    hmlwr

/-! ## Parameterized 256-bit uniform-`qH` capstone helpers -/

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
  have hct : qromCollBound (qRO .H_ct) m ≤ qromCollBound qH 256 := by
    rw [hm]; exact qromCollBound_mono (hqRO .H_ct)
  have hpk : qromCollBound (qRO .H_pk) m ≤ qromCollBound qH 256 := by
    rw [hm]; exact qromCollBound_mono (hqRO .H_pk)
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
  have h01 : 2 * (G.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (G.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ) ≤
      4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
    calc _ ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
      _ = _ := by ring
  have hkdf_le : 2 * (G.qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
    gcongr
  have hfo := closureFoSimBound_256_le (qD := qD) (γ := γ) rfl hqRO
    (mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv)
    G.ε_ik G.aeadForge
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
  have hstat :
      2 * (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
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

/-! ## QROM Diversified Public-Key Unlinkability Capstones (`M = 10 ^ 6`) -/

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
      U.probQromGuess ≤
        (1 / 2 : ℝ) + 4 * (qDiv : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) U.mlwrAdv)).toReal +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) U.mlwrAdv)).toReal :=
  ⟨xiphos768_unlink_samples_eq, by
    have h := qrom_unlinkability_prob_le U
    rwa [hSeed, sqrt_two_pow_256_eq] at h⟩

include hSeed in
/-- **Xiphos-1024 QROM Diversified Public-Key Unlinkability Capstone (`M = 10 ^ 6`).** -/
theorem xiphos1024_qrom_unlinkability_capstone :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      U.probQromGuess ≤
        (1 / 2 : ℝ) + 4 * (qDiv : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) U.mlwrAdv)).toReal +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) U.mlwrAdv)).toReal :=
  ⟨xiphos1024_unlink_samples_eq, by
    have h := qrom_unlinkability_prob_le U
    rwa [hSeed, sqrt_two_pow_256_eq] at h⟩

end UnlinkCapstones

/-! ## Headline Comparative Theorem and Concrete QROM Finite-Security Evaluations -/

/-- Split `(2 ^ (2 * k))⁻¹ = (2 ^ k)⁻¹ * (2 ^ k)⁻¹` inside `gammaSpreadError` for fast numeric
verification without exponents above `256`. -/
private theorem gammaSpreadError_even_split (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) := by
  rw [gammaSpreadError_even, Nat.two_mul k, pow_add, mul_inv]

/-- Single parameterized checker for `qromStatOverhead qH qD (2 * k) ≤ (2 ^ b)⁻¹`. -/
private theorem qromStatOverhead_even_le (qH qD k b : ℕ)
    (h : 12 * (qH : ℝ) / (2 ^ 128 : ℝ) + 32 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) +
      2 * (24 * (qD : ℝ) * ((qH : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹)) ≤ (2 ^ b : ℝ)⁻¹) :
    qromStatOverhead qH qD (2 * k) ≤ (2 ^ b : ℝ)⁻¹ := by
  unfold qromStatOverhead; rwa [gammaSpreadError_even_split]

/-- **Headline Comparative Capstone: HHM22 + DFMS22 Escapes the Naive HHK17 QROM DFR Cliff for
Xiphos-768 at `(q_H = 2 ^ 64, q_D = 2 ^ 40)`.** Excludes residual computational/key-independent
terms (`M-FFP-NG`, `ε_ik`, MLWR, OW-CPA, AEAD) and assumes Kopis-768 `γ`-spreadness. -/
theorem xiphos768_hhm22_escapes_hhk17_cliff_capstone :
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) ∧
    (12 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 60 : ℝ)⁻¹) ∧
    (32 * ((2 ^ 64 : ℕ) : ℝ) ^ 3 / (2 ^ 256 : ℝ) = (2 ^ 59 : ℝ)⁻¹) ∧
    (gammaSpreadError (2 ^ 40) (2 ^ 64) 256 ≤ (2 ^ 18 : ℝ)⁻¹) ∧
    (gammaSpreadError (2 ^ 40) (2 ^ 64) 320 ≤ (2 ^ 50 : ℝ)⁻¹) ∧
    (gammaSpreadError (2 ^ 40) (2 ^ 64) 360 ≤ (2 ^ 70 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 320 ≤ (2 ^ 49 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 360 ≤ (2 ^ 58 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 < 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹) := by
  have hhhk := xiphos768_qrom_dfr_q64_error_bound.1
  have hg (k b : ℕ) (h : 24 * ((2 ^ 40 : ℕ) : ℝ) * (((2 ^ 64 : ℕ) : ℝ) + 2 * ((2 ^ 40 : ℕ) : ℝ)) *
      ((2 : ℝ) ^ k)⁻¹ + 4 * ((2 ^ 40 : ℕ) : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) ≤
      (2 ^ b : ℝ)⁻¹) : gammaSpreadError (2 ^ 40) (2 ^ 64) (2 * k) ≤ (2 ^ b : ℝ)⁻¹ := by
    rwa [gammaSpreadError_even_split]
  have hs256 : qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 17 : ℝ)⁻¹ :=
    qromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 128 17 (by push_cast; norm_num)
  refine ⟨hhhk, by push_cast; norm_num, by push_cast; norm_num,
    hg 128 18 (by push_cast; norm_num), hg 160 50 (by push_cast; norm_num),
    hg 180 70 (by push_cast; norm_num), hs256,
    qromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 160 49 (by push_cast; norm_num),
    qromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 180 58 (by push_cast; norm_num),
    by rw [hhhk]; exact lt_of_le_of_lt hs256 (by norm_num)⟩

/-- **Xiphos-768 QROM finite-security evaluations at `(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`.** -/
theorem xiphos768_qrom_finite_security :
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 320 ≤ (2 ^ 73 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 320 ≤ (2 ^ 49 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 78 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 62 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) :=
  ⟨qromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 128 41 (by push_cast; norm_num),
    qromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 160 73 (by push_cast; norm_num),
    xiphos768_hhm22_escapes_hhk17_cliff_capstone.2.2.2.2.2.2.1,
    xiphos768_hhm22_escapes_hhk17_cliff_capstone.2.2.2.2.2.2.2.1,
    by push_cast; norm_num, by push_cast; norm_num,
    xiphos768_qrom_dfr_q48_error_bound.1, xiphos768_qrom_dfr_q64_error_bound.1⟩

/-- **Xiphos-1024 QROM finite-security evaluations at `(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`.** -/
theorem xiphos1024_qrom_finite_security :
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 320 ≤ (2 ^ 73 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 320 ≤ (2 ^ 49 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 360 ≤ (2 ^ 58 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 78 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 62 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 66 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 34 : ℝ)⁻¹) :=
  ⟨xiphos768_qrom_finite_security.1, xiphos768_qrom_finite_security.2.1,
    xiphos768_qrom_finite_security.2.2.1, xiphos768_qrom_finite_security.2.2.2.1,
    xiphos768_hhm22_escapes_hhk17_cliff_capstone.2.2.2.2.2.2.2.2.1,
    xiphos768_qrom_finite_security.2.2.2.2.1, xiphos768_qrom_finite_security.2.2.2.2.2.1,
    xiphos1024_qrom_dfr_q48_error_bound.1, xiphos1024_qrom_dfr_q64_error_bound.1⟩

end Xiphos.QROM.Capstones
