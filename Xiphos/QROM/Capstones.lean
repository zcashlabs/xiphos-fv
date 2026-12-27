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

This module specializes the full QROM IND-CCA2 + Berik U-12 and Diversified Public-Key
Unlinkability theorems (`Xiphos.QROM.XiphosQROM`) to the deployed literal parameters of
**Xiphos-768** and **Xiphos-1024** (`M = 10 ^ 6` diversified public keys per secret key,
256-bit hashes/seeds `2 ^ 256` with `√(2 ^ 256) = 2 ^ 128`, deployed query profiles
`(q_H = 2 ^ 48, q_D = 2 ^ 32)` and `(q_H = 2 ^ 64, q_D = 2 ^ 40)`, and ciphertext spread
parameters `γ = 256, 320, 360` bridged to `Xiphos.Kopis.Spread`).

## What is here

* **Deployed-literal bridge equations**: `xiphos768_qrom_bridge_eq`, `xiphos1024_qrom_bridge_eq`,
  `kopis768_qrom_spread_bridge`, and `kopis1024_qrom_spread_bridge` tie `XiphosParams`,
  `mlwrScalarSamples`, 256-bit oracle spaces, Kopis ephemeral min-entropy (`1436` / `1718` bits),
  and Kopis uniform ciphertext floors (`7680` / `10240` bits) to the literal numbers in the
  capstones below.
* **QROM Theorem 1 capstones**: `xiphos768_qrom_u12_zero_s_leakage_capstone` and
  `xiphos1024_qrom_u12_zero_s_leakage_capstone`.
* **Full single-adversary QROM IND-CCA2 + U-12 capstones**:
  `xiphos768_qrom_ind_cca2_u12_capstone` and `xiphos1024_qrom_ind_cca2_u12_capstone`.
* **QROM Diversified Public-Key Unlinkability capstones**:
  `xiphos768_qrom_unlinkability_capstone` and `xiphos1024_qrom_unlinkability_capstone`.
* **Headline comparative theorem and finite-security evaluations**:
  `xiphos768_hhm22_escapes_hhk17_cliff_capstone`, `xiphos768_qrom_finite_security`, and
  `xiphos1024_qrom_finite_security`, proving by exact rational/real arithmetic how HHM22 + DFMS22
  non-generic QROM avoids the naive HHK17/BHHHP19 `2 ^ (-5)` DFR cliff for Xiphos-768 at
  `q_H = 2 ^ 64`, while quantifying the exact `γ`-spread thresholds (`γ = 256, 320, 360`).

## Proven vs. residual assumptions (`fv-preflight` honesty ledger)

* **Proved directly in the finite-dimensional Hilbert-space QROM kernel (`Xiphos.QROM.*`):**
  Unitary superposition XOR oracles (`Oracle`), standard & semi-classical O2H (AHU19 Theorem 3)
  and hidden-prefix / hidden-fiber search bounds (`O2H`), Walsh–Hadamard unitarity
  (`WalshHadamard`), Zhandry compressed-oracle purification equivalence, database-size invariant,
  `8 * q ^ 3 / 2 ^ m` collision bounds (`H_ct`, `H_pk`), and single-step DFMS22 extraction
  disturbance (`CompressedOracle`, `qrom_fo_extract_disturbance_error_bound`), deterministic
  Closure-FO + omitted-`pkh_d` binding (`closureFoSimReduction`,
  `closure_fo_hss_omits_pkh_binding`), one-shot tight `M`-block MLWR key replacement (`MLWR`),
  ideal unlinkability independence (`Unlinkability`), Kopis `CBD_μ` min-entropy and LWR-to-spread
  reduction (`Kopis.Spread`), single-adversary end-to-end triangle chaining (`XiphosQROM`), and
  exact arithmetic comparisons (`Capstones`).
* **Explicit interactive-to-single-oracle and multi-query hybrid fields:** `QromGame01Data`,
  `QromGame23Data`, `QromGame34Data`, `hGame4Aead`, `QromUnlinkabilityGame`, and
  `QromClosureFoHybrid.hCollStep` genuinely discharge their RHS bounds from the compiled Lean
  `O2H` / `CompressedOracle` / `MLWR` / `Unlinkability` / `AEAD` theorems modulo their explicit
  interactive-to-single-oracle projection inequalities. `QromClosureFoHybrid.hExtStep`
  (multi-query `q_D`-query DFMS22/HHM22 `ε_ik + ε_γ + aeadForge`) and
  `QromClosureFoHybrid.hFfpStep` (multi-query HHM22 `2 * (q_D + 1) * Adv^{M-FFP-NG}`) are stated
  as explicit hybrid-step fields rather than derived from an interactive multi-oracle quantum
  state machine in Lean.
* **Residual computational / statistical assumptions (explicit terms, not proved):**
  Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`), key-independent failure error
  `ε_{δ_ik}`, fixed-key Kopis ciphertext `γ`-spreadness (bridged to 1-block MLWR on random
  matrices in `Kopis.Spread`), Multi-Sample Decision-MLWR at `768,000,000` / `1,024,000,000`
  scalar samples (`M = 10 ^ 6`) and `1` block, semi-classical `M`-key OW-CPA (`owCpaFindProb`),
  AEAD integrity (`aeadForge`) and Q-IND-CPA (`aeadIndCpaAdvantage`), and `mat_seed` secrecy
  (Finding F-01).
-/

namespace Xiphos.QROM.Capstones

open Xiphos
open Xiphos.Capstones
open Xiphos.Kopis
open Xiphos.QROM
open Xiphos.Security
open Xiphos.Security.QROMBounds
open scoped ENNReal

/-! ## Bridge equations tying abstract parameters and `Kopis.Spread` to deployed literals -/

/-- Exact square root of the 256-bit oracle cardinality: `√(2 ^ 256 : ℝ) = 2 ^ 128`. -/
theorem sqrt_two_pow_256_eq : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
  have hsq : ((2 ^ 128 : ℝ)) ^ 2 = ((2 ^ 256 : ℕ) : ℝ) := by norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Bridge equation for Xiphos-768 QROM parameters: ties `xiphos768Params` to `M = 10 ^ 6` MLWR
sample counts (`768,000,000` and `768,000,768`), 256-bit oracle cardinalities (`2 ^ 256` and
`√(2 ^ 256) = 2 ^ 128`), Kopis-768 ephemeral secret min-entropy (`> 1436` bits), and the uniform
Kopis-768 ciphertext collision floor (`7680` bits on `b'`, `8704` bits on full `ct`). -/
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

/-- Bridge equation for Xiphos-1024 QROM parameters: ties `xiphos1024Params` to `M = 10 ^ 6` MLWR
sample counts (`1,024,000,000` and `1,024,001,024`), 256-bit oracle cardinalities (`2 ^ 256` and
`√(2 ^ 256) = 2 ^ 128`), Kopis-1024 ephemeral secret min-entropy (`> 1718` bits), and the uniform
Kopis-1024 ciphertext collision floor (`10240` bits on `b'`, `11776` bits on full `ct`). -/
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

/-- Kopis-768 spread bridge (`Xiphos.Kopis.Spread`): for any target spread `γ ≤ 360` (covering
`γ = 256, 320, 360`), `γ + 1 ≤ 7680`, so a `1`-block MLWR bound of `2 ^ (-(γ + 1))` yields
`IsGammaSpread` for random-matrix Kopis-768 encryption. -/
theorem kopis768_qrom_spread_bridge
    (vecB : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params) (γ : ℕ) (hγ : γ ≤ 360)
    (hmlwr : ∀ c : PkeCiphertext xiphos768Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) 1
        (kopisSpreadDistinguisher xiphos768Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist xiphos768Params (cbdSecretPMF xiphos768Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos768Params (cbdSecretPMF xiphos768Params) vecB m γ
    (by
      have hexp : xiphos768Params.logP * xiphos768Params.n * xiphos768Params.ℓ = 7680 := rfl
      omega)
    hmlwr

/-- Kopis-1024 spread bridge (`Xiphos.Kopis.Spread`): for any target spread `γ ≤ 360` (covering
`γ = 256, 320, 360`), `γ + 1 ≤ 10240`, so a `1`-block MLWR bound of `2 ^ (-(γ + 1))` yields
`IsGammaSpread` for random-matrix Kopis-1024 encryption. -/
theorem kopis1024_qrom_spread_bridge
    (vecB : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params) (γ : ℕ) (hγ : γ ≤ 360)
    (hmlwr : ∀ c : PkeCiphertext xiphos1024Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) 1
        (kopisSpreadDistinguisher xiphos1024Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m γ
    (by
      have hexp : xiphos1024Params.logP * xiphos1024Params.n * xiphos1024Params.ℓ = 10240 := rfl
      omega)
    hmlwr

/-! ## Helper monotonicity lemma for uniform per-oracle query cap `qH` -/

/-- Monotonicity helper bounding `G.perBitHopBound b` under 256-bit oracle ranges (`2 ^ 256`,
`√(2 ^ 256) = 2 ^ 128`) and uniform per-oracle query cap `∀ i, G.qRO i ≤ qH`. -/
private theorem perBitHopBound_256_le {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M qD qOw qH γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      M 256 qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)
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
      ((mlwrAdvantage G.keyCfg M (G.hop34 b).keysDist).toReal +
        (mlwrAdvantage G.encCfg 1 (G.hop34 b).ctDist).toReal) := by
  unfold QromIndCcaU12Game.perBitHopBound closureFoSimBound
  rw [hSeed, hSS, sqrt_two_pow_256_eq]
  have hdiv : (G.qRO .H_div : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr (hqRO .H_div)
  have hfb : (G.qRO .H_fb : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr (hqRO .H_fb)
  have hkdf : (G.qRO .H_KDF : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr (hqRO .H_KDF)
  have hfo : gammaSpreadError qD (G.qRO .H_FO) γ ≤ gammaSpreadError qD qH γ :=
    gammaSpreadError_mono_queries le_rfl (hqRO .H_FO)
  have hct : qromCollBound (G.qRO .H_ct) 256 ≤ qromCollBound qH 256 :=
    qromCollBound_mono (hqRO .H_ct)
  have hpk : qromCollBound (G.qRO .H_pk) 256 ≤ qromCollBound qH 256 :=
    qromCollBound_mono (hqRO .H_pk)
  have hpos : (0 : ℝ) < (2 ^ 128 : ℝ) := by positivity
  have h01 :
      2 * (G.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (G.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ) ≤
        4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
    calc
      2 * (G.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (G.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ)
          ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
      _ = 4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by ring
  have hkdf_le :
      2 * (G.qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
  linarith

/-! ## QROM Theorem 1 Capstones: Berik U-12 Zero-`s` Leakage (`M = 10 ^ 6`) -/

/-- **Xiphos-768 QROM Berik U-12 Zero-`s` Leakage capstone (`M = 10 ^ 6`, 256-bit oracles).**
Even against a QROM superposition adversary holding classical `ivk_c` and all `10 ^ 6` diversified
public keys, every 3-outcome `O_Dec^{U12}` response (`botStage1 | botStage2 | note`) is simulated
with **zero access to `s`**, with distinguishing gap at most:
`2 * (qD + 1) * Adv^{M-FFP-NG} + ε_{δ_ik} + ε_γ(qD, qH, γ) + 16 * qH ^ 3 / 2 ^ 256 + aeadForge`.

Residual assumptions: `M-FFP-NG`, key-independent `ε_{δ_ik}`, ciphertext `γ`-spreadness
(bridged to Kopis-768's `7680`-bit uniform floor via `kopis768_qrom_spread_bridge`), AEAD
integrity `aeadForge`, and the hybrid-lift hypotheses of `QromIndCcaU12Game`. -/
theorem xiphos768_qrom_u12_zero_s_leakage_capstone {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {qD qOw qH γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      (10 ^ 6) 256 qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)
    (hqRO : ∀ i, G.qRO i ≤ qH) (b : Bool) :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |G.probGame1 b - G.probGame2 b| ≤
        2 * ((qD : ℝ) + 1) *
            mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv +
          G.ε_ik + gammaSpreadError qD qH γ +
          16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) + G.aeadForge := by
  refine ⟨xiphos768_samples_eq, ?_⟩
  have h := qrom_u12_zero_s_leakage_prob_le G b
  unfold closureFoSimBound at h
  have hfo : gammaSpreadError qD (G.qRO .H_FO) γ ≤ gammaSpreadError qD qH γ :=
    gammaSpreadError_mono_queries le_rfl (hqRO .H_FO)
  have hct : qromCollBound (G.qRO .H_ct) 256 ≤ qromCollBound qH 256 :=
    qromCollBound_mono (hqRO .H_ct)
  have hpk : qromCollBound (G.qRO .H_pk) 256 ≤ qromCollBound qH 256 :=
    qromCollBound_mono (hqRO .H_pk)
  have h16 : qromCollBound qH 256 + qromCollBound qH 256 = 16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) := by
    unfold qromCollBound
    ring
  linarith

/-- **Xiphos-1024 QROM Berik U-12 Zero-`s` Leakage capstone (`M = 10 ^ 6`, 256-bit oracles).**
Specializes `qrom_u12_zero_s_leakage_prob_le` to Xiphos-1024 (`1,024,000,000` scalar MLWR
samples); same residual assumptions and scope as `xiphos768_qrom_u12_zero_s_leakage_capstone`. -/
theorem xiphos1024_qrom_u12_zero_s_leakage_capstone {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {qD qOw qH γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      (10 ^ 6) 256 qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)
    (hqRO : ∀ i, G.qRO i ≤ qH) (b : Bool) :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |G.probGame1 b - G.probGame2 b| ≤
        2 * ((qD : ℝ) + 1) *
            mFfpNgAdvantage G.alg G.toFoRand G.secretVec G.pubKeys G.pubPkh G.ivkC (G.hop12 b).ffpAdv +
          G.ε_ik + gammaSpreadError qD qH γ +
          16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) + G.aeadForge := by
  refine ⟨xiphos1024_samples_eq, ?_⟩
  have h := qrom_u12_zero_s_leakage_prob_le G b
  unfold closureFoSimBound at h
  have hfo : gammaSpreadError qD (G.qRO .H_FO) γ ≤ gammaSpreadError qD qH γ :=
    gammaSpreadError_mono_queries le_rfl (hqRO .H_FO)
  have hct : qromCollBound (G.qRO .H_ct) 256 ≤ qromCollBound qH 256 :=
    qromCollBound_mono (hqRO .H_ct)
  have hpk : qromCollBound (G.qRO .H_pk) 256 ≤ qromCollBound qH 256 :=
    qromCollBound_mono (hqRO .H_pk)
  have h16 : qromCollBound qH 256 + qromCollBound qH 256 = 16 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) := by
    unfold qromCollBound
    ring
  linarith

/-! ## Full Single-Adversary QROM IND-CCA2 + Berik U-12 Capstones (`M = 10 ^ 6`) -/

/-- Total two-bit statistical QROM overhead (O2H `mat_seed`/`z`/`H_KDF`, Zhandry `H_ct`/`H_pk`
collisions, and `γ`-spread `ε_γ`) summed across both challenge bits `b = false, true` at 256-bit
oracle widths (`2 ^ 256`, `√(2 ^ 256) = 2 ^ 128`). -/
noncomputable def qromStatOverhead (qH qD γ : ℕ) : ℝ :=
  12 * (qH : ℝ) / (2 ^ 128 : ℝ) +
    32 * (qH : ℝ) ^ 3 / (2 ^ 256 : ℝ) +
    2 * gammaSpreadError qD qH γ

/-- **Xiphos-768 Full QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`, 256-bit oracles).**
Chains a SINGLE quantum adversary `G` end-to-end across all five QROM games (zero un-wired
multi-adversary gap, zero factor-of-`10 ^ 6` MLWR hybrid loss, classical `ivk_c` exposed),
bounding `|G.probGame0 false - G.probGame0 true|` by:
* `qromStatOverhead qH qD γ` (`12 * qH / 2 ^ 128 + 32 * qH ^ 3 / 2 ^ 256 + 2 * ε_γ(qD, qH, γ)`),
* computational `M-FFP-NG` + key-independent `ε_{δ_ik}` + AEAD integrity across `b = false, true`,
* semi-classical O2H `M`-key OW-CPA across `b = false, true`,
* one-shot `10 ^ 6`-block (`768,000,000` scalar LWR samples) and `1`-block Decision-MLWR across
  `b = false, true`, plus
* AEAD Q-IND-CPA (`aeadIndCpaAdvantage`).

Residual assumptions: `M-FFP-NG`, `ε_{δ_ik}`, Kopis-768 `γ`-spreadness, `M`-key OW-CPA,
Multi-Sample Decision-MLWR at `768,000,000` and `1` block, AEAD integrity and Q-IND-CPA, and
`QromIndCcaU12Game` hybrid-lift hypotheses. -/
theorem xiphos768_qrom_ind_cca2_u12_capstone {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {qD qOw qH γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      (10 ^ 6) 256 qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)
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
        (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  refine ⟨xiphos768_samples_eq, ?_⟩
  have hmain := qrom_ind_cca2_u12_prob_le G
  have hf := perBitHopBound_256_le G hSeed hSS hqRO false
  have ht := perBitHopBound_256_le G hSeed hSS hqRO true
  have hstat :
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) +
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) =
      qromStatOverhead qH qD γ := by
    unfold qromStatOverhead qromCollBound
    ring
  linarith

/-- **Xiphos-1024 Full QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`, 256-bit oracles).**
Specializes the single-adversary QROM IND-CCA2 + U-12 chain to Xiphos-1024 (`1,024,000,000` scalar
LWR samples, zero factor-of-`10 ^ 6` MLWR loss, classical `ivk_c` exposed). Same residual
assumptions and scope as `xiphos768_qrom_ind_cca2_u12_capstone`. -/
theorem xiphos1024_qrom_ind_cca2_u12_capstone {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask AeadState : Type*}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk]
    [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {qD qOw qH γ : ℕ}
    {X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf : Type*}
    [Fintype X_ow] [Fintype Z_div] [Fintype Z_fb] [Fintype Z_ffp]
    [Fintype Z_ct] [Fintype Z_pk] [Fintype Z_ow] [Fintype Z_kdf]
    (G : QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask AeadState
      (10 ^ 6) 256 qD qOw γ X_ow Z_div Z_fb Z_ffp Z_ct Z_pk Z_ow Z_kdf)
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
        (aeadIndCpaAdvantage ⟨G.alg.aeadEncrypt⟩ G.aeadAdv).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  refine ⟨xiphos1024_samples_eq, ?_⟩
  have hmain := qrom_ind_cca2_u12_prob_le G
  have hf := perBitHopBound_256_le G hSeed hSS hqRO false
  have ht := perBitHopBound_256_le G hSeed hSS hqRO true
  have hstat :
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) +
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) =
      qromStatOverhead qH qD γ := by
    unfold qromStatOverhead qromCollBound
    ring
  linarith

/-! ## QROM Diversified Public-Key Unlinkability Capstones (`M = 10 ^ 6`) -/

/-- **Xiphos-768 QROM Diversified Public-Key Unlinkability Capstone (`M = 10 ^ 6`, 256-bit seeds).**
Combines the QROM `H_div` hidden-prefix O2H bound (`4 * qDiv / 2 ^ 128` for `mat_seed_0, mat_seed_1`)
with two one-shot `(10 ^ 6 + 1)`-block Multi-Sample Decision-MLWR hops (`768,000,768` scalar LWR
samples per secret key, zero factor-of-`10 ^ 6` hybrid loss) and exact ideal guess probability
`1 / 2`. Conditional on `mat_seed` secrecy (Finding F-01) and Multi-Sample Decision-MLWR. -/
theorem xiphos768_qrom_unlinkability_capstone {Seed Div Secret Matrix Sample : Type*}
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Div]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {cfg : MLWRConfig Secret Matrix Sample} {qDiv : ℕ} {Z₀ Z₁ : Type*}
    [Fintype Z₀] [Fintype Z₁]
    (U : QromUnlinkabilityGame Seed Div Secret Matrix Sample cfg (10 ^ 6) 256 qDiv Z₀ Z₁)
    (hSeed : Fintype.card Seed = 2 ^ 256) :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      U.probQromGuess ≤
        (1 / 2 : ℝ) +
          4 * (qDiv : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) U.mlwrAdv)).toReal +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) U.mlwrAdv)).toReal := by
  refine ⟨xiphos768_unlink_samples_eq, ?_⟩
  have h := qrom_unlinkability_prob_le U
  rw [hSeed, sqrt_two_pow_256_eq] at h
  exact h

/-- **Xiphos-1024 QROM Diversified Public-Key Unlinkability Capstone (`M = 10 ^ 6`, 256-bit seeds).**
Specializes `qrom_unlinkability_prob_le` to Xiphos-1024 (`1,024,001,024` scalar LWR samples per
secret key, zero factor-of-`10 ^ 6` hybrid loss). Same residual assumptions as
`xiphos768_qrom_unlinkability_capstone`. -/
theorem xiphos1024_qrom_unlinkability_capstone {Seed Div Secret Matrix Sample : Type*}
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Div]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {cfg : MLWRConfig Secret Matrix Sample} {qDiv : ℕ} {Z₀ Z₁ : Type*}
    [Fintype Z₀] [Fintype Z₁]
    (U : QromUnlinkabilityGame Seed Div Secret Matrix Sample cfg (10 ^ 6) 256 qDiv Z₀ Z₁)
    (hSeed : Fintype.card Seed = 2 ^ 256) :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      U.probQromGuess ≤
        (1 / 2 : ℝ) +
          4 * (qDiv : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist0 cfg (10 ^ 6) U.mlwrAdv)).toReal +
          (mlwrAdvantage cfg (10 ^ 6 + 1) (unlinkDist1 Matrix Sample (10 ^ 6) U.mlwrAdv)).toReal := by
  refine ⟨xiphos1024_unlink_samples_eq, ?_⟩
  have h := qrom_unlinkability_prob_le U
  rw [hSeed, sqrt_two_pow_256_eq] at h
  exact h

/-! ## Headline Comparative Theorem and Concrete QROM Finite-Security Evaluations -/

/-- Generic power-splitting helper avoiding large `norm_num` exponents (`> 256`): bounds
`gammaSpreadError qD qG (2 * k)` by splitting `(2 ^ (2 * k))⁻¹ = (2 ^ k)⁻¹ * (2 ^ k)⁻¹`. -/
private theorem gammaSpreadError_even_split (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) := by
  rw [gammaSpreadError_even, Nat.two_mul k, pow_add, mul_inv]

/-- Exact arithmetic helper: `gammaSpreadError (2 ^ 40) (2 ^ 64) 256 ≤ (2 ^ 18 : ℝ)⁻¹`. -/
private theorem gammaSpreadError_q64_256_le :
    gammaSpreadError (2 ^ 40) (2 ^ 64) 256 ≤ ((2 ^ 18 : ℝ))⁻¹ := by
  have hev := gammaSpreadError_even_split (2 ^ 40) (2 ^ 64) 128
  rw [show 2 * 128 = 256 by norm_num] at hev
  rw [hev]; push_cast; norm_num

/-- Exact arithmetic helper: `gammaSpreadError (2 ^ 40) (2 ^ 64) 320 ≤ (2 ^ 50 : ℝ)⁻¹`. -/
private theorem gammaSpreadError_q64_320_le :
    gammaSpreadError (2 ^ 40) (2 ^ 64) 320 ≤ ((2 ^ 50 : ℝ))⁻¹ := by
  have hev := gammaSpreadError_even_split (2 ^ 40) (2 ^ 64) 160
  rw [show 2 * 160 = 320 by norm_num] at hev
  rw [hev]; push_cast; norm_num

/-- Exact arithmetic helper: `gammaSpreadError (2 ^ 40) (2 ^ 64) 360 ≤ (2 ^ 70 : ℝ)⁻¹`. -/
private theorem gammaSpreadError_q64_360_le :
    gammaSpreadError (2 ^ 40) (2 ^ 64) 360 ≤ ((2 ^ 70 : ℝ))⁻¹ := by
  have hev := gammaSpreadError_even_split (2 ^ 40) (2 ^ 64) 180
  rw [show 2 * 180 = 360 by norm_num] at hev
  rw [hev]; push_cast; norm_num

/-- **Headline Comparative Capstone: HHM22 + DFMS22 Escapes the Naive HHK17 QROM DFR Cliff for
Xiphos-768 at `(q_H = 2 ^ 64, q_D = 2 ^ 40)`.**

Establishes by exact rational and real arithmetic:
1. **Naive HHK17 / BHHHP19 worst-case QROM DFR cliff:** at `q_H = 2 ^ 64` and Kopis-768 honest
   DFR `δ_768 = 2 ^ (-136)`, `8 * (2 ^ 64) ^ 2 * 2 ^ (-136) = 2 ^ (-5)` (`1 / 32`, near-vacuous).
2. **HHM22 + DFMS22 Non-Generic QROM statistical overhead (`qromStatOverhead`):**
   - O2H `mat_seed` / `z` / `H_KDF` overhead: `12 * 2 ^ 64 / 2 ^ 128 ≤ 2 ^ (-60)`.
   - Zhandry `H_ct` / `H_pk` collision overhead: `32 * (2 ^ 64) ^ 3 / 2 ^ 256 = 2 ^ (-59)`.
   - Exact `γ`-spread thresholds at `(q_D = 2 ^ 40, q_H = 2 ^ 64)`:
     - `γ = 256`: `ε_γ ≤ 2 ^ (-18)` and total statistical overhead `≤ 2 ^ (-17) < 2 ^ (-5)`;
     - `γ = 320`: `ε_γ ≤ 2 ^ (-50)` and total statistical overhead `≤ 2 ^ (-49)`;
     - `γ = 360`: `ε_γ ≤ 2 ^ (-70)` (`> 64`-bit spread margin) and total statistical overhead
       `≤ 2 ^ (-58)` (dominated by Zhandry `H_ct`/`H_pk` collision `2 ^ (-59)`).

**Honesty caveat (`fv-preflight`):** The statistical terms above exclude the residual
computational and key-independent terms (`M-FFP-NG`, `ε_{δ_ik}`, `M`-block + `1`-block MLWR at
`768,000,000` samples, `M`-key OW-CPA, AEAD integrity and Q-IND-CPA), and assume Kopis-768
achieves the stated ciphertext `γ`-spreadness (bridged to Kopis-768's `7680`-bit uniform floor
via `kopis768_qrom_spread_bridge`). -/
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
  have ho2h : 12 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 60 : ℝ)⁻¹ := by
    push_cast; norm_num
  have hcoll : 32 * ((2 ^ 64 : ℕ) : ℝ) ^ 3 / (2 ^ 256 : ℝ) = (2 ^ 59 : ℝ)⁻¹ := by
    push_cast; norm_num
  have hg256 := gammaSpreadError_q64_256_le
  have hg320 := gammaSpreadError_q64_320_le
  have hg360 := gammaSpreadError_q64_360_le
  have hs256 : qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 17 : ℝ)⁻¹ := by
    unfold qromStatOverhead
    have hev := gammaSpreadError_even_split (2 ^ 40) (2 ^ 64) 128
    rw [show 2 * 128 = 256 by norm_num] at hev
    rw [hev, hcoll]
    push_cast
    norm_num
  have hs320 : qromStatOverhead (2 ^ 64) (2 ^ 40) 320 ≤ (2 ^ 49 : ℝ)⁻¹ := by
    unfold qromStatOverhead
    have hev := gammaSpreadError_even_split (2 ^ 40) (2 ^ 64) 160
    rw [show 2 * 160 = 320 by norm_num] at hev
    rw [hev, hcoll]
    push_cast
    norm_num
  have hs360 : qromStatOverhead (2 ^ 64) (2 ^ 40) 360 ≤ (2 ^ 58 : ℝ)⁻¹ := by
    unfold qromStatOverhead
    have hev := gammaSpreadError_even_split (2 ^ 40) (2 ^ 64) 180
    rw [show 2 * 180 = 360 by norm_num] at hev
    rw [hev, hcoll]
    push_cast
    norm_num
  have hlt : qromStatOverhead (2 ^ 64) (2 ^ 40) 256 <
      8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ := by
    rw [hhhk]
    exact lt_of_le_of_lt hs256 (by norm_num)
  exact ⟨hhhk, ho2h, hcoll, hg256, hg320, hg360, hs256, hs320, hs360, hlt⟩

/-- **Xiphos-768 QROM finite-security numerical evaluations at `(q_H = 2 ^ 48, q_D = 2 ^ 32)` and
`(q_H = 2 ^ 64, q_D = 2 ^ 40)`.**
Summarizes the HHM22 + DFMS22 statistical overhead (`γ = 256` and `γ = 320`) alongside the naive
HHK17 QROM DFR evaluations (`2 ^ (-37)` and `2 ^ (-5)`) and QROM unlinkability O2H `mat_seed`
terms (`2 ^ (-78)` and `2 ^ (-62)`). Residual computational/statistical terms (`M-FFP-NG`,
`ε_{δ_ik}`, MLWR at `768,000,000` samples, `M`-key OW-CPA, AEAD) remain separate. -/
theorem xiphos768_qrom_finite_security :
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 48) (2 ^ 32) 320 ≤ (2 ^ 73 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 256 ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (qromStatOverhead (2 ^ 64) (2 ^ 40) 320 ≤ (2 ^ 49 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 78 : ℝ)⁻¹) ∧
    (4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) = (2 ^ 62 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) := by
  have h48_256 : qromStatOverhead (2 ^ 48) (2 ^ 32) 256 ≤ (2 ^ 41 : ℝ)⁻¹ := by
    unfold qromStatOverhead
    have hev := gammaSpreadError_even_split (2 ^ 32) (2 ^ 48) 128
    rw [show 2 * 128 = 256 by norm_num] at hev
    rw [hev]; push_cast; norm_num
  have h48_320 : qromStatOverhead (2 ^ 48) (2 ^ 32) 320 ≤ (2 ^ 73 : ℝ)⁻¹ := by
    unfold qromStatOverhead
    have hev := gammaSpreadError_even_split (2 ^ 32) (2 ^ 48) 160
    rw [show 2 * 160 = 320 by norm_num] at hev
    rw [hev]; push_cast; norm_num
  refine ⟨h48_256, h48_320,
    xiphos768_hhm22_escapes_hhk17_cliff_capstone.2.2.2.2.2.2.1,
    xiphos768_hhm22_escapes_hhk17_cliff_capstone.2.2.2.2.2.2.2.1,
    by push_cast; norm_num, by push_cast; norm_num,
    xiphos768_qrom_dfr_q48_error_bound.1,
    xiphos768_qrom_dfr_q64_error_bound.1⟩

/-- **Xiphos-1024 QROM finite-security numerical evaluations at `(q_H = 2 ^ 48, q_D = 2 ^ 32)` and
`(q_H = 2 ^ 64, q_D = 2 ^ 40)`.**
Summarizes the HHM22 + DFMS22 statistical overhead (`γ = 256` and `γ = 320`) alongside the naive
HHK17 QROM DFR evaluations (`2 ^ (-66)` and `2 ^ (-34)`) and QROM unlinkability O2H `mat_seed`
terms (`2 ^ (-78)` and `2 ^ (-62)`). Residual computational/statistical terms (`M-FFP-NG`,
`ε_{δ_ik}`, MLWR at `1,024,000,000` samples, `M`-key OW-CPA, AEAD) remain separate. -/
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
  ⟨xiphos768_qrom_finite_security.1,
    xiphos768_qrom_finite_security.2.1,
    xiphos768_qrom_finite_security.2.2.1,
    xiphos768_qrom_finite_security.2.2.2.1,
    xiphos768_hhm22_escapes_hhk17_cliff_capstone.2.2.2.2.2.2.2.2.1,
    xiphos768_qrom_finite_security.2.2.2.2.1,
    xiphos768_qrom_finite_security.2.2.2.2.2.1,
    xiphos1024_qrom_dfr_q48_error_bound.1,
    xiphos1024_qrom_dfr_q64_error_bound.1⟩

end Xiphos.QROM.Capstones
