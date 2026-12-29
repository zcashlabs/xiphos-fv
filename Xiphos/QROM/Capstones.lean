module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Capstones
public import Xiphos.Kopis.Spread
public import Xiphos.Params
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.QROM.LiveCapstone
public import Xiphos.Security.QROMBounds

@[expose] public section

/-!
# Concrete Deployed-Literal QROM Capstones for Xiphos-768 and Xiphos-1024

Specializes the live Wave 6 QROM pipeline (`Xiphos.QROM.LiveCapstone`), canonical HHM22
`M-FFP-NG` game (`Xiphos.QROM.FailingGracefully`), and joint-`H_div` interactive unlinkability
theorem (`Xiphos.QROM.InteractiveQROM`) to the deployed literal parameters of **Xiphos-768** and
**Xiphos-1024** (`M = 10 ^ 6`, `m = 256`-bit oracles with `√(2 ^ 256) = 2 ^ 128`, query profiles
`(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`, and honest birthday-safe spread thresholds
`γ ∈ {224, 240, 254, 255}`).

* **Wave 2 cleanup**: the orphaned Wave 2 free-real `QromIndCcaU12Game` / `QromClosureFoHybrid`
  capstone chain has been removed; all capstones now wire directly to `LiveCapstone` and
  `InteractiveQROM`.
* **Bridges and ceilings**: `xiphos{768,1024}_qrom_bridge_eq`,
  `kopis{768,1024}_randmat_cbd_helper` (random-matrix CBD helper only — does **not**
  discharge fixed-key `H_FO`-seed spreadness; legacy `FixedKeySeededSpreadAssumptionA4` was
  disproved at `pk = ⟨0, 0⟩` and replaced by `AdmissibleKeySeededSpreadAssumptionA4` with
  `γ ≤ 255`), and `gamma_le_{m,256}_of_*`.
* **Headline wire-PK QROM unlinkability** (equal seeds discarded, fixed `baseTables` / `sched`):
  `xiphos{768,1024}_qrom_unlinkability_capstone` (rewired to
  `xiphos_interactive_qrom_seeded_unlinkability_prob_le`).
* **Conditional QROM sub-reductions & arithmetic checks** (NOT headline; classical ROM selective
  hybrid confidentiality with adaptive post-challenge queries is the headline, living in
  `Xiphos.Capstones`):
  `xiphos{768,1024}_live_qrom_ind_cca2_u12_conditional_of_hop12`,
  `xiphos768_hhm22_vs_hhk17_conditional_arith`, and `xiphos{768,1024}_qrom_stat_overhead_arith`.
-/

namespace Xiphos.QROM.Capstones

open Xiphos Xiphos.Capstones Xiphos.Kopis Xiphos.QROM Xiphos.Security Xiphos.Security.QROMBounds
open scoped ENNReal

/-! ## Bridge equations, `γ ≤ 256` ceiling, and random-matrix CBD helper -/

/-- Exact square root of the 256-bit oracle cardinality: `√(2 ^ 256 : ℝ) = (2 ^ 128 : ℝ)`. -/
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

/-- Kopis-768 **random-matrix CBD helper** spread bound for any `γ ≤ 255` (intentional `H_FO`
255-bit ceiling cap, not tight to this helper, whose proof needs only `γ < 7680`). Does **not**
discharge fixed-key `H_FO`-seed spreadness (legacy `FixedKeySeededSpreadAssumptionA4` is disproved
at `pk = ⟨0, 0⟩`; see `AdmissibleKeySeededSpreadAssumptionA4`). -/
theorem kopis768_randmat_cbd_helper
    (vecB : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params) (γ : ℕ) (hγ : γ ≤ 255)
    (hmlwr : ∀ c : PkeCiphertext xiphos768Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) 1
        (kopisSpreadDistinguisher xiphos768Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCbdCtHelper xiphos768Params (cbdSecretPMF xiphos768Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos768Params (cbdSecretPMF xiphos768Params) vecB m γ
    (by have : xiphos768Params.logP * xiphos768Params.n * xiphos768Params.ℓ = 7680 := rfl; omega)
    hmlwr

/-- Kopis-1024 **random-matrix CBD helper** spread bound for any `γ ≤ 255` (intentional `H_FO`
255-bit ceiling cap, not tight to this helper, whose proof needs only `γ < 10240`). Does **not**
discharge fixed-key `H_FO`-seed spreadness (legacy `FixedKeySeededSpreadAssumptionA4` is disproved
at `pk = ⟨0, 0⟩`; see `AdmissibleKeySeededSpreadAssumptionA4`). -/
theorem kopis1024_randmat_cbd_helper
    (vecB : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params) (γ : ℕ) (hγ : γ ≤ 255)
    (hmlwr : ∀ c : PkeCiphertext xiphos1024Params,
      mlwrAdvantage (kopisEncVecMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) 1
        (kopisSpreadDistinguisher xiphos1024Params c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCbdCtHelper xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m) γ :=
  kopis_isGammaSpread_of_mlwr_bound xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m γ
    (by have : xiphos1024Params.logP * xiphos1024Params.n * xiphos1024Params.ℓ = 10240 := rfl; omega)
    hmlwr

/-! ## Actual live two-bit statistical overhead expression -/

/-- Exact two-bit statistical overhead of `LiveCapstone.honest_live_qrom_ind_cca2_u12_prob_le`
at `m = 256`-bit oracle widths under `∀ i, qRO i ≤ qH`, including the tight HHM22
`2 * (qD + 1) * δInd` independent-key failure term, `unpubDivError`, symmetric Game 1 / Game 2
published key-hash and Game `2 → 2.25` collision terms (`6 * M*(M-1)/2^256`), and simulator /
real-`hKdf` `H_KDF` routing (`32 * qH / 2^128 + 2 * qD * matchCap / 2^256`).
Does **not** bound `honestCtCollProb`, `liveOwStepBound`, AEAD, `mFfpNgBitGuessAdv`, `samplerDistAdvantage`,
or MLWR terms (all of which remain in `compBit`). -/
noncomputable def liveQromStatOverhead (M qH qD matchCap γ : ℕ) (δInd : ℝ) : ℝ :=
  32 * (qH : ℝ) / (2 ^ 128 : ℝ) +
    6 * ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ 256 : ℝ) +
    4 * (qD : ℝ) * (M : ℝ) / (2 ^ 256 : ℝ) +
    2 * (qD : ℝ) * (matchCap : ℝ) / (2 ^ 256 : ℝ) +
    2 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ +
    2 * gammaSpreadError qD qH γ +
    2 * ((qD : ℝ) + 1) * δInd

/-- `gammaSpreadError` is antitone in the spread exponent `γ`. -/
theorem gammaSpreadError_anti_gamma (qD qG : ℕ) {γ₁ γ₂ : ℕ} (hγ : γ₁ ≤ γ₂) :
    gammaSpreadError qD qG γ₂ ≤ gammaSpreadError qD qG γ₁ := by
  unfold gammaSpreadError
  have hpow : (2 : ℝ) ^ γ₁ ≤ (2 : ℝ) ^ γ₂ :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hγ
  have hsqrt : Real.sqrt ((2 : ℝ) ^ γ₁) ≤ Real.sqrt ((2 : ℝ) ^ γ₂) := Real.sqrt_le_sqrt hpow
  have hinv_s : (Real.sqrt ((2 : ℝ) ^ γ₂))⁻¹ ≤ (Real.sqrt ((2 : ℝ) ^ γ₁))⁻¹ :=
    inv_anti₀ (by positivity) hsqrt
  have hinv_p : ((2 : ℝ) ^ γ₂)⁻¹ ≤ ((2 : ℝ) ^ γ₁)⁻¹ := inv_anti₀ (by positivity) hpow
  gcongr

/-- `liveQromStatOverhead` is antitone in the spread exponent `γ`. -/
theorem liveQromStatOverhead_anti_gamma (M qH qD matchCap : ℕ) {γ₁ γ₂ : ℕ} (δInd : ℝ)
    (hγ : γ₁ ≤ γ₂) :
    liveQromStatOverhead M qH qD matchCap γ₂ δInd ≤
      liveQromStatOverhead M qH qD matchCap γ₁ δInd := by
  unfold liveQromStatOverhead
  have hpow : ((2 : ℝ) ^ γ₂)⁻¹ ≤ ((2 : ℝ) ^ γ₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hγ)
  have hg := gammaSpreadError_anti_gamma qD qH hγ
  linarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 * (qD : ℝ) by positivity)]

/-- Parametric 256-bit upper bound on `liveQromPerBitBound` under `∀ i, qRO i ≤ qH`. -/
theorem liveQromPerBitBound_256_le {T : XiphosTypes} {M qD qH γ matchCap : ℕ}
    {PubData SecData State_ffp : Type} [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    (cfg : HonestQromConfig T M 256) (qRO : XiphosOracleId → ℕ) (hqRO : ∀ i, qRO i ≤ qH)
    (pt : T.Plaintext) (intAdv : AeadIntCtxtAdversary T.AeadCt) (εFresh : ℝ)
    (ffpGm : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand)
    (ffpAdv : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD)
    (δInd εTable13 εTable32 ctCollTerm owTerm εGenSecret εMlwrKeys εMlwrCt : ℝ) :
    liveQromPerBitBound (γ := γ) cfg qRO pt intAdv εFresh ffpGm ffpAdv δInd
        εTable13 εTable32 ctCollTerm owTerm matchCap εGenSecret εMlwrKeys εMlwrCt ≤
      (16 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        3 * ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ 256 : ℝ) +
        2 * (qD : ℝ) * (M : ℝ) / (2 ^ 256 : ℝ) +
        (qD : ℝ) * (matchCap : ℝ) / (2 ^ 256 : ℝ) +
        (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ +
        gammaSpreadError qD qH γ +
        ((qD : ℝ) + 1) * δInd) +
      ((aeadIntCtxtAdvantage cfg.alg pt intAdv).toReal + (qD : ℝ) * εFresh +
        2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv ffpGm ffpAdv +
        εTable13 + εTable32 +
        ctCollTerm + owTerm + (εGenSecret + εMlwrKeys + εMlwrCt)) := by
  unfold liveQromPerBitBound liveHop12Bound unpubDivError
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 256 : ℝ) by norm_num,
    show Real.sqrt (2 ^ 256 : ℝ) = (2 ^ 128 : ℝ) by
      rw [show (2 ^ 256 : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
  have hdiv : (qRO .H_div : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_div)
  have hfb : (qRO .H_fb : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_fb)
  have hpk : (qRO .H_pk : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_pk)
  have hkdf : (qRO .H_KDF : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_KDF)
  have hfo := gammaSpreadError_mono_queries (qD₁ := qD) (qD₂ := qD) (γ := γ) le_rfl (hqRO .H_FO)
  have hq01 : 2 * ((qRO .H_div : ℝ) + (qRO .H_fb : ℝ)) / (2 ^ 128 : ℝ) ≤
      4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
    calc _ ≤ 2 * ((qH : ℝ) + (qH : ℝ)) / (2 ^ 128 : ℝ) := by gcongr
      _ = _ := by ring
  have hdiv' : 2 * (qRO .H_div : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
  have hpk' : 2 * (qRO .H_pk : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
  have hkdf' : 2 * (qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
  linarith

/-! ## Conditional Live QROM Selective Hybrid Confidentiality + U-12 (NOT headline) -/

section LiveCapstones

variable {T : XiphosTypes} {qD qH γ matchCap : ℕ}
  {W X_ext Z_ext α_ext State_ffp Z_int : Type}
  {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.SecretVec] [DecidableEq T.SecretVec]
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
  [Fintype State_ffp] [Fintype Z_int]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag]
  (cfg : HonestQromConfig T (10 ^ 6) 256)
  (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
    (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
  (A : InteractiveXiphosQAdv T (10 ^ 6) 256 qD W) (msgEnum : List T.Msg)
  (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
  (hqRO : ∀ i, A.qRO i ≤ qH)
  (hMatchCap : ∀ (smp : HonestSample T 256) (hCt : T.Ct → BitVec 256) (hPk : T.Pk → BitVec 256)
    (hFO : LiveFoTbl T 256) (q : DecapQuery T), q.ctX ≠ smp.challengeCt cfg →
    (simCandSsSet cfg (fun j => (smp.pubKeys cfg j).2) hCt smp.hSs hPk hFO msgEnum q).card ≤
      matchCap)
  (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
    (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b)
  (δInd : ℝ) (hδInd : ∀ b : Bool, (W12 b).δInd ≤ δInd)

include hqOwPos hqRO hMatchCap hδInd in
private theorem live_qrom_ind_cca2_u12_256_le :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Pk := T.decEqPk; letI : DecidableEq T.Seed := T.decEqSeed
    let compBit (b : Bool) : ℝ :=
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (W12 b).intCtxtAdv).toReal +
        (qD : ℝ) * (W12 b).εFresh +
        2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv (W12 b).ffpGame.toGame (W12 b).ffpAdv +
        (W12 b).εTable13 + (W12 b).εTable32 +
        honestCtCollProb cfg A msgEnum b +
        liveOwStepBound cfg br A msgEnum b +
        ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
            (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg (10 ^ 6)
            (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
            (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal)
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      liveQromStatOverhead (10 ^ 6) qH qD matchCap γ δInd +
        compBit false + compBit true +
        (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
          (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : DecidableEq T.Pk := T.decEqPk; let _ : DecidableEq T.Seed := T.decEqSeed
  have hmain := honest_live_qrom_ind_cca2_u12_prob_le cfg br A msgEnum hqOwPos
    matchCap hMatchCap W12
  have h0 := liveQromPerBitBound_256_le (γ := γ) (matchCap := matchCap) cfg A.qRO hqRO
    (cfg.challengePt false) (W12 false).intCtxtAdv (W12 false).εFresh (W12 false).ffpGame.toGame (W12 false).ffpAdv
    (W12 false).δInd (W12 false).εTable13 (W12 false).εTable32
    (honestCtCollProb cfg A msgEnum false) (liveOwStepBound cfg br A msgEnum false)
    (samplerDistAdvantage br.genSecret br.pke.encSecretDist
      (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum false)).toReal
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg (10 ^ 6)
      (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum false)).toReal
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum false)).toReal
  have h1 := liveQromPerBitBound_256_le (γ := γ) (matchCap := matchCap) cfg A.qRO hqRO
    (cfg.challengePt true) (W12 true).intCtxtAdv (W12 true).εFresh (W12 true).ffpGame.toGame (W12 true).ffpAdv
    (W12 true).δInd (W12 true).εTable13 (W12 true).εTable32
    (honestCtCollProb cfg A msgEnum true) (liveOwStepBound cfg br A msgEnum true)
    (samplerDistAdvantage br.genSecret br.pke.encSecretDist
      (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum true)).toReal
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg (10 ^ 6)
      (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum true)).toReal
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum true)).toReal
  have hδ0 := hδInd false; have hδ1 := hδInd true
  unfold liveQromStatOverhead
  nlinarith [show (0 : ℝ) ≤ (qD : ℝ) + 1 by positivity]

include hqOwPos hqRO hMatchCap hδInd in
/-- **Xiphos-768 Live QROM Selective Hybrid Confidentiality + U-12 (`M = 10 ^ 6`, `m = 256`).**
Modular conditional theorem (NOT headline; classical ROM selective hybrid confidentiality is the
headline). Generic in `cfg`, `br`, and `δInd` (same underlying theorem
`live_qrom_ind_cca2_u12_256_le` as `xiphos1024_live_qrom_ind_cca2_u12_conditional_of_hop12`,
paired with `xiphos768_samples_eq`). Selective challenge, fixed oracle schedule, projected queries,
and positive query premise `0 < qRO .H_FO + qRO .H_ss`. Conditional on `W12` (unreduced `εTable13`,
`εTable32`, and witness-chosen C3 fields) and `hMatchCap`; `honestCtCollProb` and
`liveOwStepBound` remain in `compBit` (not bounded by `liveQromStatOverhead`). -/
theorem xiphos768_live_qrom_ind_cca2_u12_conditional_of_hop12 :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Pk := T.decEqPk; letI : DecidableEq T.Seed := T.decEqSeed
    let compBit (b : Bool) : ℝ :=
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (W12 b).intCtxtAdv).toReal +
        (qD : ℝ) * (W12 b).εFresh +
        2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv (W12 b).ffpGame.toGame (W12 b).ffpAdv +
        (W12 b).εTable13 + (W12 b).εTable32 +
        honestCtCollProb cfg A msgEnum b +
        liveOwStepBound cfg br A msgEnum b +
        ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
            (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg (10 ^ 6)
            (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
            (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal)
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
        liveQromStatOverhead (10 ^ 6) qH qD matchCap γ δInd +
          compBit false + compBit true +
          (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
            (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal :=
  ⟨xiphos768_samples_eq,
    live_qrom_ind_cca2_u12_256_le cfg br A msgEnum hqOwPos hqRO hMatchCap W12 δInd hδInd⟩

include hqOwPos hqRO hMatchCap hδInd in
/-- **Xiphos-1024 Live QROM Selective Hybrid Confidentiality + U-12 (`M = 10 ^ 6`, `m = 256`).**
Modular conditional theorem (NOT headline; classical ROM selective hybrid confidentiality is the
headline). Generic in `cfg`, `br`, and `δInd` (same underlying theorem
`live_qrom_ind_cca2_u12_256_le` as `xiphos768_live_qrom_ind_cca2_u12_conditional_of_hop12`,
paired with `xiphos1024_samples_eq`). Selective challenge, fixed oracle schedule, projected queries,
and positive query premise `0 < qRO .H_FO + qRO .H_ss`. Conditional on `W12` (unreduced `εTable13`,
`εTable32`, and witness-chosen C3 fields) and `hMatchCap`; `honestCtCollProb` and
`liveOwStepBound` remain in `compBit` (not bounded by `liveQromStatOverhead`). -/
theorem xiphos1024_live_qrom_ind_cca2_u12_conditional_of_hop12 :
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Pk := T.decEqPk; letI : DecidableEq T.Seed := T.decEqSeed
    let compBit (b : Bool) : ℝ :=
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (W12 b).intCtxtAdv).toReal +
        (qD : ℝ) * (W12 b).εFresh +
        2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv (W12 b).ffpGame.toGame (W12 b).ffpAdv +
        (W12 b).εTable13 + (W12 b).εTable32 +
        honestCtCollProb cfg A msgEnum b +
        liveOwStepBound cfg br A msgEnum b +
        ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
            (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg (10 ^ 6)
            (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal +
          (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
            (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal)
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
        liveQromStatOverhead (10 ^ 6) qH qD matchCap γ δInd +
          compBit false + compBit true +
          (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
            (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal :=
  ⟨xiphos1024_samples_eq,
    live_qrom_ind_cca2_u12_256_le cfg br A msgEnum hqOwPos hqRO hMatchCap W12 δInd hδInd⟩

end LiveCapstones

/-! ## Wire-PK `(ρ, b)` QROM diversified public-key unlinkability (`M = 10 ^ 6`, equal seeds `0`) -/

section UnlinkCapstones

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [DecidableEq T.Div]
  [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] [Fintype Secret]
  {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveSeededUnlinkEnv T Secret Matrix Sample (10 ^ 6) 256)
  (A : InteractiveSeededUnlinkQAdv T Sample (10 ^ 6) 256 W)
  (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)

include hSeed in
/-- **Xiphos-768 Wire-PK `(ρ, b)` QROM Unlinkability (`M = 10 ^ 6`, `|Seed| = 2 ^ 256`).**
Scores equal master seeds (`ms0 = ms1`) as `0` (`probQromGuessNoColl`), fixes non-`H_div` tables
and unprogrammed `H_div` rows to `baseTables` (no full shared-table collision game), and fixes
oracle schedule `sched` before the view. -/
theorem xiphos768_qrom_unlinkability_capstone :
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6 + 1) = 768000768 ∧
      E.probQromGuessNoColl A ≤
        (1 / 2 : ℝ) + (2 ^ 256 : ℝ)⁻¹ +
          4 * (totalQueryCount A.sched .H_div : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist1 T.Seed Sample (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal :=
  ⟨xiphos768_unlink_samples_eq, by
    have h := xiphos_interactive_qrom_seeded_unlinkability_prob_le E A
    rw [hSeed, sqrt_two_pow_256_eq, show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 256 : ℝ) by norm_num] at h
    exact h⟩

include hSeed in
/-- **Xiphos-1024 Wire-PK `(ρ, b)` QROM Unlinkability (`M = 10 ^ 6`, `|Seed| = 2 ^ 256`).**
Scores equal master seeds (`ms0 = ms1`) as `0` (`probQromGuessNoColl`), fixes non-`H_div` tables
and unprogrammed `H_div` rows to `baseTables` (no full shared-table collision game), and fixes
oracle schedule `sched` before the view. -/
theorem xiphos1024_qrom_unlinkability_capstone :
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6 + 1) = 1024001024 ∧
      E.probQromGuessNoColl A ≤
        (1 / 2 : ℝ) + (2 ^ 256 : ℝ)⁻¹ +
          4 * (totalQueryCount A.sched .H_div : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist1 T.Seed Sample (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal :=
  ⟨xiphos1024_unlink_samples_eq, by
    have h := xiphos_interactive_qrom_seeded_unlinkability_prob_le E A
    rw [hSeed, sqrt_two_pow_256_eq, show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 256 : ℝ) by norm_num] at h
    exact h⟩

end UnlinkCapstones

/-! ## Headline comparison and finite-security evaluations on `liveQromStatOverhead` -/

/-- Split `(2 ^ (2 * k))⁻¹ = (2 ^ k)⁻¹ * (2 ^ k)⁻¹` inside `gammaSpreadError` for numeric checks. -/
private theorem gammaSpreadError_even_split (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) := by
  rw [gammaSpreadError_even, Nat.two_mul k, pow_add, mul_inv]

/-- Checker for `liveQromStatOverhead (10 ^ 6) qH qD 1 (2 * k) ((2 ^ d)⁻¹) ≤ (2 ^ b)⁻¹`. -/
private theorem liveQromStatOverhead_even_le (qH qD k d b : ℕ)
    (h : 32 * (qH : ℝ) / (2 ^ 128 : ℝ) +
      6 * (((10 ^ 6 : ℕ) : ℝ) * (((10 ^ 6 : ℕ) : ℝ) - 1)) / (2 ^ 256 : ℝ) +
      4 * (qD : ℝ) * ((10 ^ 6 : ℕ) : ℝ) / (2 ^ 256 : ℝ) +
      2 * (qD : ℝ) * (1 : ℝ) / (2 ^ 256 : ℝ) +
      2 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹) +
      2 * (24 * (qD : ℝ) * ((qH : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹)) +
      2 * ((qD : ℝ) + 1) * (2 ^ d : ℝ)⁻¹ ≤ (2 ^ b : ℝ)⁻¹) :
    liveQromStatOverhead (10 ^ 6) qH qD 1 (2 * k) (2 ^ d : ℝ)⁻¹ ≤ (2 ^ b : ℝ)⁻¹ := by
  unfold liveQromStatOverhead
  rw [gammaSpreadError_even_split, Nat.two_mul k, pow_add, mul_inv]
  simpa using h

/-- **Conditional Comparative Arithmetic Check (external parameters):**
Evaluates `liveQromStatOverhead` vs the naive HHK17 formula `8 * qH ^ 2 * δ` at `(2 ^ 64, 2 ^ 40)`
plugging in *external assumed parameters* `matchCap = 1`, `γ ∈ {224, 240, 254, 255}`, and
`δInd = 2 ^ (-136)` (**not** proved for Kopis-768 in Lean; `Kopis/DFR.lean` derives only conditional
single-key `2 ^ (-131)`). Excludes `compBit` (`honestCtCollProb`, `liveOwStepBound`, AEAD,
`mFfpNgBitGuessAdv`, `εTable13`, `εTable32`, `samplerDistAdvantage`, MLWR, and `H_kg`). -/
theorem xiphos768_hhm22_vs_hhk17_conditional_arith :
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) ∧
    (2 * (((2 ^ 64 : ℕ) : ℝ) + 1) * (2 ^ 136 : ℝ)⁻¹ < (2 ^ 70 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 224 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 240 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 254 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 255 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 240 (2 ^ 136 : ℝ)⁻¹ <
      8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 255 (2 ^ 136 : ℝ)⁻¹ <
      8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹) := by
  have hhhk := xiphos768_qrom_dfr_q64_error_bound.1
  have hs240 := liveQromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 120 136 10 (by push_cast; norm_num)
  have hs254 := liveQromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 127 136 17 (by push_cast; norm_num)
  have hs255 := (liveQromStatOverhead_anti_gamma (10 ^ 6) (2 ^ 64) (2 ^ 40) 1
    (2 ^ 136 : ℝ)⁻¹ (by decide : 254 ≤ 255)).trans hs254
  exact ⟨hhhk, by push_cast; norm_num,
    liveQromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 112 136 2 (by push_cast; norm_num),
    hs240, hs254, hs255,
    by rw [hhhk]; exact hs240.trans_lt (by norm_num),
    by rw [hhhk]; exact hs255.trans_lt (by norm_num)⟩

/-- **Xiphos-768 statistical-overhead arithmetic check (external parameter plugs):**
Pure arithmetic evaluation of `liveQromStatOverhead` on *assumed* `M = 10 ^ 6`, `matchCap = 1`,
`δInd = 2 ^ (-136)` (NOT proved for Kopis-768 in Lean), and `γ ∈ {224, 240, 254, 255}` at
`(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`. The `2 ^ (-77) / 2 ^ (-61)` conjuncts bound **only**
the unlinkability statistical term `(2 ^ 256)⁻¹ + 4 * qH / 2 ^ 128`, and the `2 ^ (-37) / 2 ^ (-5)`
conjuncts are pure evaluations of `8 * qH ^ 2 * 2 ^ (-136)`; all conjuncts **exclude** `compBit`
(`honestCtCollProb`, `liveOwStepBound`, AEAD, `mFfpNgBitGuessAdv`, `εTable13`, `εTable32`,
`samplerDistAdvantage`, MLWR, and `H_kg`). -/
theorem xiphos768_qrom_stat_overhead_arith :
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 224 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 26 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 240 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 34 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 254 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 255 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 224 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 240 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 254 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 255 (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    ((2 ^ 256 : ℝ)⁻¹ + 4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 77 : ℝ)⁻¹) ∧
    ((2 ^ 256 : ℝ)⁻¹ + 4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 61 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹) := by
  have hc := xiphos768_hhm22_vs_hhk17_conditional_arith
  have hs254_48 := liveQromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 127 136 41 (by push_cast; norm_num)
  exact ⟨liveQromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 112 136 26 (by push_cast; norm_num),
    liveQromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 120 136 34 (by push_cast; norm_num),
    hs254_48,
    (liveQromStatOverhead_anti_gamma (10 ^ 6) (2 ^ 48) (2 ^ 32) 1
      (2 ^ 136 : ℝ)⁻¹ (by decide : 254 ≤ 255)).trans hs254_48,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    by push_cast; norm_num, by push_cast; norm_num,
    xiphos768_qrom_dfr_q48_error_bound.1, xiphos768_qrom_dfr_q64_error_bound.1⟩

/-- **Xiphos-1024 statistical-overhead arithmetic check (external parameter plugs):**
Pure arithmetic evaluation of `liveQromStatOverhead` on *assumed* `M = 10 ^ 6`, `matchCap = 1`,
`δInd = 2 ^ (-165)` (NOT proved for Kopis-1024 in Lean), and `γ ∈ {224, 240, 254, 255}` at
`(2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)`. The `2 ^ (-77) / 2 ^ (-61)` conjuncts bound **only**
the unlinkability statistical term `(2 ^ 256)⁻¹ + 4 * qH / 2 ^ 128`, and the `2 ^ (-66) / 2 ^ (-34)`
conjuncts are pure evaluations of `8 * qH ^ 2 * 2 ^ (-165)`; all conjuncts **exclude** `compBit`
(`honestCtCollProb`, `liveOwStepBound`, AEAD, `mFfpNgBitGuessAdv`, `εTable13`, `εTable32`,
`samplerDistAdvantage`, MLWR, and `H_kg`). -/
theorem xiphos1024_qrom_stat_overhead_arith :
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 224 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 26 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 240 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 34 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 254 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 48) (2 ^ 32) 1 255 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 224 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 2 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 240 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 10 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 254 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    (liveQromStatOverhead (10 ^ 6) (2 ^ 64) (2 ^ 40) 1 255 (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 17 : ℝ)⁻¹) ∧
    ((2 ^ 256 : ℝ)⁻¹ + 4 * ((2 ^ 48 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 77 : ℝ)⁻¹) ∧
    ((2 ^ 256 : ℝ)⁻¹ + 4 * ((2 ^ 64 : ℕ) : ℝ) / (2 ^ 128 : ℝ) ≤ (2 ^ 61 : ℝ)⁻¹) ∧
    (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 66 : ℝ)⁻¹) ∧
    (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 34 : ℝ)⁻¹) := by
  have hs254_48 := liveQromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 127 165 41 (by push_cast; norm_num)
  have hs254_64 := liveQromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 127 165 17 (by push_cast; norm_num)
  exact ⟨liveQromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 112 165 26 (by push_cast; norm_num),
    liveQromStatOverhead_even_le (2 ^ 48) (2 ^ 32) 120 165 34 (by push_cast; norm_num),
    hs254_48,
    (liveQromStatOverhead_anti_gamma (10 ^ 6) (2 ^ 48) (2 ^ 32) 1
      (2 ^ 165 : ℝ)⁻¹ (by decide : 254 ≤ 255)).trans hs254_48,
    liveQromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 112 165 2 (by push_cast; norm_num),
    liveQromStatOverhead_even_le (2 ^ 64) (2 ^ 40) 120 165 10 (by push_cast; norm_num),
    hs254_64,
    (liveQromStatOverhead_anti_gamma (10 ^ 6) (2 ^ 64) (2 ^ 40) 1
      (2 ^ 165 : ℝ)⁻¹ (by decide : 254 ≤ 255)).trans hs254_64,
    by push_cast; norm_num, by push_cast; norm_num,
    xiphos1024_qrom_dfr_q48_error_bound.1, xiphos1024_qrom_dfr_q64_error_bound.1⟩

end Xiphos.QROM.Capstones
