module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Capstones
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.CollWeight
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Spread
public import Xiphos.Params
public import Xiphos.QROM.ImplicitHq
public import Xiphos.Security.MLWR
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Admissible-key spread bounds and classical-ROM / QROM discharge for Kopis

Connects the unconditional random-matrix collision bounds from `Xiphos.Kopis.CollWeight` to
admissible-key spreadness (`AdmissibleKeySeededSpreadAssumptionA4`), the Wave 11 QROM
hypotheses (`PublishedKeySpreadBound`, `badPublishedKeyProb`, `SeedAvgUnpubSpreadBound`), and
the classical-ROM capstone (`UnifiedROM.hSpread`, discharged via matrix clamping).

## Main results
* `kopis768_badKey_prob_le_tau512`, `kopis1024_badKey_prob_le_tau512` — direct Markov bounds
  from `kopis{768,1024}_collWeight_error_bound` (`≤ 2 ^ (-923)` and `≤ 2 ^ (-1205)` at
  `τ = 2 ^ (-512)`).
* `kopis768_avg_vecBPrimeCollProb_le`, `kopis1024_avg_vecBPrimeCollProb_le` — matrix-only
  collision expectations (`≤ 2 ^ (-1435)` and `≤ 2 ^ (-1717)`), giving Markov bounds for
  `admissibleKopisMat` uniformly over all `vecB`, `m`, and `ct`.
* `kopis768_admissibleKeySeededSpreadA4_255`, `kopis1024_admissibleKeySeededSpreadA4_255` —
  repaired `AdmissibleKeySeededSpreadAssumptionA4` at `γ = 255` from `τ = 2 ^ (-512)` and a
  `2 ^ (-256)` sampler bound on `genSecret`.
* `kopis{768,1024}_implicit_hq{,_goodCoins}_spread_discharged_prob_le` — QROM capstones with
  `SeedAvgUnpubSpreadBound`, `PublishedKeySpreadBound`, and `badPublishedKeyProb` discharged
  to explicit `genSecret` / `genMat` XOF advantages.
* `kopis{768,1024}_unified_rom_spread_discharged` — classical-ROM capstones removing the
  unsatisfiable global `hSpread` hypothesis (see `not_fixedKeySeededSpreadAssumptionA4_of_pos`)
  via matrix clamping on `¬ admissibleKopisMat` and an explicit coupling cost.

## Quantifier and efficiency disclosures
* **Non-uniform `genSecret` distinguishers:** Because `AdmissibleKeySeededSpreadAssumptionA4`
  and `PublishedKeySpreadBound` quantify over all ciphertexts `ct` after `genSecret` is fixed,
  bridging `cbdSecretPMF` to `genSecret` invokes `samplerDistAdvantage` on a `(A, c)`-indexed
  family `kopisSpreadVecDist` (and `kopisSpreadEmbedDist` in the classical-ROM clamp), rather
  than a single fixed distinguisher. Moreover, at `γ = 255` with `εSam ≤ 2 ^ (-256)`, picking `c`
  to be the image of any colliding pair under `r ↦ compressToR10 P (matVecMul A (genSecret r))`
  (or `r ↦ vecMap (castQP P) (genSecret r)` in the clamp fallback) yields distinguishing advantage
  at least `2 / 2 ^ 256 - p_c(A) > 2 ^ (-256)` whenever `p_c(A) < 2 ^ (-256)`. Thus bounding this
  family by `2 ^ (-256)` effectively asserts **injectivity** of those deterministic maps on every
  admissible `A`, not solely PPT PRG security.
* **Inefficient `genMat` distinguishers:** `kopisBadMatDist` and `kopisBadMatMultiDist` evaluate
  the exact predicate `¬ admissibleKopisMat P τ A`, which is not PPT-computable; bridging
  uniform `A` to `genMat(rho)` via `genMatDistAdvantage` is therefore a statistical XOF
  assumption.
* **Clamped classical-ROM RHS:** `kopis{768,1024}_unified_rom_spread_discharged` evaluate
  `unifiedCapTotal` against `clampUcfg`, which equals `ucfg` everywhere except matrices failing
  `admissibleKopisMat`.
* **DFR remains external:** The discharged classical-ROM and QROM theorems stay parametric in
  `dfrExp` / `PublishedKeyDfrBound`; this module does not prove Kopis DFR.
-/

namespace Xiphos.Kopis.SpreadBridge

open Finset Xiphos Xiphos.Capstones Xiphos.Kopis Xiphos.Oracle Xiphos.QROM Xiphos.Security
open Xiphos.Spec
open scoped BigOperators ENNReal

/-! ## Section 1: Generic collision-to-spread, Markov, and uniform restriction lemmas -/

/-- Every ciphertext point mass squared is bounded by the single-message collision probability. -/
theorem pmf_map_sq_le_collProb {Pk Msg Rand Ct : Type*} [DecidableEq Ct]
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) (c : Ct) :
    (randDist.map (enc pk m) c) ^ 2 ≤ collProb randDist enc pk m := by
  rw [← coinSpreadProb_eq_collProb]
  exact ENNReal.le_tsum (f := fun c' => (randDist.map (enc pk m) c') ^ 2) c

/-- If `collProb ≤ 2 ^ (-(2 * γ))`, then the ciphertext distribution is `γ`-spread. -/
theorem isGammaSpread_of_collProb_le {Pk Msg Rand Ct : Type*} [DecidableEq Ct]
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) {γ : ℕ}
    (h : collProb randDist enc pk m ≤ ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (randDist.map (enc pk m)) γ := by
  intro c
  have hsq : (randDist.map (enc pk m) c) ^ 2 ≤ (((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹) ^ 2 := by
    refine (pmf_map_sq_le_collProb randDist enc pk m c).trans (h.trans_eq ?_)
    rw [← ENNReal.inv_pow]; congr 1
    exact_mod_cast (by rw [mul_comm, Nat.pow_mul] : 2 ^ (2 * γ) = (2 ^ γ) ^ 2)
  by_contra hlt
  push Not at hlt
  set a := ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹
  set b := randDist.map (enc pk m) c
  have ha0 : a ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have haT : a ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.two_pow_pos γ).ne')
  have hb0 : b ≠ 0 := (lt_of_le_of_lt (zero_le (a := a)) hlt).ne'
  have hbT : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ c)
  have hstrict : a ^ 2 < b ^ 2 := by
    rw [sq, sq]
    exact lt_trans (ENNReal.mul_lt_mul_left ha0 haT hlt)
      (ENNReal.mul_lt_mul_right hb0 hbT hlt)
  exact not_le_of_gt hstrict hsq

/-- Generic Markov inequality for a `PMF` in `ℝ≥0∞`:
`Pr[¬ f a ≤ τ] ≤ (∑' a, μ a * f a) / τ`. -/
theorem markov_toOuterMeasure_not_le {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞)
    {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) :
    μ.toOuterMeasure {a | ¬ f a ≤ τ} ≤ (∑' a, μ a * f a) / τ := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl hτ0) (Or.inl hτtop), PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : ¬ f a ≤ τ
  · rw [Set.indicator_of_mem ha]
    exact mul_le_mul_right (le_of_lt (lt_of_not_ge ha)) _
  · rw [Set.indicator_of_notMem ha, zero_mul]
    exact zero_le

/-- Restricting a uniform function `β → α` along an injection `f : Fin M → β` yields
`uniform (Fin M → α)`. -/
theorem uniform_comp_injective_map_eq {β α : Type*} {M : ℕ}
    [Fintype β] [DecidableEq β] [Fintype α] [Nonempty α]
    (f : Fin M → β) (hf : Function.Injective f) :
    (uniform (β → α)).map (fun g j => g (f j)) = uniform (Fin M → α) := by
  classical
  let img : Finset β := Finset.univ.image f
  let rest := {b : β // b ∉ img}
  let e : (β → α) ≃ (Fin M → α) × (rest → α) :=
    { toFun := fun g => (fun j => g (f j), fun b => g b.1)
      invFun := fun p b =>
        if h : ∃ j : Fin M, f j = b then p.1 h.choose else p.2 ⟨b, by
          intro hmem; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem; exact h ⟨j, hj⟩⟩
      left_inv := fun g => funext fun b => by
        by_cases h : ∃ j : Fin M, f j = b
        · simp [h, h.choose_spec]
        · simp [h]
      right_inv := fun ⟨p₁, p₂⟩ => Prod.ext
        (funext fun j => by
          have hex : ∃ j' : Fin M, f j' = f j := ⟨j, rfl⟩
          simp [hex, hf hex.choose_spec])
        (funext fun ⟨b, hb⟩ => by
          have hno : ¬ ∃ j : Fin M, f j = b := fun ⟨j, hj⟩ =>
            hb (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp [hno]) }
  have hcomp : (fun g : β → α => fun j => g (f j)) = Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, uniform_map_bijective e e.bijective, ← uniform_prod_eq]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (a : Fin M → α) : (uniform (rest → α)).map (fun _ => a) = PMF.pure a := by
    ext x; rw [PMF.map_apply, PMF.pure_apply]
    by_cases hx : x = a
    · subst hx; simp only [↓reduceIte]; exact (uniform (rest → α)).tsum_coe
    · simp [hx]
  simp_rw [hconst]; exact PMF.bind_pure _

/-- Because `kopisMaskMsg` is bijective in the mask, the Kopis ciphertext collision probability
does not depend on the message `m`. -/
theorem kopis_collProb_indep_msg (P : XiphosParams)
    (randDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) (pk : PkePublicKey P) (m : Poly2 P) :
    collProb randDist (pkeEncryptFromNonce P) pk m =
      collProb randDist (pkeEncryptFromNonce P) pk 0 := by
  unfold collProb
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun s₁ => congrArg (randDist s₁ * ·) ?_
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun s₂ => ?_
  have hiff : (pkeEncryptFromNonce P pk m s₁ = pkeEncryptFromNonce P pk m s₂) ↔
      (pkeEncryptFromNonce P pk 0 s₁ = pkeEncryptFromNonce P pk 0 s₂) := by
    constructor <;> intro h
    · have hb := congrArg PkeCiphertext.vecBPrime h
      have hc := congrArg PkeCiphertext.cm h
      rw [pkeEncryptFromNonce_cm_eq_kopisMaskMsg, pkeEncryptFromNonce_cm_eq_kopisMaskMsg] at hc
      have hmask := (kopis_maskMsg_bijective P m).1 hc
      cases h1 : pkeEncryptFromNonce P pk 0 s₁
      cases h2 : pkeEncryptFromNonce P pk 0 s₂
      have hb0 : (pkeEncryptFromNonce P pk 0 s₁).vecBPrime =
          (pkeEncryptFromNonce P pk 0 s₂).vecBPrime := hb
      have hc0 : (pkeEncryptFromNonce P pk 0 s₁).cm =
          (pkeEncryptFromNonce P pk 0 s₂).cm := by
        rw [pkeEncryptFromNonce_cm_eq_kopisMaskMsg, pkeEncryptFromNonce_cm_eq_kopisMaskMsg, hmask]
      rw [h1, h2] at hb0 hc0; simp only at hb0 hc0; rw [hb0, hc0]
    · have hb := congrArg PkeCiphertext.vecBPrime h
      have hc := congrArg PkeCiphertext.cm h
      rw [pkeEncryptFromNonce_cm_eq_kopisMaskMsg, pkeEncryptFromNonce_cm_eq_kopisMaskMsg] at hc
      have hmask := (kopis_maskMsg_bijective P 0).1 hc
      cases h1 : pkeEncryptFromNonce P pk m s₁
      cases h2 : pkeEncryptFromNonce P pk m s₂
      have hbm : (pkeEncryptFromNonce P pk m s₁).vecBPrime =
          (pkeEncryptFromNonce P pk m s₂).vecBPrime := hb
      have hcm : (pkeEncryptFromNonce P pk m s₁).cm =
          (pkeEncryptFromNonce P pk m s₂).cm := by
        rw [pkeEncryptFromNonce_cm_eq_kopisMaskMsg, pkeEncryptFromNonce_cm_eq_kopisMaskMsg, hmask]
      rw [h1, h2] at hbm hcm; simp only at hbm hcm; rw [hbm, hcm]
  simp [hiff]

/-- Helper turning `a * b ≤ c` in `ℝ≥0∞` into `2 ^ (-a) / 2 ^ (-b) = 2 ^ (-(a - b))`. -/
private theorem inv_pow_div_inv_pow {a b : ℕ} (hba : b ≤ a) :
    ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ / ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ = ((2 ^ (a - b) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hb0 : ((2 ^ b : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos b).ne'
  have hbtop : ((2 ^ b : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hab0 : ((2 ^ (a - b) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos (a - b)).ne'
  have habtop : ((2 ^ (a - b) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_eq_inv_mul, inv_inv]
  rw [show ((2 ^ a : ℕ) : ℝ≥0∞) = ((2 ^ b : ℕ) : ℝ≥0∞) * ((2 ^ (a - b) : ℕ) : ℝ≥0∞) by
    rw [← Nat.cast_mul, ← Nat.pow_add, Nat.add_sub_cancel' hba]]
  rw [ENNReal.mul_inv (Or.inl hb0) (Or.inl hbtop), mul_comm ((2 ^ b : ℕ) : ℝ≥0∞), mul_assoc,
    mul_comm ((2 ^ (a - b) : ℕ) : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.inv_mul_cancel hb0 hbtop, one_mul]

/-- Helper: `2 ^ (-a) + 2 ^ (-a) = 2 ^ (-(a - 1))` for `a ≥ 1`. -/
private theorem inv_pow_add_self {a : ℕ} (ha : 1 ≤ a) :
    ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ = ((2 ^ (a - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [show ((2 ^ a : ℕ) : ℝ≥0∞) = 2 * ((2 ^ (a - 1) : ℕ) : ℝ≥0∞) by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      push_cast; rfl,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Helper: for `1 ≤ a ≤ b`, `2 ^ (-a) + 2 ^ (-b) ≤ 2 ^ (-(a - 1))`. -/
private theorem inv_pow_add_inv_pow_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ (a - 1) : ℕ) : ℝ≥0∞)⁻¹ :=
  (add_le_add_right (ENNReal.inv_le_inv.mpr
    (by exact_mod_cast Nat.pow_le_pow_right (by omega) hab)) _).trans_eq (inv_pow_add_self ha)

/-- Helper: `10 ^ 6 * 2 ^ (-a) ≤ 2 ^ (-(a - 20))` for `20 ≤ a`. -/
private theorem million_mul_inv_pow_le {a : ℕ} (ha : 20 ≤ a) :
    ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ (a - 20) : ℕ) : ℝ≥0∞)⁻¹ := by
  have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 20 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num : (10 ^ 6 : ℕ) ≤ 2 ^ 20)
  calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹
      ≤ ((2 ^ 20 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ := mul_le_mul_left h10 _
    _ = ((2 ^ (a - 20) : ℕ) : ℝ≥0∞)⁻¹ := by
        have h := inv_pow_div_inv_pow (a := a) (b := 20) ha
        rw [ENNReal.div_eq_inv_mul, inv_inv] at h; exact h

/-- Helper: `2 ^ (-a) / 2 ^ (-b) = 2 ^ (-c)` when `b + c = a`, avoiding large exponent reduction. -/
private theorem inv_pow_div_inv_pow_eq {a b c : ℕ} (h : b + c = a) :
    ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ / ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ = ((2 ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
  have hc : a - b = c := by omega
  rw [← hc]
  exact inv_pow_div_inv_pow (by omega)

/-- Helper: `2 ^ (-a) + 2 ^ (-b) ≤ 2 ^ (-c)` when `c + 1 = a ≤ b`, avoiding large exponent reduction. -/
private theorem inv_pow_add_inv_pow_le_eq {a b c : ℕ} (hc : c + 1 = a) (hab : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsub : a - 1 = c := by omega
  rw [← hsub]
  exact inv_pow_add_inv_pow_le (by omega) hab

/-- Helper: `10 ^ 6 * 2 ^ (-a) ≤ 2 ^ (-c)` when `c + 20 = a`, avoiding large exponent reduction. -/
private theorem million_mul_inv_pow_le_eq {a c : ℕ} (h : c + 20 = a) :
    ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
  have hsub : a - 20 = c := by omega
  rw [← hsub]
  exact million_mul_inv_pow_le (by omega)

/-- Helper: `((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0` without reducing `2 ^ k`. -/
private theorem natCast_two_pow_ne_zero (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos k))

/-! ## Section 2: Direct `CollWeight`-based admissible-key bounds -/

/-- Admissible public-key predicate defined by unseeded `CBD` collision probability
`collProb ≤ τ`. Reuses `kopis{768,1024}_collWeight_error_bound` directly. -/
def admissibleKopisPk (P : XiphosParams) (τ : ℝ≥0∞) (pk : PkePublicKey P) : Prop :=
  collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) pk 0 ≤ τ

/-- Helper: if `pkeEncryptFromNonce P pk 0` is constant on the support of `cbdSecretPMF P`, then
`admissibleKopisPk P τ pk` fails for every `τ < 1`. -/
private theorem not_admissibleKopisPk_of_const_on_support (P : XiphosParams) {τ : ℝ≥0∞}
    (hτ : τ < 1) {pk : PkePublicKey P}
    (heq : ∀ s₁ ∈ (cbdSecretPMF P).support, ∀ s₂ ∈ (cbdSecretPMF P).support,
      pkeEncryptFromNonce P pk 0 s₁ = pkeEncryptFromNonce P pk 0 s₂) :
    ¬ admissibleKopisPk P τ pk := by
  intro h
  have h1 : collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) pk 0 = 1 := by
    unfold collProb
    rw [PMF.bind_apply]
    calc (∑' s₁, cbdSecretPMF P s₁ *
            ((cbdSecretPMF P).map fun s₂ =>
              decide (pkeEncryptFromNonce P pk 0 s₁ =
                pkeEncryptFromNonce P pk 0 s₂)) true)
        = ∑' s₁, cbdSecretPMF P s₁ := tsum_congr fun s₁ => by
            by_cases hz₁ : cbdSecretPMF P s₁ = 0
            · rw [hz₁, zero_mul]
            · rw [PMF.map_apply]
              have hinner : (∑' a, @ite ℝ≥0∞
                  (true = decide (pkeEncryptFromNonce P pk 0 s₁ = pkeEncryptFromNonce P pk 0 a))
                  (Classical.propDecidable _) (cbdSecretPMF P a) 0) = 1 := by
                have hcongr : ∀ a, @ite ℝ≥0∞
                    (true = decide (pkeEncryptFromNonce P pk 0 s₁ = pkeEncryptFromNonce P pk 0 a))
                    (Classical.propDecidable _) (cbdSecretPMF P a) 0 = cbdSecretPMF P a :=
                  fun a => by
                    by_cases hz₂ : cbdSecretPMF P a = 0
                    · simp [hz₂]
                    · simp [heq s₁ ((PMF.mem_support_iff _ _).mpr hz₁)
                        a ((PMF.mem_support_iff _ _).mpr hz₂)]
                exact (tsum_congr hcongr).trans (cbdSecretPMF P).tsum_coe
              rw [hinner, mul_one]
      _ = 1 := (cbdSecretPMF P).tsum_coe
  exact not_le_of_gt hτ (h1 ▸ h)

/-- Helper: two ciphertexts with equal `vecBPrime` and `cm` are equal, without reducing `P`. -/
private theorem pkeCiphertext_eq_of_fields {P : XiphosParams}
    {c₁ c₂ : PkeCiphertext P} (hb : c₁.vecBPrime = c₂.vecBPrime) (hc : c₁.cm = c₂.cm) :
    c₁ = c₂ := by
  cases c₁; cases c₂; cases hb; cases hc; rfl

/-- For any `τ < 1`, `admissibleKopisPk` excludes the zero key `⟨0, 0⟩`. -/
theorem not_admissibleKopisPk_zero (P : XiphosParams) {τ : ℝ≥0∞} (hτ : τ < 1) :
    ¬ admissibleKopisPk P τ ⟨0, 0⟩ :=
  not_admissibleKopisPk_of_const_on_support P hτ fun s₁ _ s₂ _ =>
    (pkeEncryptFromNonce_zero_pk_const P 0 s₁).trans
      (pkeEncryptFromNonce_zero_pk_const P 0 s₂).symm

/-- For any `τ < 1`, `admissibleKopisPk` excludes the Kopis-1024 identity-matrix key `⟨I, 0⟩`. -/
theorem kopis1024_not_admissibleKopisPk_id {τ : ℝ≥0∞} (hτ : τ < 1) :
    let idMat : MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ :=
      fun i j => if i = j then 1 else 0
    ¬ admissibleKopisPk xiphos1024Params τ ⟨idMat, 0⟩ := by
  intro idMat
  refine not_admissibleKopisPk_of_const_on_support xiphos1024Params hτ fun s₁ h₁ s₂ h₂ => ?_
  have hb₁ : compressToR10 xiphos1024Params (matVecMul idMat s₁) = fun _ => 0 :=
    kopis1024_id_mat_vecBPrime_const s₁ h₁
  have hb₂ : compressToR10 xiphos1024Params (matVecMul idMat s₂) = fun _ => 0 :=
    kopis1024_id_mat_vecBPrime_const s₂ h₂
  have hdot : ∀ s', vecDot (0 : VecR (ZMod xiphos1024Params.p)
      xiphos1024Params.n xiphos1024Params.ℓ) (vecMap (castQP xiphos1024Params) s') = 0 :=
    fun _ => by ext k; simp [vecDot]
  refine pkeCiphertext_eq_of_fields (hb₁.trans hb₂.symm) ?_
  change compressToRT xiphos1024Params
      (vecDot 0 (vecMap (castQP xiphos1024Params) s₁) - encodeMsgPoly xiphos1024Params 0) =
    compressToRT xiphos1024Params
      (vecDot 0 (vecMap (castQP xiphos1024Params) s₂) - encodeMsgPoly xiphos1024Params 0)
  rw [hdot s₁, hdot s₂]

/-- Every key satisfying `admissibleKopisPk P (2 ^ (-(2 * γ)))` is `γ`-spread under unseeded
`cbdSecretPMF P` for every message `m`. -/
theorem kopis_isGammaSpread_cbd_of_admissibleKopisPk (P : XiphosParams) {γ : ℕ}
    {pk : PkePublicKey P} (hadm : admissibleKopisPk P ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹ pk)
    (m : Poly2 P) :
    IsGammaSpread ((cbdSecretPMF P).map (pkeEncryptFromNonce P pk m)) γ :=
  isGammaSpread_of_collProb_le (cbdSecretPMF P) (pkeEncryptFromNonce P) pk m
    ((kopis_collProb_indep_msg P (cbdSecretPMF P) pk m).trans_le hadm)

/-- Markov bound on `admissibleKopisPk` directly from `kopis768_collWeight_error_bound`. -/
theorem kopis768_badKey_prob_le_of_tau {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) :
    (kopisKeyGenPMF xiphos768Params).toOuterMeasure
      {p | ¬ admissibleKopisPk xiphos768Params τ p.1} ≤
        ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ / τ := by
  have hm := markov_toOuterMeasure_not_le (kopisKeyGenPMF xiphos768Params)
    (fun p => collProb (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params) p.1 0)
    hτ0 hτtop
  refine hm.trans (ENNReal.div_le_div_right ?_ τ)
  have hcw := kopis768_collWeight_error_bound (PMF.pure 0)
  unfold collWeight at hcw
  have heq : (∑' p, kopisKeyGenPMF xiphos768Params p *
      collProb (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params) p.1 0) =
      ∑' p, kopisKeyGenPMF xiphos768Params p *
        ∑' m : Poly2 xiphos768Params, (PMF.pure 0) m *
          collProb (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params) p.1 m :=
    tsum_congr fun p => congrArg (kopisKeyGenPMF xiphos768Params p * ·) <| by
      rw [tsum_eq_single (0 : Poly2 xiphos768Params)]
      · rw [PMF.pure_apply_self, one_mul]
      · intro m hm; rw [PMF.pure_apply_of_ne _ _ hm, zero_mul]
  exact heq.trans_le hcw

/-- Markov bound on `admissibleKopisPk` directly from `kopis1024_collWeight_error_bound`. -/
theorem kopis1024_badKey_prob_le_of_tau {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) :
    (kopisKeyGenPMF xiphos1024Params).toOuterMeasure
      {p | ¬ admissibleKopisPk xiphos1024Params τ p.1} ≤
        ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ / τ := by
  have hm := markov_toOuterMeasure_not_le (kopisKeyGenPMF xiphos1024Params)
    (fun p => collProb (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params) p.1 0)
    hτ0 hτtop
  refine hm.trans (ENNReal.div_le_div_right ?_ τ)
  have hcw := kopis1024_collWeight_error_bound (PMF.pure 0)
  unfold collWeight at hcw
  have heq : (∑' p, kopisKeyGenPMF xiphos1024Params p *
      collProb (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params) p.1 0) =
      ∑' p, kopisKeyGenPMF xiphos1024Params p *
        ∑' m : Poly2 xiphos1024Params, (PMF.pure 0) m *
          collProb (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params) p.1 m :=
    tsum_congr fun p => congrArg (kopisKeyGenPMF xiphos1024Params p * ·) <| by
      rw [tsum_eq_single (0 : Poly2 xiphos1024Params)]
      · rw [PMF.pure_apply_self, one_mul]
      · intro m hm; rw [PMF.pure_apply_of_ne _ _ hm, zero_mul]
  exact heq.trans_le hcw

/-- **Kopis-768 bad-key bound at `τ = 2 ^ (-512)`:** `≤ 2 ^ (-923)`. -/
theorem kopis768_badKey_prob_le_tau512 :
    (kopisKeyGenPMF xiphos768Params).toOuterMeasure
      {p | ¬ admissibleKopisPk xiphos768Params ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ p.1} ≤
        ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ :=
  (kopis768_badKey_prob_le_of_tau
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 512))).trans_eq
    (inv_pow_div_inv_pow_eq (a := 1435) (b := 512) (c := 923) (by decide))

/-- **Kopis-1024 bad-key bound at `τ = 2 ^ (-512)`:** `≤ 2 ^ (-1205)`. -/
theorem kopis1024_badKey_prob_le_tau512 :
    (kopisKeyGenPMF xiphos1024Params).toOuterMeasure
      {p | ¬ admissibleKopisPk xiphos1024Params ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ p.1} ≤
        ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ :=
  (kopis1024_badKey_prob_le_of_tau
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 512))).trans_eq
    (inv_pow_div_inv_pow_eq (a := 1717) (b := 512) (c := 1205) (by decide))

/-! ## Section 3: Unconditional matrix-only `vecBPrimeCollProb` and single-target bounds

The private negacyclic-ideal helpers in this section are adapted verbatim from
`Xiphos.Kopis.CollWeight` (which keeps them module-private and is frozen in this wave),
generalized by `uniform_row_mul_mem_le` so both collision probability and fixed-target hit
probability share one ideal-size bound. -/

section MatrixOnly

private theorem two_dvd_choose_two_pow : ∀ m i : ℕ, 0 < i → i < 2 ^ m → 2 ∣ Nat.choose (2 ^ m) i
  | 0, _, h0, h1 => by omega
  | m + 1, i, h0, h1 => by
    rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [Nat.pow_succ, Nat.mul_two]]
    have hz : (Nat.choose (2 ^ m + 2 ^ m) i : ZMod 2) = 0 := by
      rw [Nat.add_choose_eq, Nat.cast_sum]
      refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x _
        rw [Nat.cast_mul, Nat.cast_mul, mul_comm (Nat.choose (2 ^ m) x.2 : ZMod 2)]
        exact CharTwo.add_self_eq_zero _
      · intro x hx hne hfix
        have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
        have heq : x.1 = x.2 := (congrArg Prod.fst hfix).symm
        have hdvd := two_dvd_choose_two_pow m x.1 (by omega) (by omega)
        have h0c : (Nat.choose (2 ^ m) x.1 : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
        exact hne (by rw [Nat.cast_mul, h0c, zero_mul])
      · intro x hx
        exact Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hx)
      · intro _ _; rfl
    exact (ZMod.natCast_eq_zero_iff _ 2).mp hz

private def monoPoly {R : Type*} [CommRing R] {n : ℕ} (j : ℕ) : Poly R n :=
  ⟨fun i => if i.val = j then 1 else 0⟩

private theorem monoPoly_mul_one_step {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {j : ℕ} (hj : j + 1 < n) :
    (monoPoly (R := R) (n := n) j) * (monoPoly 1) = monoPoly (j + 1) := by
  ext k; rw [Poly.mul_coeff, Finset.sum_eq_single ⟨j, by omega⟩]
  · simp only [monoPoly]
    by_cases hk : j ≤ k.val
    · rw [dite_eq_left_of_eq_true (eq_true hk)]
      by_cases hkj : k.val = j + 1
      · simp [hkj]
      · simp [show k.val - j ≠ 1 by omega, hkj]
    · rw [dite_eq_right_of_eq_false (eq_false hk)]
      simp [show n + k.val - j ≠ 1 by omega, show k.val ≠ j + 1 by omega]
  · intro i _ hi
    simp only [monoPoly, show i.val ≠ j from fun h => hi (Fin.ext h),
      ↓reduceIte, zero_mul, neg_zero, dite_eq_ite, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem monoPoly_pow {R : Type*} [CommRing R] {n : ℕ} [NeZero n] :
    ∀ j : ℕ, j < n → (monoPoly (R := R) (n := n) 1) ^ j = monoPoly j
  | 0, _ => by ext i; simp [monoPoly]
  | 1, _ => by simp
  | j + 2, h => by rw [pow_succ, monoPoly_pow (j + 1) (by omega), monoPoly_mul_one_step h]

private theorem monoPoly_pow_n {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    (monoPoly (R := R) (n := n) 1) ^ n = -1 := by
  have hn_eq : (monoPoly (R := R) (n := n) 1) ^ n =
      (monoPoly (R := R) (n := n) 1) ^ (n - 1) * monoPoly 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hn_eq, monoPoly_pow (n - 1) (by omega)]
  ext k; rw [Poly.mul_coeff, Poly.neg_coeff, Poly.one_coeff,
    Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp only [monoPoly]
    by_cases hk0 : k.val = 0
    · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hk0, ↓reduceIte, Nat.add_zero, show n - (n - 1) = 1 by omega, mul_one]
    · by_cases hkn : n - 1 ≤ k.val
      · rw [dite_eq_left_of_eq_true (eq_true hkn)]
        simp only [hk0, ↓reduceIte, show k.val - (n - 1) ≠ 1 by have := k.isLt; omega,
          mul_zero, neg_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hkn)]
        simp only [hk0, ↓reduceIte, show n + k.val - (n - 1) ≠ 1 by have := k.isLt; omega,
          mul_zero, neg_zero]
  · intro i _ hi
    simp only [monoPoly, show i.val ≠ n - 1 from fun h => hi (Fin.ext h),
      ↓reduceIte, zero_mul, neg_zero, dite_eq_ite, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

private def constPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (c : R) : Poly R n :=
  ⟨fun i => if i.val = 0 then c else 0⟩

private theorem constPoly_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (c : R) (f : Poly R n) :
    constPoly c * f = ⟨fun k => c * f.coeff k⟩ := by
  ext k; rw [Poly.mul_coeff, Finset.sum_eq_single ⟨0, k.pos⟩]
  · simp [constPoly]
  · intro i _ hi
    simp only [constPoly, show i.val ≠ 0 from fun h => hi (Fin.ext h),
      ↓reduceIte, zero_mul, neg_zero, dite_eq_ite, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem constPoly_eq_natCast {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : ℕ) :
    (constPoly (a : R) : Poly R n) = (a : Poly R n) := by
  induction a with
  | zero => ext i; simp [constPoly]
  | succ a ih =>
    ext i; simp only [Nat.cast_succ, Poly.add_coeff, ← ih, constPoly, Poly.one_coeff]
    split_ifs <;> simp

private theorem constPoly_add {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a b : R) :
    (constPoly (a + b) : Poly R n) = constPoly a + constPoly b := by
  ext i; simp only [constPoly, Poly.add_coeff]; split_ifs <;> simp

private theorem constPoly_neg {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : R) :
    (constPoly (-a) : Poly R n) = -constPoly a := by
  ext i; simp only [constPoly, Poly.neg_coeff]; split_ifs <;> simp

private theorem constPoly_mul_const {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a b : R) :
    (constPoly (a * b) : Poly R n) = constPoly a * constPoly b := by
  rw [constPoly_mul]; ext i; simp [constPoly]

private theorem isUnit_constPoly_add_nilpotent {e n : ℕ} [NeZero e] [NeZero n]
    {c : ZMod (2 ^ e)} (hc : IsUnit c) {y : Poly (ZMod (2 ^ e)) n} (hy : IsNilpotent y) :
    IsUnit (constPoly c + y) := by
  obtain ⟨u, rfl⟩ := hc
  have hcu : IsUnit (constPoly (u : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) :=
    ⟨⟨constPoly u, constPoly (↑u⁻¹),
      by rw [← constPoly_mul_const, Units.mul_inv]; ext i; simp [constPoly],
      by rw [← constPoly_mul_const, Units.inv_mul]; ext i; simp [constPoly]⟩, rfl⟩
  obtain ⟨uc, huc⟩ := hcu
  have hmul : constPoly (u : ZMod (2 ^ e)) + y =
      (uc : Poly (ZMod (2 ^ e)) n) * (1 + ((uc⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * y) := by
    rw [mul_add, mul_one, ← mul_assoc, ← huc, uc.mul_inv, one_mul]
  rw [hmul]
  have hnil : IsNilpotent (((uc⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * y) := by
    have h := (Commute.all y ((uc⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n)).isNilpotent_mul_right hy
    rwa [mul_comm] at h
  exact uc.isUnit.mul hnil.isUnit_one_add

private theorem isUnit_zmod_two_pow_of_odd {e : ℕ} {c : ZMod (2 ^ e)} (hodd : c.val % 2 = 1) :
    IsUnit c := by
  rw [(ZMod.natCast_zmod_val c).symm, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right e

private theorem isUnit_two_pow_negacyclic_of_not_even {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (u : Poly (ZMod (2 ^ e)) (2 ^ m)) (hodd : ∃ j : Fin (2 ^ m), (u.coeff j).val % 2 = 1) :
    ∃ z : Poly (ZMod (2 ^ e)) (2 ^ m), u * z = constPoly (2 : ZMod (2 ^ e)) := by
  let n := 2 ^ m
  have hn2 : 2 ≤ n := Nat.le_self_pow (by omega) 2
  have : NeZero n := ⟨Nat.ne_of_gt (by omega)⟩
  have : NeZero e := ⟨by omega⟩
  let x : Poly (ZMod (2 ^ e)) n := monoPoly 1
  let t : Poly (ZMod (2 ^ e)) n := x - 1
  have hx_eq : x = t + 1 := by simp [t]
  have htn_eq : ∃ w₀ : Poly (ZMod (2 ^ e)) n,
      IsUnit w₀ ∧ t ^ n = constPoly (2 : ZMod (2 ^ e)) * w₀ := by
    have hpow : (t + 1) ^ n = -1 := by rw [← hx_eq]; exact monoPoly_pow_n hn2
    rw [add_pow] at hpow
    have hsplit : ∑ i ∈ Finset.range (n + 1),
          t ^ i * 1 ^ (n - i) * (Nat.choose n i : Poly (ZMod (2 ^ e)) n) =
        1 + (∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) + t ^ n := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < n)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        Nat.choose_self, Nat.sub_self]
      rw [Finset.sum_congr rfl fun i _ => mul_comm (t ^ i) _]
    rw [hsplit] at hpow
    have htn : t ^ n = -constPoly (2 : ZMod (2 ^ e)) -
        ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i := by
      have h2 : (constPoly (2 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) = 1 + 1 := by
        simpa [one_add_one_eq_two] using constPoly_eq_natCast (R := ZMod (2 ^ e)) (n := n) 2
      rw [h2]
      calc t ^ n = (1 + (∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) +
              t ^ n) - (1 + ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) := by
              ring
        _ = -1 - (1 + ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) := by
              rw [hpow]
        _ = -(1 + 1) - ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i := by
              ring
    let qSum : Poly (ZMod (2 ^ e)) n :=
      ∑ i ∈ Finset.Ico 1 n, constPoly ((Nat.choose n i / 2 : ℕ) : ZMod (2 ^ e)) * t ^ (i - 1)
    have hmid2 : ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i =
        constPoly (2 : ZMod (2 ^ e)) * (t * qSum) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ⟨h1, hlt⟩ := Finset.mem_Ico.mp hi
      have hdvd : 2 ∣ Nat.choose n i := two_dvd_choose_two_pow m i h1 hlt
      have hch : (Nat.choose n i : Poly (ZMod (2 ^ e)) n) =
          constPoly (2 : ZMod (2 ^ e)) * constPoly ((Nat.choose n i / 2 : ℕ) : ZMod (2 ^ e)) := by
        rw [← constPoly_eq_natCast, ← constPoly_mul_const]; congr 1
        exact_mod_cast (by
          rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
            ← Nat.cast_mul, Nat.mul_div_cancel' hdvd] :
          (Nat.choose n i : ZMod (2 ^ e)) =
            (2 : ZMod (2 ^ e)) * ((Nat.choose n i / 2 : ℕ) : ZMod (2 ^ e)))
      rw [hch, show t ^ i = t * t ^ (i - 1) by rw [← pow_succ', Nat.sub_add_cancel h1]]; ring
    have htn2 : t ^ n =
        constPoly (2 : ZMod (2 ^ e)) * (constPoly (-1 : ZMod (2 ^ e)) + t * (-qSum)) := by
      rw [htn, hmid2, constPoly_neg,
        show constPoly (1 : ZMod (2 ^ e)) = (1 : Poly (ZMod (2 ^ e)) n) by ext i; simp [constPoly]]
      ring
    have ht_nilp : IsNilpotent t := by
      refine ⟨n * e, ?_⟩
      have h2e : (constPoly (2 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) ^ e = 0 := by
        rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
          constPoly_eq_natCast, ← Nat.cast_pow, ← constPoly_eq_natCast,
          ZMod.natCast_self (2 ^ e)]
        ext i; simp [constPoly]
      rw [pow_mul, htn2, mul_pow, h2e, zero_mul]
    refine ⟨constPoly (-1 : ZMod (2 ^ e)) + t * (-qSum),
      isUnit_constPoly_add_nilpotent (IsUnit.neg isUnit_one)
        ((Commute.all (-qSum) t).isNilpotent_mul_left ht_nilp |> fun h => by
          simpa [mul_comm] using h), htn2⟩
  obtain ⟨w₀, hw₀, htn_w₀⟩ := htn_eq
  obtain ⟨w₀u, hw₀u⟩ := hw₀
  have htwo_eq : constPoly (2 : ZMod (2 ^ e)) = t ^ n * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) := by
    rw [htn_w₀, mul_assoc, ← hw₀u, w₀u.mul_inv, mul_one]
  let c : Fin n → ZMod (2 ^ e) := fun i =>
    ∑ j : Fin n, if i.val ≤ j.val then (Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j else 0
  have hu_basis : u = ∑ i : Fin n, constPoly (c i) * t ^ i.val := by
    have hu_x : u = ∑ j : Fin n, constPoly (u.coeff j) * x ^ j.val := by
      conv_lhs =>
        rw [show u = ∑ j : Fin n, constPoly (u.coeff j) * monoPoly j.val by
          ext k; rw [Poly.sum_coeff, Finset.sum_eq_single k]
          · rw [constPoly_mul]; simp [monoPoly]
          · intro j _ hj; rw [constPoly_mul]
            simp [monoPoly, show k.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h]
      exact Finset.sum_congr rfl fun j _ => by rw [monoPoly_pow j.val j.isLt]
    rw [hu_x]
    have hstep : ∑ j : Fin n, constPoly (u.coeff j) * x ^ j.val =
        ∑ j : Fin n, ∑ i : Fin n,
          constPoly (if i.val ≤ j.val then (Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j
            else 0) * t ^ i.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx_eq, add_pow, Finset.mul_sum]
      have hrange : ∑ i ∈ Finset.range (j.val + 1),
            constPoly (u.coeff j) *
              (t ^ i * 1 ^ (j.val - i) * (Nat.choose j.val i : Poly (ZMod (2 ^ e)) n)) =
          ∑ i : Fin n, if i.val ≤ j.val then
            constPoly ((Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j) * t ^ i.val else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i, by have := Finset.mem_range.mp hi; omega⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change i ≤ j.val; have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun i hi => ⟨i.val, Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hi).2; omega), rfl⟩)
          (fun i _ => by rw [one_pow, mul_one, ← constPoly_eq_natCast, constPoly_mul_const]; ring)
      rw [hrange]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hle : i.val ≤ j.val
        · rw [ite_eq_left hle, ite_eq_left hle]
        · rw [ite_eq_right hle, ite_eq_right hle,
            show (constPoly (0 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) = 0 by
              ext r; simp [constPoly], zero_mul]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]; congr 1
    have hsum_const : ∀ s : Finset (Fin n), ∀ g : Fin n → ZMod (2 ^ e),
        ∑ j ∈ s, (constPoly (g j) : Poly (ZMod (2 ^ e)) n) = constPoly (∑ j ∈ s, g j) := by
      intro s g; induction s using Finset.induction_on with
      | empty => ext r; simp [constPoly]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, constPoly_add]
    exact hsum_const Finset.univ _
  have hnot_all_even : ∃ i : Fin n, (c i).val % 2 = 1 := by
    by_contra hall; push Not at hall
    obtain ⟨j, hj⟩ := hodd
    have hcoeff_even : (u.coeff j).val % 2 = 0 := by
      have hu2 : u = constPoly (2 : ZMod (2 ^ e)) *
          ∑ i : Fin n, constPoly (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) * t ^ i.val := by
        rw [hu_basis, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have hci_even : 2 ∣ (c i).val := by have := hall i; have := (c i).val_lt; omega
        rw [← mul_assoc, ← constPoly_mul_const]; congr 2
        exact (by
          rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
            ← Nat.cast_mul, Nat.mul_div_cancel' hci_even, ZMod.natCast_zmod_val] :
          (2 : ZMod (2 ^ e)) * (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) = c i).symm
      have hcoeff_eq : u.coeff j = ((2 : ℕ) : ZMod (2 ^ e)) *
          ((∑ i : Fin n, constPoly (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) * t ^ i.val).coeff j) := by
        have h := congrArg (fun p : Poly (ZMod (2 ^ e)) n => p.coeff j) hu2
        rwa [constPoly_mul] at h
      rw [hcoeff_eq]
      by_cases he1 : e = 1
      · subst he1; rw [show ((2 : ℕ) : ZMod (2 ^ 1)) = 0 by decide, zero_mul]; simp
      · have h2lt : 2 < 2 ^ e := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega))
        rw [ZMod.val_mul, ZMod.val_natCast_of_lt h2lt]
        exact Nat.mod_eq_zero_of_dvd
          ((Nat.dvd_mod_iff (dvd_pow_self 2 (by omega))).mpr (dvd_mul_right 2 _))
    omega
  let oddSet : Finset (Fin n) := Finset.univ.filter fun i => (c i).val % 2 = 1
  have hne : oddSet.Nonempty :=
    let ⟨i, hi⟩ := hnot_all_even; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k : Fin n := oddSet.min' hne
  have hk_odd : (c k).val % 2 = 1 := (Finset.mem_filter.mp (Finset.min'_mem oddSet hne)).2
  have hk_min : ∀ i : Fin n, i < k → (c i).val % 2 = 0 := fun i hi => by
    have hnmem : i ∉ oddSet := fun hmem => not_le_of_gt hi (Finset.min'_le oddSet i hmem)
    have := (c i).val_lt
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnmem; omega
  let low : Poly (ZMod (2 ^ e)) n :=
    ∑ i ∈ Finset.univ.filter (· < k), constPoly (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) * t ^ i.val
  let high : Poly (ZMod (2 ^ e)) n :=
    ∑ i ∈ Finset.univ.filter (k < ·), constPoly (c i) * t ^ (i.val - k.val - 1)
  have hu_factor : u = t ^ k.val * (constPoly (c k) +
      t * (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low + high)) := by
    have hsplit_u : u =
        (∑ i ∈ Finset.univ.filter (· < k), constPoly (c i) * t ^ i.val) +
          constPoly (c k) * t ^ k.val +
          (∑ i ∈ Finset.univ.filter (k < ·), constPoly (c i) * t ^ i.val) := by
      rw [hu_basis]
      have hpart : (Finset.univ : Finset (Fin n)) =
          insert k (Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_filter, true_and, true_iff]
        exact (lt_trichotomy i k).elim (Or.inr ∘ Or.inl) fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr)
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]; ring
    have hlow : (∑ i ∈ Finset.univ.filter (· < k), constPoly (c i) * t ^ i.val) =
        t ^ k.val * (t * (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low)) := by
      have hlow1 : (∑ i ∈ Finset.univ.filter (· < k), constPoly (c i) * t ^ i.val) =
          constPoly (2 : ZMod (2 ^ e)) * low := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hdvd : 2 ∣ (c i).val := Nat.dvd_of_mod_eq_zero (hk_min i (Finset.mem_filter.mp hi).2)
        rw [← mul_assoc, ← constPoly_mul_const]; congr 2
        exact (by
          rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
            ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val] :
          (2 : ZMod (2 ^ e)) * (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) = c i).symm
      rw [hlow1, htwo_eq, show t ^ n = t ^ k.val * (t * t ^ (n - k.val - 1)) by
        rw [← pow_succ', ← pow_add]; congr 1; have := k.isLt; omega]; ring
    have hhigh : (∑ i ∈ Finset.univ.filter (k < ·), constPoly (c i) * t ^ i.val) =
        t ^ k.val * (t * high) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : k.val < i.val := (Finset.mem_filter.mp hi).2
      rw [show t ^ i.val = t ^ k.val * (t * t ^ (i.val - k.val - 1)) by
        rw [← pow_succ', ← pow_add]; congr 1; omega]; ring
    rw [hsplit_u, hlow, hhigh]; ring
  have ht_nilp : IsNilpotent t := by
    refine ⟨n * e, ?_⟩
    have h2e : (constPoly (2 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) ^ e = 0 := by
      rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
        constPoly_eq_natCast, ← Nat.cast_pow, ← constPoly_eq_natCast, ZMod.natCast_self (2 ^ e)]
      ext i; simp [constPoly]
    rw [pow_mul, htn_w₀, mul_pow, h2e, zero_mul]
  obtain ⟨wu, hwu⟩ := isUnit_constPoly_add_nilpotent (isUnit_zmod_two_pow_of_odd hk_odd)
    ((Commute.all (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low + high) t).isNilpotent_mul_left ht_nilp
      |> fun h => by simpa [mul_comm] using h)
  refine ⟨((wu⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) *
    (t ^ (n - k.val) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n)), ?_⟩
  have hwu' : constPoly (c k) +
      t * (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low + high) =
      (wu : Poly (ZMod (2 ^ e)) n) := by rw [hwu]; ring
  rw [hu_factor, hwu', mul_assoc (t ^ k.val), ← mul_assoc (wu : Poly (ZMod (2 ^ e)) n),
    wu.mul_inv, one_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' k.isLt.le, ← htwo_eq]

private theorem two_pow_succ_mul_mem_ideal_of_not_dvd {m e v : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (Δ : Poly (ZMod (2 ^ e)) (2 ^ m))
    (hndvd : ∃ j : Fin (2 ^ m), ¬ (2 ^ (v + 1) ∣ (Δ.coeff j).val)) (_hv : v < e) :
    ∀ r : Poly (ZMod (2 ^ e)) (2 ^ m),
      ∃ a : Poly (ZMod (2 ^ e)) (2 ^ m),
        a * Δ = constPoly ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ e)) * r := by
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (Nat.two_pow_pos m)⟩
  let badExp : Finset ℕ := (Finset.range (v + 1)).filter fun w =>
    ∃ j : Fin (2 ^ m), ¬ (2 ^ (w + 1) ∣ (Δ.coeff j).val)
  have hne : badExp.Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self v), hndvd⟩⟩
  let v' := badExp.min' hne
  have hv'_mem := Finset.mem_filter.mp (Finset.min'_mem badExp hne)
  have hv'_le : v' ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv'_mem.1)
  have hv'_dvd : ∀ j : Fin (2 ^ m), 2 ^ v' ∣ (Δ.coeff j).val := by
    intro j
    by_cases hv0 : v' = 0
    · simp [hv0]
    · have hnmem : v' - 1 ∉ badExp := fun h =>
        not_le_of_gt (Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos)
          (Finset.min'_le badExp (v' - 1) h)
      have hall : ∀ j : Fin (2 ^ m), 2 ^ ((v' - 1) + 1) ∣ (Δ.coeff j).val := by
        by_contra h; push Not at h
        exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)] using hall j
  let u : Poly (ZMod (2 ^ e)) (2 ^ m) := ⟨fun j => (((Δ.coeff j).val / 2 ^ v' : ℕ) : ZMod (2 ^ e))⟩
  have hΔ_eq : Δ = constPoly ((2 ^ v' : ℕ) : ZMod (2 ^ e)) * u := by
    ext j; rw [constPoly_mul]; dsimp only [u]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hv'_dvd j), ZMod.natCast_zmod_val]
  have hu_odd : ∃ j : Fin (2 ^ m), (u.coeff j).val % 2 = 1 := by
    obtain ⟨j, hj⟩ := hv'_mem.2
    have hq_lt : (Δ.coeff j).val / 2 ^ v' < 2 ^ e :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Δ.coeff j).val_lt
    have hnot2 : ¬ 2 ∣ (Δ.coeff j).val / 2 ^ v' := fun ⟨q, hq⟩ => hj <| by
      rw [Nat.pow_succ]; exact ⟨q, by rw [← Nat.mul_div_cancel' (hv'_dvd j), hq, mul_assoc]⟩
    refine ⟨j, ?_⟩
    change (((Δ.coeff j).val / 2 ^ v' : ℕ) : ZMod (2 ^ e)).val % 2 = 1
    rw [ZMod.val_natCast_of_lt hq_lt]; omega
  obtain ⟨z, hz⟩ := isUnit_two_pow_negacyclic_of_not_even hm he u hu_odd
  intro r
  refine ⟨constPoly ((2 ^ (v - v') : ℕ) : ZMod (2 ^ e)) * z * r, ?_⟩
  rw [hΔ_eq, show constPoly ((2 ^ (v - v') : ℕ) : ZMod (2 ^ e)) * z * r *
      (constPoly ((2 ^ v' : ℕ) : ZMod (2 ^ e)) * u) =
      constPoly ((2 ^ (v - v') : ℕ) : ZMod (2 ^ e)) * constPoly ((2 ^ v' : ℕ) : ZMod (2 ^ e)) *
        (u * z) * r by ring,
    hz, ← constPoly_mul_const, ← constPoly_mul_const]
  congr 2; push_cast; rw [← pow_add, ← pow_succ]; congr 1; omega

private theorem card_ideal_ge_of_contains_two_pow {m e v : ℕ} (hv : v + 1 ≤ e)
    (Δ : Poly (ZMod (2 ^ e)) (2 ^ m))
    (hcontains : ∀ r : Poly (ZMod (2 ^ e)) (2 ^ m),
      ∃ a : Poly (ZMod (2 ^ e)) (2 ^ m),
        a * Δ = constPoly ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ e)) * r) :
    2 ^ ((e - (v + 1)) * 2 ^ m) ≤
      (Finset.univ.image fun a : Poly (ZMod (2 ^ e)) (2 ^ m) => a * Δ).card := by
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (Nat.two_pow_pos m)⟩
  let φ : (Fin (2 ^ m) → Fin (2 ^ (e - (v + 1)))) → Poly (ZMod (2 ^ e)) (2 ^ m) :=
    fun g => constPoly ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ e)) * ⟨fun j => ((g j).val : ZMod (2 ^ e))⟩
  have hinj : Function.Injective φ := by
    intro g₁ g₂ h; funext j
    have hc := congrArg (fun f : Poly (ZMod (2 ^ e)) (2 ^ m) => f.coeff j) h
    simp only [φ, constPoly_mul, ← Nat.cast_mul] at hc
    have hlt (x : Fin (2 ^ (e - (v + 1)))) : 2 ^ (v + 1) * x.val < 2 ^ e :=
      calc 2 ^ (v + 1) * x.val < 2 ^ (v + 1) * 2 ^ (e - (v + 1)) :=
            Nat.mul_lt_mul_of_pos_left x.isLt (Nat.two_pow_pos _)
        _ = 2 ^ e := by rw [← Nat.pow_add, Nat.add_sub_cancel' hv]
    have hv' := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (hlt (g₁ j)), ZMod.val_natCast_of_lt (hlt (g₂ j))] at hv'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hv')
  have hsub : Finset.univ.image φ ⊆
      Finset.univ.image fun a : Poly (ZMod (2 ^ e)) (2 ^ m) => a * Δ := by
    intro y hy; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha⟩ := hcontains ⟨fun j => ((g j).val : ZMod (2 ^ e))⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  calc 2 ^ ((e - (v + 1)) * 2 ^ m)
      = Fintype.card (Fin (2 ^ m) → Fin (2 ^ (e - (v + 1)))) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul]
    _ = (Finset.univ.image φ).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (Finset.univ.image fun a : Poly (ZMod (2 ^ e)) (2 ^ m) => a * Δ).card :=
          Finset.card_le_card hsub

private theorem card_preimage_mul_image_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G →+ G) (S : Finset G) :
    (Finset.univ.filter fun a : G => f a ∈ S).card * (Finset.univ.image f).card ≤
      S.card * Fintype.card G := by
  have hfiber : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun a : G => f a = y).card =
        (Finset.univ.filter fun a : G => f a = 0).card := by
    intro y hy; obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
    · intro a ha; simp [(Finset.mem_filter.mp ha).2]
    · intro _ _ _ _ h; exact sub_left_inj.mp h
    · intro b hb; exact ⟨b + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hb).2, zero_add]⟩, add_sub_cancel_right b a₀⟩
  have hker_mul : (Finset.univ.filter fun a : G => f a = 0).card * (Finset.univ.image f).card =
      Fintype.card G := by
    rw [← Finset.card_univ (α := G)]
    have hpart : ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun a : G => f a = y).card =
        (Finset.univ : Finset G).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro y₁ _ y₂ _ hne; exact Finset.disjoint_left.mpr fun a h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpre : (Finset.univ.filter fun a : G => f a ∈ S).card ≤
      S.card * (Finset.univ.filter fun a : G => f a = 0).card := by
    calc (Finset.univ.filter fun a : G => f a ∈ S).card
        = ((S ∩ Finset.univ.image f).biUnion fun y =>
            Finset.univ.filter fun a : G => f a = y).card := by
            congr 1; ext a; simp [Finset.mem_biUnion, Finset.mem_inter]
      _ ≤ ∑ y ∈ S ∩ Finset.univ.image f, (Finset.univ.filter fun a : G => f a = y).card :=
            Finset.card_biUnion_le
      _ = (S ∩ Finset.univ.image f).card * (Finset.univ.filter fun a : G => f a = 0).card := by
            rw [Finset.sum_congr rfl fun y hy => hfiber y (Finset.mem_inter.mp hy).2,
              Finset.sum_const, smul_eq_mul]
      _ ≤ S.card * (Finset.univ.filter fun a : G => f a = 0).card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)
  calc (Finset.univ.filter fun a : G => f a ∈ S).card * (Finset.univ.image f).card
      ≤ (S.card * (Finset.univ.filter fun a : G => f a = 0).card) * (Finset.univ.image f).card :=
          Nat.mul_le_mul_right _ hpre
    _ = S.card * Fintype.card G := by rw [mul_assoc, hker_mul]

private def smallDiffCoeffs (P : XiphosParams) : Finset (ZMod P.q) :=
  (Finset.range (2 ^ (P.shiftQP + 1) - 1)).image fun (k : ℕ) =>
    (((k : ℤ) - ((2 ^ P.shiftQP : ℕ) : ℤ) + 1 : ℤ) : ZMod P.q)

private theorem card_smallDiffCoeffs_le (P : XiphosParams) :
    (smallDiffCoeffs P).card ≤ 2 ^ (P.shiftQP + 1) := by
  calc (smallDiffCoeffs P).card
      ≤ (Finset.range (2 ^ (P.shiftQP + 1) - 1)).card := Finset.card_image_le
    _ = 2 ^ (P.shiftQP + 1) - 1 := Finset.card_range _
    _ ≤ 2 ^ (P.shiftQP + 1) := Nat.sub_le _ _

private theorem sub_mem_smallDiffCoeffs_of_compress_eq (P : XiphosParams) {x y : ZMod P.q}
    (h : compressToRpCoeff P x = compressToRpCoeff P y) :
    y - x ∈ smallDiffCoeffs P := by
  have hsc := congrArg (scaleUpCoeff P) h
  rw [scaleUpCoeff_compressToRpCoeff, scaleUpCoeff_compressToRpCoeff] at hsc
  have hdiff : y - x = ((compressToRpErr P x - compressToRpErr P y : ℤ) : ZMod P.q) := by
    rw [Int.cast_sub]
    have hx := eq_sub_of_add_eq hsc.symm
    calc y - x = (x + (compressToRpErr P x : ZMod P.q) - (compressToRpErr P y : ZMod P.q)) - x := by
          rw [← hx]
      _ = (compressToRpErr P x : ZMod P.q) - (compressToRpErr P y : ZMod P.q) := by ring
  have ⟨hxlo, hxhi⟩ := compressToRpErr_bounds P x
  have ⟨hylo, hyhi⟩ := compressToRpErr_bounds P y
  have hpow : (2 * P.h1 : ℤ) = ((2 ^ P.shiftQP : ℕ) : ℤ) := by
    exact_mod_cast P.two_pow_shiftQP_eq_two_mul_h1.symm
  have hpow2 : (2 ^ (P.shiftQP + 1) : ℤ) = 2 * ((2 ^ P.shiftQP : ℕ) : ℤ) := by
    exact_mod_cast (by rw [Nat.pow_succ, Nat.mul_comm] : 2 ^ (P.shiftQP + 1) = 2 * 2 ^ P.shiftQP)
  set d : ℤ := compressToRpErr P x - compressToRpErr P y
  let k : ℕ := (d + ((2 ^ P.shiftQP : ℕ) : ℤ) - 1).toNat
  have hk_cast : (k : ℤ) = d + ((2 ^ P.shiftQP : ℕ) : ℤ) - 1 := Int.toNat_of_nonneg (by linarith)
  have hk_lt : k < 2 ^ (P.shiftQP + 1) - 1 := by
    have h1 : (k : ℤ) < ((2 ^ (P.shiftQP + 1) : ℕ) : ℤ) - 1 := by
      have hp : ((2 ^ (P.shiftQP + 1) : ℕ) : ℤ) = 2 * ((2 ^ P.shiftQP : ℕ) : ℤ) := by
        exact_mod_cast hpow2
      linarith
    have hpos : 1 ≤ 2 ^ (P.shiftQP + 1) := Nat.one_le_two_pow
    exact_mod_cast (by omega : (k : ℤ) < ((2 ^ (P.shiftQP + 1) - 1 : ℕ) : ℤ))
  rw [hdiff]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, by
    rw [show (k : ℤ) - ((2 ^ P.shiftQP : ℕ) : ℤ) + 1 = d by linarith]⟩

private def smallDiffPolys (P : XiphosParams) : Finset (PolyQ P) :=
  (Fintype.piFinset fun _ : Fin P.n => smallDiffCoeffs P).image Poly.mk

private theorem card_smallDiffPolys_le (P : XiphosParams) :
    (smallDiffPolys P).card ≤ 2 ^ ((P.shiftQP + 1) * P.n) := by
  calc (smallDiffPolys P).card
      ≤ (Fintype.piFinset fun _ : Fin P.n => smallDiffCoeffs P).card := Finset.card_image_le
    _ = ∏ _ : Fin P.n, (smallDiffCoeffs P).card := Fintype.card_piFinset _
    _ = (smallDiffCoeffs P).card ^ P.n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (2 ^ (P.shiftQP + 1)) ^ P.n := Nat.pow_le_pow_left (card_smallDiffCoeffs_le P) _
    _ = 2 ^ ((P.shiftQP + 1) * P.n) := (Nat.pow_mul 2 _ _).symm

private theorem sub_mem_smallDiffPolys_of_compress_eq (P : XiphosParams) {f g : PolyQ P}
    (h : compressToRpPoly P f = compressToRpPoly P g) :
    g - f ∈ smallDiffPolys P :=
  Finset.mem_image.mpr ⟨(g - f).coeff, Fintype.mem_piFinset.mpr fun k =>
    sub_mem_smallDiffCoeffs_of_compress_eq P (congrArg (fun p => p.coeff k) h), rfl⟩

private theorem card_ideal_ge_of_not_dvd_eq {n q m e v : ℕ} [NeZero q]
    (hm : 1 ≤ m) (he : 1 ≤ e) (hv : v < e) (hn : n = 2 ^ m) (hq : q = 2 ^ e)
    (Δ : Poly (ZMod q) n) (hndvd : ∃ k : Fin n, ¬ (2 ^ (v + 1) ∣ (Δ.coeff k).val)) :
    2 ^ ((e - (v + 1)) * n) ≤ (Finset.univ.image fun a : Poly (ZMod q) n => a * Δ).card := by
  subst hn; subst hq
  exact card_ideal_ge_of_contains_two_pow (by omega) Δ
    (two_pow_succ_mul_mem_ideal_of_not_dvd hm he Δ hndvd hv)

/-- Shared single-coordinate bound: for any `Δ` not divisible by `2 ^ (v + 1)` and any target
set `S` of size at most `2 ^ ((shiftQP + 1) * n)`, a uniform `a ∈ R_q` satisfies
`a * Δ ∈ S` with probability at most `2 ^ (-(logP - v - 2) * n)`. -/
private theorem uniform_mul_mem_finset_le (P : XiphosParams) {m v : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    (Δ : PolyQ P) (hndvd : ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ (Δ.coeff k).val))
    (S : Finset (PolyQ P)) (hcard_S : S.card ≤ 2 ^ ((P.shiftQP + 1) * P.n)) :
    ((uniform (PolyQ P)).map fun a => decide (a * Δ ∈ S)) true ≤
      ((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hv_lt_q : v < P.logQ := by have := P.hlogP_lt_logQ; omega
  have hcard_ideal : 2 ^ ((P.logQ - (v + 1)) * P.n) ≤
      (Finset.univ.image fun a : PolyQ P => a * Δ).card :=
    card_ideal_ge_of_not_dvd_eq hm (by omega) hv_lt_q hn rfl Δ hndvd
  let mulΔ : PolyQ P →+ PolyQ P := AddMonoidHom.mk' (fun a => a * Δ) (fun a b => add_mul a b Δ)
  have hcnt_mul := card_preimage_mul_image_le mulΔ S
  have hpow_rel : 2 ^ ((P.shiftQP + 1) * P.n) * 2 ^ ((P.logP - v - 2) * P.n) ≤
      2 ^ ((P.logQ - (v + 1)) * P.n) := by
    rw [← Nat.pow_add, ← Nat.add_mul]
    refine Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right P.n ?_)
    have hplt := P.hlogP_lt_logQ; unfold XiphosParams.shiftQP; omega
  have hnat_bound :
      (Finset.univ.filter fun a : PolyQ P => a * Δ ∈ S).card *
        2 ^ ((P.logP - v - 2) * P.n) ≤ Fintype.card (PolyQ P) := by
    have h1 : (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
        2 ^ ((P.logQ - (v + 1)) * P.n) ≤ 2 ^ ((P.shiftQP + 1) * P.n) * Fintype.card (PolyQ P) :=
      calc _ ≤ (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
              (Finset.univ.image mulΔ).card := Nat.mul_le_mul_left _ hcard_ideal
        _ ≤ S.card * Fintype.card (PolyQ P) := hcnt_mul
        _ ≤ _ := Nat.mul_le_mul_right _ hcard_S
    have h2 : (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
        2 ^ ((P.logP - v - 2) * P.n) * 2 ^ ((P.shiftQP + 1) * P.n) ≤
        Fintype.card (PolyQ P) * 2 ^ ((P.shiftQP + 1) * P.n) :=
      calc _ = (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
                (2 ^ ((P.shiftQP + 1) * P.n) * 2 ^ ((P.logP - v - 2) * P.n)) := by ring
        _ ≤ (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
              2 ^ ((P.logQ - (v + 1)) * P.n) := Nat.mul_le_mul_left _ hpow_rel
        _ ≤ 2 ^ ((P.shiftQP + 1) * P.n) * Fintype.card (PolyQ P) := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos _)
  rw [PMF.map_apply, tsum_fintype]
  have hsum_eq :
      ∑ a : PolyQ P, (if true = decide (a * Δ ∈ S) then uniform (PolyQ P) a else 0) =
      ∑ _a ∈ Finset.univ.filter (fun a : PolyQ P => a * Δ ∈ S),
        (Fintype.card (PolyQ P) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : a * Δ ∈ S <;> simp [h, uniform_apply]
  refine ((Finset.sum_congr rfl fun _ _ => by convert rfl).trans hsum_eq).trans_le ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul
      (Or.inl (by exact_mod_cast Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le
      (Or.inl (by exact_mod_cast (Nat.two_pow_pos _).ne')) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hnat_bound

/-- Lift a predicate over `ℓ` independent uniform matrix rows to a product bound. -/
private theorem uniform_mat_rows_all_le (P : XiphosParams)
    (goodRow : VecR (ZMod P.q) P.n P.ℓ → Prop) [DecidablePred goodRow] {pRow : ℝ≥0∞}
    (hrow : ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row => decide (goodRow row)) true ≤ pRow) :
    ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
      decide (∀ i : Fin P.ℓ, goodRow (A i))) true ≤ pRow ^ P.ℓ := by
  have hprod : ∀ k : ℕ,
      ((uniform (Fin k → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
        decide (∀ i : Fin k, goodRow (rows i))) true ≤ pRow ^ k := by
    intro k; induction k with
    | zero => simp only [pow_zero]; exact PMF.coe_le_one _ true
    | succ k ih =>
      have heq : ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
          decide (∀ i : Fin (k + 1), goodRow (rows i))) true =
          ((uniform (Fin k → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
            decide (∀ i : Fin k, goodRow (rows i))) true *
          ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row => decide (goodRow row)) true := by
        have hsplit := congrArg (fun μ => (μ.map fun p =>
          decide ((∀ i : Fin k, goodRow (p.1 i)) ∧ goodRow p.2)) true)
          (uniform_fin_succ_split (M := k) (α := VecR (ZMod P.q) P.n P.ℓ))
        simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at hsplit
        have hiff : ∀ rows : Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ,
            (∀ i : Fin (k + 1), goodRow (rows i)) ↔
              (∀ i : Fin k, goodRow (Fin.init rows i)) ∧ goodRow (rows (Fin.last k)) :=
          fun rows => ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last k)⟩,
            fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i⟩
        rw [show ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
              decide (∀ i : Fin (k + 1), goodRow (rows i))) true =
            ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
              decide ((∀ i : Fin k, goodRow (Fin.init rows i)) ∧ goodRow (rows (Fin.last k)))) true
          by congr 1; exact congrArg _ (funext fun rows => by simp [hiff rows]), hsplit,
          PMF.bind_apply, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun rows => by
          by_cases hr : ∀ i : Fin k, goodRow (rows i) <;> simp [hr, PMF.map_apply]
      rw [heq, pow_succ]; exact mul_le_mul' ih hrow
  exact hprod P.ℓ

private theorem uniform_mat_compress_coll_le (P : XiphosParams) {m v : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    {u₁ u₂ : VecR (ZMod P.q) P.n P.ℓ} (j : Fin P.ℓ)
    (hndvd : ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ ((u₁ j - u₂ j).coeff k).val)) :
    ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
      decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
  let Δ := u₁ j - u₂ j
  have hrow : ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
      decide (compressToRpPoly P (vecDot row u₁) = compressToRpPoly P (vecDot row u₂))) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [show ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
        decide (compressToRpPoly P (vecDot row u₁) = compressToRpPoly P (vecDot row u₂))) =
        ((uniform (VecR (ZMod P.q) P.n P.ℓ)).bind fun row₀ =>
          (uniform (PolyQ P)).map fun a =>
            decide (compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
              compressToRpPoly P (vecDot (Function.update row₀ j a) u₂))) by
      conv_lhs => rw [← uniform_update_eq (α := PolyQ P) j]
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]]
    refine pmf_bind_true_le _ _ _ fun row₀ _ => ?_
    let off : PolyQ P := ∑ k ∈ Finset.univ.erase j, row₀ k * (u₁ k - u₂ k)
    let S : Finset (PolyQ P) := (smallDiffPolys P).image fun s => s - off
    refine (?_ : _ ≤ ((uniform (PolyQ P)).map fun a => decide (a * Δ ∈ S)) true).trans
      (uniform_mul_mem_finset_le P hm hn hv Δ hndvd S
        (Finset.card_image_le.trans (card_smallDiffPolys_le P)))
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases heq : compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
        compressToRpPoly P (vecDot (Function.update row₀ j a) u₂)
    · have hsmall := sub_mem_smallDiffPolys_of_compress_eq P heq.symm
      have hdot : vecDot (Function.update row₀ j a) u₁ - vecDot (Function.update row₀ j a) u₂ =
          a * Δ + off := by
        rw [← vecDot_sub_right]; unfold vecDot
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl
      rw [hdot] at hsmall
      have hmem : a * Δ ∈ S := Finset.mem_image.mpr ⟨a * Δ + off, hsmall, by abel⟩
      simp [heq, hmem]
    · simp [heq]
  have hiff : ∀ A : MatR (ZMod P.q) P.n P.ℓ,
      (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂)) ↔
        ∀ i : Fin P.ℓ, compressToRpPoly P (vecDot (A i) u₁) = compressToRpPoly P (vecDot (A i) u₂) :=
    fun A => ⟨fun h i => congrArg (fun v => v i) h, fun h => funext h⟩
  rw [show ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
        decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true =
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
        decide (∀ i : Fin P.ℓ,
          compressToRpPoly P (vecDot (A i) u₁) = compressToRpPoly P (vecDot (A i) u₂))) true
    by congr 1; exact congrArg _ (funext fun A => by simp [hiff A])]
  refine (uniform_mat_rows_all_le P _ hrow).trans_eq ?_
  rw [← ENNReal.inv_pow]; congr 1; norm_cast; exact (Nat.pow_mul 2 _ _).symm

/-- `compressToRpCoeff` is a left inverse of `scaleUpCoeff` (since `h1 < 2 ^ shiftQP`). -/
private theorem compressToRpCoeff_scaleUpCoeff (P : XiphosParams) (y : ZMod P.p) :
    compressToRpCoeff P (scaleUpCoeff P y) = y := by
  unfold compressToRpCoeff scaleUpCoeff
  have hSpos : 0 < 2 ^ P.shiftQP := Nat.two_pow_pos P.shiftQP
  have hh1_lt : P.h1 < 2 ^ P.shiftQP := by
    have := P.two_pow_shiftQP_eq_two_mul_h1; have := Nat.two_pow_pos P.shiftQP; omega
  have hlt : 2 ^ P.shiftQP * y.val + P.h1 < P.q := by
    rw [P.q_eq_shift_mul_p]
    have hy := y.val_lt
    calc 2 ^ P.shiftQP * y.val + P.h1 < 2 ^ P.shiftQP * y.val + 2 ^ P.shiftQP := by omega
      _ = 2 ^ P.shiftQP * (y.val + 1) := by ring
      _ ≤ 2 ^ P.shiftQP * P.p := Nat.mul_le_mul_left _ (by omega)
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt hlt, Nat.mul_add_div hSpos,
    Nat.div_eq_of_lt hh1_lt, Nat.add_zero, ZMod.natCast_zmod_val]

private theorem uniform_mat_compress_target_le (P : XiphosParams) {m v : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    {u : VecR (ZMod P.q) P.n P.ℓ} (j : Fin P.ℓ)
    (hndvd : ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ ((u j).coeff k).val))
    (target : VecR (ZMod P.p) P.n P.ℓ) :
    ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
      decide (compressToR10 P (matVecMul A u) = target)) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
  let Δ := u j
  have hrow : ∀ i : Fin P.ℓ, ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
      decide (compressToRpPoly P (vecDot row u) = target i)) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹ := fun i => by
    let x₀ : PolyQ P := scaleUpPoly P (target i)
    have hx₀ : compressToRpPoly P x₀ = target i := by
      ext k; exact compressToRpCoeff_scaleUpCoeff P ((target i).coeff k)
    rw [show ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
        decide (compressToRpPoly P (vecDot row u) = target i)) =
        ((uniform (VecR (ZMod P.q) P.n P.ℓ)).bind fun row₀ =>
          (uniform (PolyQ P)).map fun a =>
            decide (compressToRpPoly P (vecDot (Function.update row₀ j a) u) = target i)) by
      conv_lhs => rw [← uniform_update_eq (α := PolyQ P) j]
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]]
    refine pmf_bind_true_le _ _ _ fun row₀ _ => ?_
    let off : PolyQ P := (∑ k ∈ Finset.univ.erase j, row₀ k * u k) - x₀
    let S : Finset (PolyQ P) := (smallDiffPolys P).image fun s => s - off
    refine (?_ : _ ≤ ((uniform (PolyQ P)).map fun a => decide (a * Δ ∈ S)) true).trans
      (uniform_mul_mem_finset_le P hm hn hv Δ hndvd S
        (Finset.card_image_le.trans (card_smallDiffPolys_le P)))
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases heq : compressToRpPoly P (vecDot (Function.update row₀ j a) u) = target i
    · have hsmall := sub_mem_smallDiffPolys_of_compress_eq P (hx₀.trans heq.symm)
      have hdot : vecDot (Function.update row₀ j a) u - x₀ = a * Δ + off := by
        unfold vecDot
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        dsimp only [off, Δ]
        have hrest : ∑ k ∈ Finset.univ.erase j, Function.update row₀ j a k * u k =
            ∑ k ∈ Finset.univ.erase j, row₀ k * u k :=
          Finset.sum_congr rfl fun k hk => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest]; abel
      rw [hdot] at hsmall
      have hmem : a * Δ ∈ S := Finset.mem_image.mpr ⟨a * Δ + off, hsmall, by abel⟩
      simp [heq, hmem]
    · simp [heq]
  have hprod : ∀ k : ℕ, (hk : k ≤ P.ℓ) →
      ((uniform (Fin k → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
        decide (∀ i : Fin k, compressToRpPoly P (vecDot (rows i) u) =
          target ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) true ≤
        (((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹) ^ k := by
    intro k hk; induction k with
    | zero => simp only [pow_zero]; exact PMF.coe_le_one _ true
    | succ k ih =>
      have heq : ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
          decide (∀ i : Fin (k + 1), compressToRpPoly P (vecDot (rows i) u) =
            target ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) true =
          ((uniform (Fin k → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
            decide (∀ i : Fin k, compressToRpPoly P (vecDot (rows i) u) =
              target ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)) true *
          ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
            decide (compressToRpPoly P (vecDot row u) = target ⟨k, hk⟩)) true := by
        have hsplit := congrArg (fun μ => (μ.map fun p =>
          decide ((∀ i : Fin k, compressToRpPoly P (vecDot (p.1 i) u) =
              target ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ∧
            compressToRpPoly P (vecDot p.2 u) = target ⟨k, hk⟩)) true)
          (uniform_fin_succ_split (M := k) (α := VecR (ZMod P.q) P.n P.ℓ))
        simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at hsplit
        have hiff : ∀ rows : Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ,
            (∀ i : Fin (k + 1), compressToRpPoly P (vecDot (rows i) u) =
              target ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ↔
              (∀ i : Fin k, compressToRpPoly P (vecDot (Fin.init rows i) u) =
                target ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ∧
              compressToRpPoly P (vecDot (rows (Fin.last k)) u) = target ⟨k, hk⟩ :=
          fun rows => ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last k)⟩,
            fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i⟩
        rw [show ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
              decide (∀ i : Fin (k + 1), compressToRpPoly P (vecDot (rows i) u) =
                target ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) true =
            ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
              decide ((∀ i : Fin k, compressToRpPoly P (vecDot (Fin.init rows i) u) =
                target ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) ∧
                compressToRpPoly P (vecDot (rows (Fin.last k)) u) = target ⟨k, hk⟩)) true
          by congr 1; exact congrArg _ (funext fun rows => by simp [hiff rows]), hsplit,
          PMF.bind_apply, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun rows => by
          by_cases hr : ∀ i : Fin k, compressToRpPoly P (vecDot (rows i) u) =
              target ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ <;>
            simp [hr, PMF.map_apply]
      rw [heq, pow_succ]
      exact mul_le_mul' (ih (Nat.le_of_succ_le hk)) (hrow ⟨k, hk⟩)
  have hiff : ∀ A : MatR (ZMod P.q) P.n P.ℓ,
      (compressToR10 P (matVecMul A u) = target) ↔
        ∀ i : Fin P.ℓ, compressToRpPoly P (vecDot (A i) u) = target i :=
    fun A => ⟨fun h i => congrArg (fun v => v i) h, fun h => funext h⟩
  rw [show ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
        decide (compressToR10 P (matVecMul A u) = target)) true =
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
        decide (∀ i : Fin P.ℓ, compressToRpPoly P (vecDot (A i) u) = target ⟨i.val, i.isLt⟩)) true
    by congr 1; exact congrArg _ (funext fun A => by simp [hiff A])]
  refine (hprod P.ℓ le_rfl).trans_eq ?_
  rw [← ENNReal.inv_pow]; congr 1; norm_cast; exact (Nat.pow_mul 2 _ _).symm

private theorem exists_not_dvd_sub_of_mem_cbdSecret_support (P : XiphosParams) {v : ℕ}
    (hvq : v + 1 ≤ P.logQ) (_hμq : P.μ < P.q) (hμv : P.μ < 2 ^ (v + 1))
    {u₁ u₂ : VecR (ZMod P.q) P.n P.ℓ}
    (h₁ : u₁ ∈ (cbdSecretPMF P).support) (h₂ : u₂ ∈ (cbdSecretPMF P).support)
    (hne : u₁ ≠ u₂) :
    ∃ j : Fin P.ℓ, ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ ((u₁ j - u₂ j).coeff k).val) := by
  unfold cbdSecretPMF at h₁ h₂
  obtain ⟨w₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
  obtain ⟨w₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
  have hwne : w₁ ≠ w₂ := fun heq => hne (congrArg _ heq)
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin (P.ℓ * P.n), w₁ idx ≠ w₂ idx := by
    by_contra h; push Not at h; exact hwne (funext h)
  let j : Fin P.ℓ := ⟨idx.val / P.n, (Nat.div_lt_iff_lt_mul P.hn).mpr idx.isLt⟩
  let k : Fin P.n := ⟨idx.val % P.n, Nat.mod_lt _ P.hn⟩
  have heq_idx : (⟨j.val * P.n + k.val, by
      have hj := j.isLt; have hk := k.isLt
      calc j.val * P.n + k.val < (j.val + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hj⟩ : Fin (P.ℓ * P.n)) = idx :=
    Fin.ext (by dsimp [j, k]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val P.n)
  refine ⟨j, k, ?_⟩
  set a := (w₁ idx).val; set b := (w₂ idx).val
  have ha : a ≤ P.μ := Nat.lt_succ_iff.mp (w₁ idx).isLt
  have hb : b ≤ P.μ := Nat.lt_succ_iff.mp (w₂ idx).isLt
  have hab : a ≠ b := fun h => hidx (Fin.ext h)
  have hval_eq : ((cbdFlatToSecretVec P w₁ j - cbdFlatToSecretVec P w₂ j).coeff k).val =
      if b ≤ a then a - b else P.q - (b - a) := by
    simp only [Poly.sub_coeff, cbdFlatToSecretVec, heq_idx, cbdCoeffQ, cbdVal]
    change ((((a : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q) -
      (((b : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q)).val = _
    rw [show ((((a : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q) -
        (((b : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q)) =
      (((a : ℤ) - (b : ℤ) : ℤ) : ZMod P.q) by push_cast; ring]
    split_ifs with hle
    · rw [show (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) by omega, Int.cast_natCast,
        ZMod.val_natCast_of_lt (by omega)]
    · rw [show (a : ℤ) - (b : ℤ) = ((P.q - (b - a) : ℕ) : ℤ) - (P.q : ℤ) by omega,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
        ZMod.val_natCast_of_lt (by omega)]
  rw [hval_eq]
  split_ifs with hle
  · intro hdvd; have := Nat.le_of_dvd (by omega : 0 < a - b) hdvd; omega
  · intro hdvd
    have hsub_dvd : 2 ^ (v + 1) ∣ b - a := by
      rw [show b - a = P.q - (P.q - (b - a)) by omega]
      exact Nat.dvd_sub (Nat.pow_dvd_pow 2 hvq) hdvd
    have := Nat.le_of_dvd (by omega : 0 < b - a) hsub_dvd; omega

/-- Collision probability of `compressToR10(A * s')` over unseeded `s' ← cbdSecretPMF P`,
depending solely on the matrix `A`. -/
noncomputable def vecBPrimeCollProb (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) : ℝ≥0∞ :=
  ((cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
    decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true

/-- Matrix-only admissible predicate: `vecBPrimeCollProb P A ≤ τ`. -/
def admissibleKopisMat (P : XiphosParams) (τ : ℝ≥0∞)
    (A : MatR (ZMod P.q) P.n P.ℓ) : Prop :=
  vecBPrimeCollProb P A ≤ τ

/-- `vecBPrimeCollProb` bounds `collProb` for every `vecB` and every message `m`. -/
theorem collProb_le_vecBPrimeCollProb (P : XiphosParams) (pk : PkePublicKey P) (m : Poly2 P) :
    collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) pk m ≤ vecBPrimeCollProb P pk.matA := by
  unfold collProb vecBPrimeCollProb
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun u₁ => mul_le_mul_right ?_ _
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun u₂ => ?_
  by_cases h : pkeEncryptFromNonce P pk m u₁ = pkeEncryptFromNonce P pk m u₂
  · have hbp : compressToR10 P (matVecMul pk.matA u₁) = compressToR10 P (matVecMul pk.matA u₂) :=
      congrArg PkeCiphertext.vecBPrime h
    simp only [h, hbp, decide_true, ↓reduceIte, le_rfl]
  · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- `admissibleKopisMat` implies `admissibleKopisPk` for every `vecB`. -/
theorem admissibleKopisMat_imp_admissibleKopisPk (P : XiphosParams) {τ : ℝ≥0∞}
    {pk : PkePublicKey P} (h : admissibleKopisMat P τ pk.matA) :
    admissibleKopisPk P τ pk :=
  (collProb_le_vecBPrimeCollProb P pk 0).trans h

/-- For any `τ < 1`, `admissibleKopisMat` excludes the zero matrix. -/
theorem not_admissibleKopisMat_zero (P : XiphosParams) {τ : ℝ≥0∞} (hτ : τ < 1) :
    ¬ admissibleKopisMat P τ 0 := fun h =>
  not_admissibleKopisPk_zero P hτ (admissibleKopisMat_imp_admissibleKopisPk P h)

/-- For any `τ < 1`, `admissibleKopisMat` excludes the Kopis-1024 identity matrix. -/
theorem kopis1024_not_admissibleKopisMat_id {τ : ℝ≥0∞} (hτ : τ < 1) :
    let idMat : MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ :=
      fun i j => if i = j then 1 else 0
    ¬ admissibleKopisMat xiphos1024Params τ idMat := fun h =>
  kopis1024_not_admissibleKopisPk_id hτ (admissibleKopisMat_imp_admissibleKopisPk _ h)

/-- Point-mass square bound: `Pr_{s' ← CBD}[compressToR10(A * s') = c] ^ 2 ≤ vecBPrimeCollProb P A`. -/
theorem compressToR10_cbd_sq_le_vecBPrimeCollProb (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (c : VecR (ZMod P.p) P.n P.ℓ) :
    (((cbdSecretPMF P).map fun s' => compressToR10 P (matVecMul A s')) c) ^ 2 ≤
      vecBPrimeCollProb P A :=
  pmf_map_sq_le_collProb (cbdSecretPMF P)
    (fun A' (_ : Unit) s' => compressToR10 P (matVecMul A' s')) A () c

/-- For any `A` satisfying `admissibleKopisMat P (2 ^ (-(2 * γ))) A`, unseeded `CBD` encryption
is `γ`-spread uniformly over all `vecB` and `m`. -/
theorem kopis_isGammaSpread_cbd_of_admissibleKopisMat (P : XiphosParams) {γ : ℕ}
    {A : MatR (ZMod P.q) P.n P.ℓ}
    (hadm : admissibleKopisMat P ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹ A)
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) :
    IsGammaSpread ((cbdSecretPMF P).map (pkeEncryptFromNonce P ⟨A, vecB⟩ m)) γ :=
  isGammaSpread_of_collProb_le (cbdSecretPMF P) (pkeEncryptFromNonce P) ⟨A, vecB⟩ m
    ((collProb_le_vecBPrimeCollProb P ⟨A, vecB⟩ m).trans hadm)

/-- Point-mass version of `kopis_isGammaSpread_cbd_of_admissibleKopisMat` for `vecBPrime`. -/
theorem kopis_vecBPrime_cbd_le_of_admissibleKopisMat (P : XiphosParams) {γ : ℕ}
    {A : MatR (ZMod P.q) P.n P.ℓ}
    (hadm : admissibleKopisMat P ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹ A)
    (c : VecR (ZMod P.p) P.n P.ℓ) :
    ((cbdSecretPMF P).map fun s' => compressToR10 P (matVecMul A s')) c ≤
      ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ :=
  isGammaSpread_of_collProb_le (cbdSecretPMF P)
    (fun A' (_ : Unit) s' => compressToR10 P (matVecMul A' s')) A () hadm c

/-- **Unconditional matrix-only collision expectation bound.** Over a uniform matrix
`A ← U(R_q^{ℓ×ℓ})`, `𝔼_A[vecBPrimeCollProb P A] ≤ 2 ^ (-k) + 2 ^ (-(logP - v - 2) * n * ℓ)`. -/
theorem kopis_avg_vecBPrimeCollProb_le (P : XiphosParams) {m v k : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    (hμq : P.μ < P.q) (hμv : P.μ < 2 ^ (v + 1))
    (hmin : ∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) :
    ∑' A : MatR (ZMod P.q) P.n P.ℓ,
      uniform (MatR (ZMod P.q) P.n P.ℓ) A * vecBPrimeCollProb P A ≤
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
  have heq : ∑' A : MatR (ZMod P.q) P.n P.ℓ,
      uniform (MatR (ZMod P.q) P.n P.ℓ) A * vecBPrimeCollProb P A =
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
        (cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true :=
    (PMF.bind_apply _ _ true).symm
  rw [heq, PMF.bind_comm]
  refine pmf_bind_true_le _ _ _ fun u₁ hu₁ => ?_
  have hcomm :
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
        (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) =
      ((cbdSecretPMF P).bind fun u₂ =>
        (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) := by
    ext b; simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm.trans (tsum_congr fun u₂ => tsum_congr fun A => by
      split_ifs <;> simp [mul_comm])
  rw [hcomm, PMF.bind_apply]
  calc ∑' u₂, cbdSecretPMF P u₂ *
          ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
            decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true
      ≤ ∑' u₂, cbdSecretPMF P u₂ *
          (if u₁ = u₂ then (1 : ℝ≥0∞) else ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) :=
        ENNReal.tsum_le_tsum fun u₂ => by
          by_cases hz : cbdSecretPMF P u₂ = 0
          · simp [hz]
          · refine mul_le_mul_right ?_ _
            by_cases heq' : u₁ = u₂
            · subst heq'; rw [ite_eq_left rfl]; exact PMF.coe_le_one _ true
            · rw [ite_eq_right heq']
              obtain ⟨j, hj⟩ := exists_not_dvd_sub_of_mem_cbdSecret_support P
                (by have := P.hlogP_lt_logQ; omega) hμq hμv hu₁ ((PMF.mem_support_iff _ _).mpr hz) heq'
              exact uniform_mat_compress_coll_le P hm hn hv j hj
    _ ≤ ∑' u₂, ((if u₁ = u₂ then cbdSecretPMF P u₁ else 0) +
          cbdSecretPMF P u₂ * ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) :=
        ENNReal.tsum_le_tsum fun u₂ => by by_cases heq' : u₁ = u₂ <;> simp [heq']
    _ = cbdSecretPMF P u₁ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.tsum_add, tsum_eq_single u₁ (fun u₂ hu₂ => by simp [Ne.symm hu₂]),
          ite_eq_left rfl, ENNReal.tsum_mul_right, (cbdSecretPMF P).tsum_coe, one_mul]
    _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ :=
        add_le_add_left (hmin u₁) _

/-- **Kopis-768 unconditional matrix-only collision expectation (`≤ 2 ^ (-1435)`).** -/
theorem kopis768_avg_vecBPrimeCollProb_le :
    ∑' A : MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ,
      uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ) A *
        vecBPrimeCollProb xiphos768Params A ≤
      ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kopis_avg_vecBPrimeCollProb_le xiphos768Params (m := 8) (v := 3) (k := 1436)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kopis768_ephemeral_min_entropy_error_bound.2.2
  rw [show (xiphos768Params.logP - 3 - 2) * xiphos768Params.n * xiphos768Params.ℓ = 3840 from rfl] at h
  exact h.trans (inv_pow_add_inv_pow_le_eq (a := 1436) (b := 3840) (c := 1435) (by decide) (by decide))

/-- **Kopis-1024 unconditional matrix-only collision expectation (`≤ 2 ^ (-1717)`).** -/
theorem kopis1024_avg_vecBPrimeCollProb_le :
    ∑' A : MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ,
      uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ) A *
        vecBPrimeCollProb xiphos1024Params A ≤
      ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kopis_avg_vecBPrimeCollProb_le xiphos1024Params (m := 8) (v := 2) (k := 1718)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kopis1024_ephemeral_min_entropy_error_bound.2.2
  rw [show (xiphos1024Params.logP - 2 - 2) * xiphos1024Params.n * xiphos1024Params.ℓ = 6144 from rfl] at h
  exact h.trans (inv_pow_add_inv_pow_le_eq (a := 1718) (b := 6144) (c := 1717) (by decide) (by decide))

/-- Markov bound on `admissibleKopisMat` for Kopis-768: `Pr_A[¬ adm τ A] ≤ 2 ^ (-1435) / τ`. -/
theorem kopis768_badMat_prob_le_of_tau {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) :
    (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤
        ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ / τ :=
  (markov_toOuterMeasure_not_le _ (vecBPrimeCollProb xiphos768Params) hτ0 hτtop).trans
    (ENNReal.div_le_div_right kopis768_avg_vecBPrimeCollProb_le τ)

/-- Markov bound on `admissibleKopisMat` for Kopis-1024: `Pr_A[¬ adm τ A] ≤ 2 ^ (-1717) / τ`. -/
theorem kopis1024_badMat_prob_le_of_tau {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ⊤) :
    (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤
        ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ / τ :=
  (markov_toOuterMeasure_not_le _ (vecBPrimeCollProb xiphos1024Params) hτ0 hτtop).trans
    (ENNReal.div_le_div_right kopis1024_avg_vecBPrimeCollProb_le τ)

/-- **Kopis-768 bad-matrix bound at `τ = 2 ^ (-512)`:** `≤ 2 ^ (-923)`. -/
theorem kopis768_badMat_prob_le_tau512 :
    (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ A} ≤
        ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ :=
  (kopis768_badMat_prob_le_of_tau
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 512))).trans_eq
    (inv_pow_div_inv_pow_eq (a := 1435) (b := 512) (c := 923) (by decide))

/-- **Kopis-1024 bad-matrix bound at `τ = 2 ^ (-512)`:** `≤ 2 ^ (-1205)`. -/
theorem kopis1024_badMat_prob_le_tau512 :
    (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ A} ≤
        ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ :=
  (kopis1024_badMat_prob_le_of_tau
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 512))).trans_eq
    (inv_pow_div_inv_pow_eq (a := 1717) (b := 512) (c := 1205) (by decide))

/-- **Unconditional single-target bound over uniform `A` and unseeded `CBD`.** For any fixed
`target : VecR (ZMod P.p) P.n P.ℓ`, `Pr_{A, s'}[compressToR10(A * s') = target] ≤ 2 ^ (-k) +
2 ^ (-(logP - v - 2) * n * ℓ)`. -/
theorem kopis_uniform_mat_cbd_target_prob_le (P : XiphosParams) {m v k : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    (hμq : P.μ < P.q) (hμv : P.μ < 2 ^ (v + 1))
    (hmin : ∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)
    (target : VecR (ZMod P.p) P.n P.ℓ) :
    ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
      (cbdSecretPMF P).map fun s' =>
        decide (compressToR10 P (matVecMul A s') = target)) true ≤
      ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hzero_mem : (0 : VecR (ZMod P.q) P.n P.ℓ) ∈ (cbdSecretPMF P).support := by
    let half : Fin (P.μ + 1) := ⟨P.μ / 2, by omega⟩
    refine (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => half, ?_, ?_⟩
    · rw [PMF.mem_support_iff]; unfold cbdVecPMF
      change (∏ _ : Fin (P.ℓ * P.n), cbdPMF P.μ half) ≠ 0
      refine Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
      rw [cbdPMF_apply]
      exact ENNReal.div_ne_zero.mpr
        ⟨by exact_mod_cast (Nat.choose_pos (by omega : P.μ / 2 ≤ P.μ)).ne',
         ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩
    · funext i; ext j
      simp [cbdFlatToSecretVec, cbdCoeffQ, cbdVal, half]
  have hcomm :
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
        (cbdSecretPMF P).map fun s' => decide (compressToR10 P (matVecMul A s') = target)) =
      ((cbdSecretPMF P).bind fun s' =>
        (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
          decide (compressToR10 P (matVecMul A s') = target)) := by
    ext b; simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_comm.trans (tsum_congr fun s' => tsum_congr fun A => by
      split_ifs <;> simp [mul_comm])
  rw [hcomm, PMF.bind_apply]
  calc ∑' s', cbdSecretPMF P s' *
          ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
            decide (compressToR10 P (matVecMul A s') = target)) true
      ≤ ∑' s', cbdSecretPMF P s' *
          (if s' = 0 then (1 : ℝ≥0∞) else ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) :=
        ENNReal.tsum_le_tsum fun s' => by
          by_cases hz : cbdSecretPMF P s' = 0
          · simp [hz]
          · refine mul_le_mul_right ?_ _
            by_cases h0 : s' = 0
            · subst h0; rw [ite_eq_left rfl]; exact PMF.coe_le_one _ true
            · rw [ite_eq_right h0]
              obtain ⟨j, hj⟩ := exists_not_dvd_sub_of_mem_cbdSecret_support P
                (by have := P.hlogP_lt_logQ; omega) hμq hμv
                ((PMF.mem_support_iff _ _).mpr hz) hzero_mem h0
              obtain ⟨k, hk⟩ := hj
              exact uniform_mat_compress_target_le P hm hn hv j ⟨k, by simpa using hk⟩ target
    _ ≤ ∑' s', ((if s' = 0 then cbdSecretPMF P 0 else 0) +
          cbdSecretPMF P s' * ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) :=
        ENNReal.tsum_le_tsum fun s' => by by_cases h0 : s' = 0 <;> simp [h0]
    _ = cbdSecretPMF P 0 + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.tsum_add, tsum_eq_single 0 (fun s' hs' => by simp [hs']),
          ite_eq_left rfl, ENNReal.tsum_mul_right, (cbdSecretPMF P).tsum_coe, one_mul]
    _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ :=
        add_le_add_left (hmin 0) _

/-- **Kopis-768 unconditional single-target bound (`≤ 2 ^ (-1435)`).** -/
theorem kopis768_uniform_mat_cbd_target_prob_le
    (target : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) :
    ((uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).bind fun A =>
      (cbdSecretPMF xiphos768Params).map fun s' =>
        decide (compressToR10 xiphos768Params (matVecMul A s') = target)) true ≤
      ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kopis_uniform_mat_cbd_target_prob_le xiphos768Params (m := 8) (v := 3) (k := 1436)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kopis768_ephemeral_min_entropy_error_bound.2.2 target
  rw [show (xiphos768Params.logP - 3 - 2) * xiphos768Params.n * xiphos768Params.ℓ = 3840 from rfl] at h
  exact h.trans (inv_pow_add_inv_pow_le_eq (a := 1436) (b := 3840) (c := 1435) (by decide) (by decide))

/-- **Kopis-1024 unconditional single-target bound (`≤ 2 ^ (-1717)`).** -/
theorem kopis1024_uniform_mat_cbd_target_prob_le
    (target : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) :
    ((uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).bind fun A =>
      (cbdSecretPMF xiphos1024Params).map fun s' =>
        decide (compressToR10 xiphos1024Params (matVecMul A s') = target)) true ≤
      ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kopis_uniform_mat_cbd_target_prob_le xiphos1024Params (m := 8) (v := 2) (k := 1718)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kopis1024_ephemeral_min_entropy_error_bound.2.2 target
  rw [show (xiphos1024Params.logP - 2 - 2) * xiphos1024Params.n * xiphos1024Params.ℓ = 6144 from rfl] at h
  exact h.trans (inv_pow_add_inv_pow_le_eq (a := 1718) (b := 6144) (c := 1717) (by decide) (by decide))

/-- Whenever `P.μ < P.p`, `vecMap (castQP P)` is injective on the support of `cbdSecretPMF P`. -/
theorem kopis_castQP_inj_on_cbdSupport (P : XiphosParams) (hμp : P.μ < P.p)
    {s₁ s₂ : VecR (ZMod P.q) P.n P.ℓ}
    (h₁ : s₁ ∈ (cbdSecretPMF P).support) (h₂ : s₂ ∈ (cbdSecretPMF P).support)
    (heq : vecMap (castQP P) s₁ = vecMap (castQP P) s₂) : s₁ = s₂ := by
  unfold cbdSecretPMF at h₁ h₂
  obtain ⟨w₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
  obtain ⟨w₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
  congr 1; funext idx
  let j : Fin P.ℓ := ⟨idx.val / P.n, (Nat.div_lt_iff_lt_mul P.hn).mpr idx.isLt⟩
  let k : Fin P.n := ⟨idx.val % P.n, Nat.mod_lt _ P.hn⟩
  have heq_idx : (⟨j.val * P.n + k.val, by
      have hj := j.isLt; have hk := k.isLt
      calc j.val * P.n + k.val < (j.val + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hj⟩ : Fin (P.ℓ * P.n)) = idx :=
    Fin.ext (by dsimp [j, k]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val P.n)
  have hc := congrArg (fun u : VecR (ZMod P.p) P.n P.ℓ => (u j).coeff k) heq
  simp only [vecMap, Poly.map_coeff, cbdFlatToSecretVec, heq_idx, cbdCoeffQ, cbdVal,
    map_intCast] at hc
  have hdvd : (P.p : ℤ) ∣ ((w₁ idx).val : ℤ) - ((w₂ idx).val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.p).mp (by
      rw [show ((w₁ idx).val : ℤ) - ((w₂ idx).val : ℤ) =
        (((w₁ idx).val : ℤ) - ((P.μ / 2 : ℕ) : ℤ)) -
        (((w₂ idx).val : ℤ) - ((P.μ / 2 : ℕ) : ℤ)) by omega,
        Int.cast_sub, hc, sub_self])
  obtain ⟨t, ht⟩ := hdvd
  have ha := (w₁ idx).isLt; have hb := (w₂ idx).isLt
  have ht0 : t = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  exact Fin.ext (by rw [ht0, mul_zero] at ht; omega)

/-- Under `P.μ < P.p` and a `CBD` min-entropy bound `2 ^ (-k)`, every point mass of
`(cbdSecretPMF P).map (vecMap (castQP P))` is at most `2 ^ (-k)`. -/
theorem kopis_castQP_target_prob_le (P : XiphosParams) {k : ℕ} (hμp : P.μ < P.p)
    (hmin : ∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)
    (target : VecR (ZMod P.p) P.n P.ℓ) :
    ((cbdSecretPMF P).map (vecMap (castQP P)) target) ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  by_cases hex : ∃ s ∈ (cbdSecretPMF P).support, target = vecMap (castQP P) s
  · obtain ⟨s₀, hs₀, rfl⟩ := hex
    rw [tsum_eq_single s₀]
    · rw [ite_eq_left rfl]; exact hmin s₀
    · intro s hs
      by_cases hz : cbdSecretPMF P s = 0
      · simp [hz]
      · exact ite_eq_right fun heq => hs (kopis_castQP_inj_on_cbdSupport P hμp
          ((PMF.mem_support_iff _ _).mpr hz) hs₀ heq.symm)
  · refine (ENNReal.tsum_eq_zero.mpr fun s => ?_).trans_le zero_le
    by_cases hz : cbdSecretPMF P s = 0
    · simp [hz]
    · exact ite_eq_right fun heq => hex ⟨s, (PMF.mem_support_iff _ _).mpr hz, heq⟩

/-- Kopis-768 `vecMap (castQP)` embedding point-mass bound (`≤ 2 ^ (-1436)`). -/
theorem kopis768_castQP_target_prob_le
    (target : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) :
    (cbdSecretPMF xiphos768Params).map (vecMap (castQP xiphos768Params)) target ≤
      ((2 ^ 1436 : ℕ) : ℝ≥0∞)⁻¹ :=
  kopis_castQP_target_prob_le xiphos768Params (by decide)
    kopis768_ephemeral_min_entropy_error_bound.2.2 target

/-- Kopis-1024 `vecMap (castQP)` embedding point-mass bound (`≤ 2 ^ (-1718)`). -/
theorem kopis1024_castQP_target_prob_le
    (target : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) :
    (cbdSecretPMF xiphos1024Params).map (vecMap (castQP xiphos1024Params)) target ≤
      ((2 ^ 1718 : ℕ) : ℝ≥0∞)⁻¹ :=
  kopis_castQP_target_prob_le xiphos1024Params (by decide)
    kopis1024_ephemeral_min_entropy_error_bound.2.2 target

end MatrixOnly

/-! ## Section 4: XOF `genSecret` and `genMat` distinguisher bridges -/

/-- `(A, c)`-indexed distinguisher testing whether `compressToR10 P (matVecMul A s') = c`.
Quantifying `samplerDistAdvantage` over all `(A, c)` is a non-uniform family assumption
(see module docstring `Quantifier and efficiency disclosures`). -/
noncomputable def kopisSpreadVecDist (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (c : VecR (ZMod P.p) P.n P.ℓ) :
    VecR (ZMod P.q) P.n P.ℓ → PMF Bool :=
  fun s' => PMF.pure (decide (compressToR10 P (matVecMul A s') = c))

/-- `c`-indexed distinguisher testing whether `vecMap (castQP P) s' = c` (used only in the
classical-ROM matrix-clamped fallback branch). -/
noncomputable def kopisSpreadEmbedDist (P : XiphosParams) (c : VecR (ZMod P.p) P.n P.ℓ) :
    VecR (ZMod P.q) P.n P.ℓ → PMF Bool :=
  fun s' => PMF.pure (decide (vecMap (castQP P) s' = c))

/-- Single-matrix statistical distinguisher testing `¬ admissibleKopisMat P τ A`. Exact
evaluation computes `vecBPrimeCollProb P A` and is not PPT-computable. -/
noncomputable def kopisBadMatDist (P : XiphosParams) (τ : ℝ≥0∞) :
    (Fin 1 → MatR (ZMod P.q) P.n P.ℓ) → PMF Bool :=
  fun As =>
    letI : Decidable (admissibleKopisMat P τ (As 0)) := Classical.propDecidable _
    PMF.pure (!decide (admissibleKopisMat P τ (As 0)))

/-- `M`-matrix statistical distinguisher testing `∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)`.
Exact evaluation is not PPT-computable (see module docstring). -/
noncomputable def kopisBadMatMultiDist (P : XiphosParams) (M : ℕ) (τ : ℝ≥0∞) :
    (Fin M → MatR (ZMod P.q) P.n P.ℓ) → PMF Bool :=
  fun As =>
    letI : Decidable (∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)) := Classical.propDecidable _
    PMF.pure (decide (∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)))

/-- Pointwise evaluation of `kopisBadMatDist` at `true` as a `Set.indicator`. -/
private theorem kopisBadMatDist_true (P : XiphosParams) (τ : ℝ≥0∞)
    (As : Fin 1 → MatR (ZMod P.q) P.n P.ℓ) :
    kopisBadMatDist P τ As true =
      Set.indicator {Bs : Fin 1 → MatR (ZMod P.q) P.n P.ℓ | ¬ admissibleKopisMat P τ (Bs 0)}
        (fun _ => (1 : ℝ≥0∞)) As := by
  unfold kopisBadMatDist
  by_cases h : admissibleKopisMat P τ (As 0)
  · have hd : @decide (admissibleKopisMat P τ (As 0)) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) h
    rw [hd, Bool.not_true, PMF.pure_apply_of_ne _ _ (by decide),
      Set.indicator_of_notMem (show ¬ ¬ admissibleKopisMat P τ (As 0) from not_not.mpr h)]
  · have hd : @decide (admissibleKopisMat P τ (As 0)) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h
    rw [hd, Bool.not_false, PMF.pure_apply_self,
      Set.indicator_of_mem (show ¬ admissibleKopisMat P τ (As 0) from h)]

/-- Pointwise evaluation of `kopisBadMatMultiDist` at `true` as a `Set.indicator`. -/
private theorem kopisBadMatMultiDist_true (P : XiphosParams) (M : ℕ) (τ : ℝ≥0∞)
    (As : Fin M → MatR (ZMod P.q) P.n P.ℓ) :
    kopisBadMatMultiDist P M τ As true =
      Set.indicator
        {Bs : Fin M → MatR (ZMod P.q) P.n P.ℓ | ∃ j : Fin M, ¬ admissibleKopisMat P τ (Bs j)}
        (fun _ => (1 : ℝ≥0∞)) As := by
  unfold kopisBadMatMultiDist
  let S : Set (Fin M → MatR (ZMod P.q) P.n P.ℓ) :=
    {Bs | ∃ j : Fin M, ¬ admissibleKopisMat P τ (Bs j)}
  by_cases h : ∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)
  · have hd : @decide (∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) h
    rw [hd, PMF.pure_apply_self, Set.indicator_of_mem (s := S) (show As ∈ S from h)]
  · have hd : @decide (∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h
    rw [hd, PMF.pure_apply_of_ne _ _ (by decide), Set.indicator_of_notMem (s := S) (show As ∉ S from h)]

/-- Under `uniform Seed`, replacing `genSecret` with `cbdSecretPMF P` bounds the probability of
hitting `ct.vecBPrime` by `√τ` plus the `(A, ct.vecBPrime)`-indexed `samplerDistAdvantage`. -/
theorem kopis_seeded_vecBPrime_prob_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (P : XiphosParams) (genSecret : Seed → VecR (ZMod P.q) P.n P.ℓ)
    {A : MatR (ZMod P.q) P.n P.ℓ} {γ : ℕ}
    (hadm : admissibleKopisMat P ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹ A)
    (c : VecR (ZMod P.p) P.n P.ℓ) :
    ((uniform Seed).map fun r => decide (compressToR10 P (matVecMul A (genSecret r)) = c)) true ≤
      ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ +
        samplerDistAdvantage genSecret (cbdSecretPMF P) (kopisSpreadVecDist P A c) := by
  have h1 : ((uniform Seed).map fun r =>
      decide (compressToR10 P (matVecMul A (genSecret r)) = c)) true =
      (((uniform Seed).map genSecret).bind (kopisSpreadVecDist P A c)) true := by
    rw [PMF.bind_apply]
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun r => ?_
    rw [tsum_eq_single (genSecret r)]
    · rw [ite_eq_left rfl]; dsimp only [kopisSpreadVecDist]; rw [PMF.pure_apply]
      by_cases h : compressToR10 P (matVecMul A (genSecret r)) = c
      · rw [ite_eq_left (decide_eq_true h).symm, ite_eq_left (decide_eq_true h).symm, mul_one]
      · rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h]), mul_zero]
    · intro s' hs'; rw [ite_eq_right hs', zero_mul]
  have h2 : ((cbdSecretPMF P).bind (kopisSpreadVecDist P A c)) true =
      ((cbdSecretPMF P).map fun s' => compressToR10 P (matVecMul A s')) c := by
    rw [PMF.bind_apply, PMF.map_apply]
    exact tsum_congr fun s' => by
      dsimp only [kopisSpreadVecDist]; rw [PMF.pure_apply]
      by_cases h : compressToR10 P (matVecMul A s') = c
      · rw [ite_eq_left (decide_eq_true h).symm, ite_eq_left h.symm, mul_one]
      · rw [ite_eq_right (by simp [h]), ite_eq_right (fun hc => h hc.symm), mul_zero]
  rw [h1]
  exact (le_add_pmfDist _ _).trans
    (add_le_add_left (h2 ▸ kopis_vecBPrime_cbd_le_of_admissibleKopisMat P hadm c) _)

/-- Single-seed bad-matrix bound: `Pr_rho[¬ adm τ (genMat rho)] ≤ εBadMat + genMatDistAdvantage`. -/
theorem kopis_badMat_genMat_prob_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (P : XiphosParams) (genMat : Seed → MatR (ZMod P.q) P.n P.ℓ) (τ : ℝ≥0∞) :
    (uniform Seed).toOuterMeasure {rho | ¬ admissibleKopisMat P τ (genMat rho)} ≤
      (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure {A | ¬ admissibleKopisMat P τ A} +
        genMatDistAdvantage 1 genMat (kopisBadMatDist P τ) := by
  let S : Set (Fin 1 → MatR (ZMod P.q) P.n P.ℓ) :=
    {Bs | ¬ admissibleKopisMat P τ (Bs 0)}
  have h1 : (uniform Seed).toOuterMeasure {rho | ¬ admissibleKopisMat P τ (genMat rho)} =
      (((uniform (Fin 1 → Seed)).map fun r j => genMat (r j)).bind (kopisBadMatDist P τ)) true := by
    have hev : (uniform (Fin 1 → Seed)).map (fun r : Fin 1 → Seed => r 0) = uniform Seed :=
      uniform_fin1_eval0
    rw [← hev, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.bind_apply]
    simp_rw [PMF.map_apply, kopisBadMatDist_true]
    have hsum : (∑' As, (∑' r : Fin 1 → Seed,
          @ite ℝ≥0∞ (As = fun j => genMat (r j)) (Classical.propDecidable _)
            (uniform (Fin 1 → Seed) r) 0) *
          Set.indicator S (fun _ => (1 : ℝ≥0∞)) As) =
        ∑' r : Fin 1 → Seed, uniform (Fin 1 → Seed) r *
          Set.indicator S (fun _ => (1 : ℝ≥0∞)) (fun j => genMat (r j)) := by
      simp_rw [← ENNReal.tsum_mul_right]; rw [ENNReal.tsum_comm]
      exact tsum_congr fun r => by
        rw [tsum_eq_single (fun j => genMat (r j))]
        · simp
        · intro As hAs; simp [hAs]
    calc (∑' r : Fin 1 → Seed,
            Set.indicator ((fun r : Fin 1 → Seed => r 0) ⁻¹'
              {rho | ¬ admissibleKopisMat P τ (genMat rho)})
              (uniform (Fin 1 → Seed)) r)
        = ∑' r : Fin 1 → Seed, uniform (Fin 1 → Seed) r *
            Set.indicator S (fun _ => (1 : ℝ≥0∞)) (fun j => genMat (r j)) :=
          tsum_congr fun r => by
            by_cases h : ¬ admissibleKopisMat P τ (genMat (r 0))
            · rw [Set.indicator_of_mem (s := (fun r : Fin 1 → Seed => r 0) ⁻¹'
                    {rho : Seed | ¬ admissibleKopisMat P τ (genMat rho)}) h,
                Set.indicator_of_mem (show (fun j : Fin 1 => genMat (r j)) ∈ S from h), mul_one]
            · rw [Set.indicator_of_notMem (s := (fun r : Fin 1 → Seed => r 0) ⁻¹'
                    {rho : Seed | ¬ admissibleKopisMat P τ (genMat rho)}) h,
                Set.indicator_of_notMem (show (fun j : Fin 1 => genMat (r j)) ∉ S from h), mul_zero]
      _ = ∑' As, (∑' r : Fin 1 → Seed,
            @ite ℝ≥0∞ (As = fun j => genMat (r j)) (Classical.propDecidable _)
              (uniform (Fin 1 → Seed) r) 0) *
            Set.indicator S (fun _ => (1 : ℝ≥0∞)) As := hsum.symm
  have h2 : ((uniform (Fin 1 → MatR (ZMod P.q) P.n P.ℓ)).bind (kopisBadMatDist P τ)) true =
      (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure {A | ¬ admissibleKopisMat P τ A} := by
    have hev : (uniform (Fin 1 → MatR (ZMod P.q) P.n P.ℓ)).map (fun As => As 0) =
        uniform (MatR (ZMod P.q) P.n P.ℓ) := uniform_fin1_eval0
    rw [← hev, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.bind_apply]
    exact tsum_congr fun As => by
      rw [kopisBadMatDist_true]
      by_cases h : ¬ admissibleKopisMat P τ (As 0)
      · rw [Set.indicator_of_mem (show As ∈ S from h),
          Set.indicator_of_mem (show As ∈ _ from h), mul_one]
      · rw [Set.indicator_of_notMem (show As ∉ S from h),
          Set.indicator_of_notMem (show As ∉ _ from h), mul_zero]
  rw [h1]
  exact (le_add_pmfDist _ _).trans (by rw [h2]; rfl)

/-- Union bound over `M` uniform matrices in `Fin M → MatR`. -/
theorem kopis_badMat_multi_uniform_le (P : XiphosParams) (M : ℕ) (τ : ℝ≥0∞) :
    ((uniform (Fin M → MatR (ZMod P.q) P.n P.ℓ)).bind (kopisBadMatMultiDist P M τ)) true ≤
      (M : ℝ≥0∞) *
        (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure {A | ¬ admissibleKopisMat P τ A} := by
  let S : Set (Fin M → MatR (ZMod P.q) P.n P.ℓ) :=
    {Bs | ∃ j : Fin M, ¬ admissibleKopisMat P τ (Bs j)}
  have heq : ((uniform (Fin M → MatR (ZMod P.q) P.n P.ℓ)).bind (kopisBadMatMultiDist P M τ)) true =
      (uniform (Fin M → MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
        (⋃ j : Fin M, {As | ¬ admissibleKopisMat P τ (As j)}) := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun As => by
      rw [kopisBadMatMultiDist_true]
      by_cases h : ∃ j : Fin M, ¬ admissibleKopisMat P τ (As j)
      · rw [Set.indicator_of_mem (show As ∈ S from h),
          Set.indicator_of_mem (Set.mem_iUnion.mpr h), mul_one]
      · rw [Set.indicator_of_notMem (show As ∉ S from h),
          Set.indicator_of_notMem (fun hu => h (Set.mem_iUnion.mp hu)), mul_zero]
  rw [heq]
  calc _ ≤ ∑ j : Fin M, (uniform (Fin M → MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
            {As | ¬ admissibleKopisMat P τ (As j)} := by
          classical
          simpa using MeasureTheory.measure_iUnion_fintype_le
            (uniform (Fin M → MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
            (fun j : Fin M => {As : Fin M → MatR (ZMod P.q) P.n P.ℓ |
              ¬ admissibleKopisMat P τ (As j)})
    _ = ∑ _j : Fin M, (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
          {A | ¬ admissibleKopisMat P τ A} := Finset.sum_congr rfl fun j _ => by
          have hmarg : (uniform (Fin M → MatR (ZMod P.q) P.n P.ℓ)).map (fun As => As j) =
              uniform (MatR (ZMod P.q) P.n P.ℓ) := by
            have hinj : Function.Injective (fun (_ : Fin 1) => j) := fun a b _ => Subsingleton.elim a b
            have h1 := uniform_comp_injective_map_eq (α := MatR (ZMod P.q) P.n P.ℓ)
              (fun (_ : Fin 1) => j) hinj
            rw [← uniform_fin1_eval0 (α := MatR (ZMod P.q) P.n P.ℓ), ← h1, PMF.map_comp]; rfl
          rw [← hmarg, PMF.toOuterMeasure_map_apply]; rfl
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `M`-seed bad-matrix bound using one `M`-block `genMatDistAdvantage` term. -/
theorem kopis_badMat_multi_genMat_prob_le {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (P : XiphosParams) (M : ℕ) (genMat : Seed → MatR (ZMod P.q) P.n P.ℓ) (τ : ℝ≥0∞) :
    (uniform (Fin M → Seed)).toOuterMeasure
      {rho | ∃ j : Fin M, ¬ admissibleKopisMat P τ (genMat (rho j))} ≤
      (M : ℝ≥0∞) *
          (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure {A | ¬ admissibleKopisMat P τ A} +
        genMatDistAdvantage M genMat (kopisBadMatMultiDist P M τ) := by
  let S : Set (Fin M → MatR (ZMod P.q) P.n P.ℓ) :=
    {Bs | ∃ j : Fin M, ¬ admissibleKopisMat P τ (Bs j)}
  have h1 : (uniform (Fin M → Seed)).toOuterMeasure
      {rho | ∃ j : Fin M, ¬ admissibleKopisMat P τ (genMat (rho j))} =
      (((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind
        (kopisBadMatMultiDist P M τ)) true := by
    rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
    simp_rw [PMF.map_apply, kopisBadMatMultiDist_true]
    have hsum : (∑' As, (∑' r : Fin M → Seed,
          @ite ℝ≥0∞ (As = fun j => genMat (r j)) (Classical.propDecidable _)
            (uniform (Fin M → Seed) r) 0) *
          Set.indicator S (fun _ => (1 : ℝ≥0∞)) As) =
        ∑' r : Fin M → Seed, uniform (Fin M → Seed) r *
          Set.indicator S (fun _ => (1 : ℝ≥0∞)) (fun j => genMat (r j)) := by
      simp_rw [← ENNReal.tsum_mul_right]; rw [ENNReal.tsum_comm]
      exact tsum_congr fun r => by
        rw [tsum_eq_single (fun j => genMat (r j))]
        · simp
        · intro As hAs; simp [hAs]
    calc (∑' r : Fin M → Seed, Set.indicator {rho | ∃ j : Fin M, ¬ admissibleKopisMat P τ (genMat (rho j))}
            (⇑(uniform (Fin M → Seed))) r)
        = ∑' r : Fin M → Seed, uniform (Fin M → Seed) r *
            Set.indicator S (fun _ => (1 : ℝ≥0∞)) (fun j => genMat (r j)) :=
          tsum_congr fun r => by
            by_cases h : ∃ j : Fin M, ¬ admissibleKopisMat P τ (genMat (r j))
            · rw [Set.indicator_of_mem (show r ∈ {rho : Fin M → Seed | ∃ j, ¬ admissibleKopisMat P τ (genMat (rho j))} from h),
                Set.indicator_of_mem (show (fun j : Fin M => genMat (r j)) ∈ S from h), mul_one]
            · rw [Set.indicator_of_notMem (show r ∉ {rho : Fin M → Seed | ∃ j, ¬ admissibleKopisMat P τ (genMat (rho j))} from h),
                Set.indicator_of_notMem (show (fun j : Fin M => genMat (r j)) ∉ S from h), mul_zero]
      _ = ∑' As, (∑' r : Fin M → Seed,
            @ite ℝ≥0∞ (As = fun j => genMat (r j)) (Classical.propDecidable _)
              (uniform (Fin M → Seed) r) 0) *
            Set.indicator S (fun _ => (1 : ℝ≥0∞)) As := hsum.symm
  rw [h1]
  exact (le_add_pmfDist _ _).trans (add_le_add_left (kopis_badMat_multi_uniform_le P M τ) _)

/-- **Repaired Assumption A4 from `admissibleKopisMat` and `genSecret` sampler bound.**
Assumes the `(A, c)`-indexed non-uniform family bound `samplerDistAdvantage ≤ 2 ^ (-(γ + 1))`. -/
theorem kopis_admissibleKeySeededSpreadA4_of_sampler (P : XiphosParams)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) {γ : ℕ} (hγ : γ ≤ 255)
    (hSam : ∀ A c,
      letI : Fintype (BitVec 256) := Fintype.ofEquiv (Fin (2 ^ 256))
        ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩
      samplerDistAdvantage genSecret (cbdSecretPMF P) (kopisSpreadVecDist P A c) ≤
        ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    AdmissibleKeySeededSpreadAssumptionA4 P
      (fun pk => admissibleKopisMat P ((2 ^ (2 * (γ + 1)) : ℕ) : ℝ≥0∞)⁻¹ pk.matA)
      genSecret γ := by
  let _ : Fintype (BitVec 256) := Fintype.ofEquiv (Fin (2 ^ 256))
    ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩
  refine ⟨hγ, fun pk hadm m ct => ?_⟩
  rw [uniformBitVec256_eq_uniform]
  have hproj : ((uniform (BitVec 256)).map fun r => pkeEncryptFromNonce P pk m (genSecret r)) ct ≤
      ((uniform (BitVec 256)).map fun r =>
        decide (compressToR10 P (matVecMul pk.matA (genSecret r)) = ct.vecBPrime)) true := by
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun r => ?_
    by_cases hct : ct = pkeEncryptFromNonce P pk m (genSecret r)
    · have hb : compressToR10 P (matVecMul pk.matA (genSecret r)) = ct.vecBPrime := by
        rw [hct]; rfl
      rw [ite_eq_left hct, ite_eq_left (decide_eq_true hb).symm]
    · rw [ite_eq_right hct]; exact zero_le
  exact hproj.trans ((kopis_seeded_vecBPrime_prob_le P genSecret hadm ct.vecBPrime).trans
    ((add_le_add_right (hSam pk.matA ct.vecBPrime) _).trans_eq (inv_pow_add_self (by omega))))

/-- **Kopis-768 `AdmissibleKeySeededSpreadAssumptionA4` at `γ = 255` with `εBadMat ≤ 2 ^ (-923)`.**
Uses `τ = 2 ^ (-512)` (so `√τ = 2 ^ (-256)`), leaving `2 ^ (-256)` for the `(A, c)`-indexed
`samplerDistAdvantage` bound on `genSecret`. -/
theorem kopis768_admissibleKeySeededSpreadA4_255
    (genSecret : BitVec 256 → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (hSam : ∀ A c,
      letI : Fintype (BitVec 256) := Fintype.ofEquiv (Fin (2 ^ 256))
        ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩
      samplerDistAdvantage genSecret (cbdSecretPMF xiphos768Params)
        (kopisSpreadVecDist xiphos768Params A c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) :
    AdmissibleKeySeededSpreadAssumptionA4 xiphos768Params
        (fun pk => admissibleKopisMat xiphos768Params ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ pk.matA)
        genSecret 255 ∧
      (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
        {A | ¬ admissibleKopisMat xiphos768Params ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ A} ≤
        ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ :=
  ⟨by have h : (2 * (255 + 1) : ℕ) = 2 * 256 := by decide
      simpa only [h] using
        kopis_admissibleKeySeededSpreadA4_of_sampler xiphos768Params genSecret le_rfl hSam,
   by have h : (2 * 256 : ℕ) = 512 := by decide
      simpa only [h] using kopis768_badMat_prob_le_tau512⟩

/-- **Kopis-1024 `AdmissibleKeySeededSpreadAssumptionA4` at `γ = 255` with `εBadMat ≤ 2 ^ (-1205)`.**
Uses `τ = 2 ^ (-512)` (so `√τ = 2 ^ (-256)`), leaving `2 ^ (-256)` for the `(A, c)`-indexed
`samplerDistAdvantage` bound on `genSecret`. -/
theorem kopis1024_admissibleKeySeededSpreadA4_255
    (genSecret : BitVec 256 → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (hSam : ∀ A c,
      letI : Fintype (BitVec 256) := Fintype.ofEquiv (Fin (2 ^ 256))
        ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩
      samplerDistAdvantage genSecret (cbdSecretPMF xiphos1024Params)
        (kopisSpreadVecDist xiphos1024Params A c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) :
    AdmissibleKeySeededSpreadAssumptionA4 xiphos1024Params
        (fun pk => admissibleKopisMat xiphos1024Params ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ pk.matA)
        genSecret 255 ∧
      (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
        {A | ¬ admissibleKopisMat xiphos1024Params ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ A} ≤
        ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ :=
  ⟨by have h : (2 * (255 + 1) : ℕ) = 2 * 256 := by decide
      simpa only [h] using
        kopis_admissibleKeySeededSpreadA4_of_sampler xiphos1024Params genSecret le_rfl hSam,
   by have h : (2 * 256 : ℕ) = 512 := by decide
      simpa only [h] using kopis1024_badMat_prob_le_tau512⟩

/-! ## Section 5: QROM (`ImplicitHq`) spread discharge for Kopis-768 and Kopis-1024 -/

section QromDischarge

/-- Wiring bundle asserting that an `HonestQromConfig` and its `HonestMlwrBridge` execute
Kopis `pkeEncryptFromNonce` on the matrix `genMat (pkSeed pk)` and ephemeral secret `genSecret r`. -/
structure KopisQromWiring {T : XiphosTypes} {M m : ℕ}
    {Secret Sample CtU CtMask CtTag : Type}
    (P : XiphosParams) (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg) where
  /-- Extract the compressed `vecBPrime` coordinate from an encoded ciphertext `T.Ct`. -/
  ctVecBPrime : T.Ct → VecR (ZMod P.p) P.n P.ℓ
  /-- Every honestly encrypted ciphertext carries `compressToR10(genMat rho * genSecret r)`. -/
  ctVecBPrime_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (msg : T.Msg),
    ctVecBPrime (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg) =
      compressToR10 P (matVecMul (br.genMat rho) (br.genSecret r))

/-- Matrix-only admissible-key predicate lifted to `T.Pk` via `cfg.alg.pkSeed` and `br.genMat`. -/
def qromAdmissiblePk {T : XiphosTypes} {M m : ℕ}
    {Secret Sample CtU CtMask CtTag : Type}
    (P : XiphosParams) (τ : ℝ≥0∞) (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (pk : T.Pk) : Prop :=
  admissibleKopisMat P τ (br.genMat (cfg.alg.pkSeed pk))

/-- Helper identifying a finite filter fraction with `(uniform.map decide) true`. -/
private theorem filter_card_div_eq_uniform_toReal {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) =
      (((uniform α).map fun a => decide (p a)) true).toReal := by
  rw [PMF.map_apply, tsum_fintype]
  have hsum : ∑ a : α, @ite ℝ≥0∞ (true = decide (p a)) (Classical.propDecidable _)
        (uniform α a) 0 =
      ((Finset.univ.filter p).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    calc ∑ a : α, @ite ℝ≥0∞ (true = decide (p a)) (Classical.propDecidable _) (uniform α a) 0
        = ∑ _a ∈ Finset.univ.filter p, (Fintype.card α : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun a _ => by by_cases h : p a <;> simp [h, uniform_apply]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ)
      = (((Finset.univ.filter p).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_natCast, div_eq_mul_inv]
    _ = (∑ a : α, @ite ℝ≥0∞ (true = decide (p a)) (Classical.propDecidable _)
          (uniform α a) 0).toReal := congrArg ENNReal.toReal hsum.symm

/-- **QROM `PublishedKeySpreadBound` discharged** from `admissibleKopisMat` and the `(A, c)`-indexed
`samplerDistAdvantage` bound `εSam` (non-uniform family disclosure in module docstring). -/
theorem kopis_publishedKeySpreadBound_of_sampler {T : XiphosTypes} {M m : ℕ}
    {Secret Sample CtU CtMask CtTag : Type}
    (P : XiphosParams) (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring P cfg br) {γ : ℕ} {εSam : ℝ}
    (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ A c,
      letI : Fintype T.FoRand := T.fintypeFoRand
      letI : Nonempty T.FoRand := T.nonemptyFoRand
      samplerDistAdvantage br.genSecret (cbdSecretPMF P) (kopisSpreadVecDist P A c) ≤
        ENNReal.ofReal εSam) :
    PublishedKeySpreadBound cfg
      (qromAdmissiblePk P ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹ cfg br)
      (((2 ^ γ : ℕ) : ℝ)⁻¹ + εSam) := by
  let _ : Fintype T.FoRand := T.fintypeFoRand
  let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : DecidableEq T.Ct := T.decEqCt
  refine ⟨by positivity, fun s _ rho msg ct hadm => ?_⟩
  rw [filter_card_div_eq_uniform_toReal]
  have hpk : admissibleKopisMat P ((2 ^ (2 * γ) : ℕ) : ℝ≥0∞)⁻¹ (br.genMat rho) := by
    simpa [qromAdmissiblePk, cfg.alg.pkSeed_derivePk] using hadm
  have hproj : ((uniform T.FoRand).map fun r =>
        decide (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct)) true ≤
      ((uniform T.FoRand).map fun r =>
        decide (compressToR10 P (matVecMul (br.genMat rho) (br.genSecret r)) =
          w.ctVecBPrime ct)) true := by
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun r => ?_
    by_cases hct : cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct
    · have hb : compressToR10 P (matVecMul (br.genMat rho) (br.genSecret r)) = w.ctVecBPrime ct := by
        rw [← w.ctVecBPrime_encrypt s rho r msg, hct]
      rw [ite_eq_left (decide_eq_true hct).symm, ite_eq_left (decide_eq_true hb).symm]
    · rw [ite_eq_right (by simp [hct])]; exact zero_le
  have hle : ((uniform T.FoRand).map fun r =>
        decide (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct)) true ≤
      ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ + ENNReal.ofReal εSam :=
    hproj.trans ((kopis_seeded_vecBPrime_prob_le P br.genSecret hpk (w.ctVecBPrime ct)).trans
      (add_le_add_right (hSam (br.genMat rho) (w.ctVecBPrime ct)) _))
  have htop : ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ + ENNReal.ofReal εSam ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.two_pow_pos γ).ne'), ENNReal.ofReal_ne_top⟩
  refine (ENNReal.toReal_mono htop hle).trans_eq ?_
  rw [ENNReal.toReal_add
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.two_pow_pos γ).ne')) ENNReal.ofReal_ne_top,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hεSam_nn]

/-- **QROM `badPublishedKeyProb` discharged** to `M * εBadMat` plus one `M`-block
`genMatDistAdvantage` term (statistical distinguisher `kopisBadMatMultiDist`). -/
theorem kopis_badPublishedKeyProb_le {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {Secret Sample CtU CtMask CtTag : Type}
    (P : XiphosParams) (τ : ℝ≥0∞) (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    {εBadMat : ℝ≥0∞}
    (hbadMat : (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
        {A | ¬ admissibleKopisMat P τ A} ≤ εBadMat)
    (hbadFin : εBadMat ≠ ⊤) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    badPublishedKeyProb cfg (qromAdmissiblePk P τ cfg br) ≤
      (M : ℝ) * εBadMat.toReal +
        (genMatDistAdvantage M br.genMat (kopisBadMatMultiDist P M τ)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : DecidableEq T.Div := T.decEqDiv
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidablePred (qromAdmissiblePk P τ cfg br) := fun _ => Classical.propDecidable _
  have heq : badPublishedKeyProb cfg (qromAdmissiblePk P τ cfg br) =
      ((uniform (Fin M → T.Seed)).toOuterMeasure
        {rho | ∃ j : Fin M, ¬ admissibleKopisMat P τ (br.genMat (rho j))}).toReal := by
    let f (rhoOf : T.Div → T.Seed) : ℝ :=
      letI : Decidable (∀ j : Fin M, admissibleKopisMat P τ (br.genMat (rhoOf (cfg.diversifiers j)))) :=
        Classical.propDecidable _
      if ∀ j : Fin M, admissibleKopisMat P τ (br.genMat (rhoOf (cfg.diversifiers j))) then 0 else 1
    have h01 : ∀ rhoOf, 0 ≤ f rhoOf ∧ f rhoOf ≤ 1 := fun rhoOf => by
      dsimp only [f]; by_cases h : ∀ j : Fin M,
        admissibleKopisMat P τ (br.genMat (rhoOf (cfg.diversifiers j))) <;> simp [h]
    have hsimp : ∀ smp : HonestSample T m,
        (if ∀ j : Fin M, qromAdmissiblePk P τ cfg br (smp.pubKeys cfg j).2 then (0 : ℝ) else 1) =
        f smp.rhoOf := fun smp => by
      dsimp only [f]
      by_cases h : ∀ j : Fin M,
          admissibleKopisMat P τ (br.genMat (smp.rhoOf (cfg.diversifiers j)))
      · have h' : ∀ j : Fin M, qromAdmissiblePk P τ cfg br (smp.pubKeys cfg j).2 := by
          simpa [qromAdmissiblePk, HonestSample.pubKeys, cfg.alg.pkSeed_derivePk] using h
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ ∀ j : Fin M, qromAdmissiblePk P τ cfg br (smp.pubKeys cfg j).2 := by
          simpa [qromAdmissiblePk, HonestSample.pubKeys, cfg.alg.pkSeed_derivePk] using h
        rw [ite_eq_right h', ite_eq_right h]
    unfold badPublishedKeyProb honestSampleAvg
    simp_rw [hsimp]
    have hber : (∑' smp : HonestSample T m, (honestSampleDist cfg smp).toReal * f smp.rhoOf) =
        (((honestSampleDist cfg).bind fun smp =>
          bernoulliPMF (f smp.rhoOf) (h01 smp.rhoOf).1 (h01 smp.rhoOf).2) true).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun smp => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
    rw [hber]
    unfold honestSampleDist
    simp only [PMF.bind_bind, PMF.map, Function.comp_apply, PMF.pure_bind]
    have hrest : ∀ rhoOf,
        ((uniform T.Msg).bind fun _ =>
          (uniform (BitVec m)).bind fun _ =>
          (uniform (BitVec m)).bind fun _ =>
          (uniform (BitVec m)).bind fun _ =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun _ =>
          (uniform (T.Msg × T.CtHash → BitVec m)).bind fun _ =>
          (uniform (T.Seed × T.CtHash → BitVec m)).bind fun _ =>
          (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun _ =>
            bernoulliPMF (f rhoOf) (h01 rhoOf).1 (h01 rhoOf).2) =
        bernoulliPMF (f rhoOf) (h01 rhoOf).1 (h01 rhoOf).2 := fun _ => by simp [PMF.bind_const]
    simp_rw [hrest]
    rw [show (cfg.secretDist.bind fun _ =>
          (uniform (T.Div → T.Seed)).bind fun rhoOf =>
            bernoulliPMF (f rhoOf) (h01 rhoOf).1 (h01 rhoOf).2) =
        (uniform (T.Div → T.Seed)).bind fun rhoOf =>
          bernoulliPMF (f rhoOf) (h01 rhoOf).1 (h01 rhoOf).2 by simp [PMF.bind_const]]
    have hmap := uniform_comp_injective_map_eq (α := T.Seed)
      cfg.diversifiers cfg.diversifiers_injective
    congr 1
    rw [← hmap, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.bind_apply]
    refine tsum_congr fun rhoOf => ?_
    let Sbad : Set (T.Div → T.Seed) :=
      {r | ∃ j : Fin M, ¬ admissibleKopisMat P τ (br.genMat (r (cfg.diversifiers j)))}
    by_cases hall : ∀ j : Fin M, admissibleKopisMat P τ (br.genMat (rhoOf (cfg.diversifiers j)))
    · have hno : rhoOf ∉ Sbad := fun ⟨j, hj⟩ => hj (hall j)
      change (uniform (T.Div → T.Seed) rhoOf) * bernoulliPMF (f rhoOf) _ _ true =
        Set.indicator Sbad (uniform (T.Div → T.Seed)) rhoOf
      rw [Set.indicator_of_notMem hno]
      have hf0 : f rhoOf = 0 := by dsimp only [f]; rw [ite_eq_left hall]
      rw [show bernoulliPMF (f rhoOf) (h01 rhoOf).1 (h01 rhoOf).2 true = 0 by
        simp [bernoulliPMF, hf0]; rfl, mul_zero]
    · have hex : rhoOf ∈ Sbad := by
        show ∃ j : Fin M, ¬ admissibleKopisMat P τ (br.genMat (rhoOf (cfg.diversifiers j)))
        push Not at hall; exact hall
      change (uniform (T.Div → T.Seed) rhoOf) * bernoulliPMF (f rhoOf) _ _ true =
        Set.indicator Sbad (uniform (T.Div → T.Seed)) rhoOf
      rw [Set.indicator_of_mem hex]
      have hf1 : f rhoOf = 1 := by dsimp only [f]; rw [ite_eq_right hall]
      rw [show bernoulliPMF (f rhoOf) (h01 rhoOf).1 (h01 rhoOf).2 true = 1 by
        simp [bernoulliPMF, hf1]; rfl, mul_one]
  rw [heq]
  have hle : (uniform (Fin M → T.Seed)).toOuterMeasure
        {rho | ∃ j : Fin M, ¬ admissibleKopisMat P τ (br.genMat (rho j))} ≤
      (M : ℝ≥0∞) * εBadMat +
        genMatDistAdvantage M br.genMat (kopisBadMatMultiDist P M τ) :=
    (kopis_badMat_multi_genMat_prob_le P M br.genMat τ).trans
      (add_le_add_left (mul_le_mul_right hbadMat _) _)
  have hgtop : genMatDistAdvantage M br.genMat (kopisBadMatMultiDist P M τ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmfDist_le_one _ _)
  have hmtop : (M : ℝ≥0∞) * εBadMat ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hbadFin
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmtop, hgtop⟩) hle).trans_eq
    (by rw [ENNReal.toReal_add hmtop hgtop, ENNReal.toReal_mul, ENNReal.toReal_natCast])

/-- **QROM `SeedAvgUnpubSpreadBound` discharged** directly from `PublishedKeySpreadBound` plus
single-seed bad-matrix probability (avoids any extra `genSecret` distinguisher family). -/
theorem kopis_seedAvgUnpubSpreadBound_of_published {T : XiphosTypes} {M m : ℕ}
    {Secret Sample CtU CtMask CtTag : Type}
    (P : XiphosParams) (τ : ℝ≥0∞) (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    {εSpread εBadMat : ℝ} (hεBadMat_nn : 0 ≤ εBadMat)
    (hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk P τ cfg br) εSpread)
    (hbadMat : (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
        {A | ¬ admissibleKopisMat P τ A} ≤ ENNReal.ofReal εBadMat) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    SeedAvgUnpubSpreadBound cfg
      (εSpread + εBadMat + (genMatDistAdvantage 1 br.genMat (kopisBadMatDist P τ)).toReal) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidablePred (fun rho : T.Seed => admissibleKopisMat P τ (br.genMat rho)) :=
    fun _ => Classical.propDecidable _
  intro _ _ s hs msg ct
  have hSpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hRpos : (0 : ℝ) < (Fintype.card T.FoRand : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbad_le : (∑ rho : T.Seed,
        if ¬ admissibleKopisMat P τ (br.genMat rho) then (1 : ℝ) else 0) /
        (Fintype.card T.Seed : ℝ) ≤
      εBadMat + (genMatDistAdvantage 1 br.genMat (kopisBadMatDist P τ)).toReal := by
    have hcard_eq : (∑ rho : T.Seed,
        if ¬ admissibleKopisMat P τ (br.genMat rho) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun rho : T.Seed =>
          ¬ admissibleKopisMat P τ (br.genMat rho)).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hto : (((uniform T.Seed).map fun rho =>
        decide (¬ admissibleKopisMat P τ (br.genMat rho))) true) =
        (uniform T.Seed).toOuterMeasure {rho | ¬ admissibleKopisMat P τ (br.genMat rho)} := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      exact tsum_congr fun rho => by
        by_cases h : ¬ admissibleKopisMat P τ (br.genMat rho) <;> simp [h]
    rw [hcard_eq, filter_card_div_eq_uniform_toReal, hto]
    have hle := (kopis_badMat_genMat_prob_le P br.genMat τ).trans (add_le_add_left hbadMat _)
    have hgtop : genMatDistAdvantage 1 br.genMat (kopisBadMatDist P τ) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (pmfDist_le_one _ _)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hgtop⟩) hle).trans_eq ?_
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hgtop, ENNReal.toReal_ofReal hεBadMat_nn]
  have hpt : ∀ rho : T.Seed,
      (∑ r : T.FoRand,
        if cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct then (1 : ℝ) else 0) /
        (Fintype.card T.FoRand : ℝ) ≤
      εSpread + if ¬ admissibleKopisMat P τ (br.genMat rho) then (1 : ℝ) else 0 := fun rho => by
    by_cases hadm : admissibleKopisMat P τ (br.genMat rho)
    · rw [ite_eq_right (not_not.mpr hadm), add_zero]
      have hcard_eq : (∑ r : T.FoRand,
          if cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun r : T.FoRand =>
            cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct).card : ℝ) := by simp
      rw [hcard_eq]
      exact hpub.2 s hs rho msg ct (by simpa [qromAdmissiblePk, cfg.alg.pkSeed_derivePk] using hadm)
    · rw [ite_eq_left hadm]
      have hle1 : (∑ r : T.FoRand,
          if cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct then (1 : ℝ) else 0) /
          (Fintype.card T.FoRand : ℝ) ≤ 1 := by
        rw [div_le_one hRpos]
        calc _ ≤ ∑ _r : T.FoRand, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (Fintype.card T.FoRand : ℝ) := by simp
      linarith [hpub.1]
  rw [mul_comm (Fintype.card T.Seed : ℝ), ← div_div, Finset.sum_div]
  calc (∑ rho : T.Seed, (∑ r : T.FoRand,
          if cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct then (1 : ℝ) else 0) /
          (Fintype.card T.FoRand : ℝ)) / (Fintype.card T.Seed : ℝ)
      ≤ (∑ rho : T.Seed,
          (εSpread + if ¬ admissibleKopisMat P τ (br.genMat rho) then (1 : ℝ) else 0)) /
          (Fintype.card T.Seed : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun rho _ => hpt rho) hSpos.le
    _ = εSpread + (∑ rho : T.Seed,
          if ¬ admissibleKopisMat P τ (br.genMat rho) then (1 : ℝ) else 0) /
          (Fintype.card T.Seed : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
          mul_div_cancel_left₀ _ hSpos.ne']
    _ ≤ εSpread + (εBadMat + (genMatDistAdvantage 1 br.genMat (kopisBadMatDist P τ)).toReal) :=
        add_le_add_right hbad_le _
    _ = _ := by ring

/-- **Kopis-768 QROM IND-CCA2 + U-12 capstone with spreadness discharged (`M = 10 ^ 6`).**
Discharges `SeedAvgUnpubSpreadBound`, `PublishedKeySpreadBound`, and `badPublishedKeyProb` for
`honest_implicit_hq_ind_cca2_u12_prob_le` at `τ = 2 ^ (-512)` (`εSpread = 2 ^ (-256) + εSam`,
`εBadKey = 2 ^ (-903) + genMatDistAdvantage M`). Exposes the non-uniform `hSam` and statistical
`genMatDistAdvantage` assumptions explicitly; DFR remains external. -/
theorem kopis768_implicit_hq_spread_discharged_prob_le
    {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Matrix := MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring xiphos768Params cfg br)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εDfr εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ A c,
      letI : Fintype T.FoRand := T.fintypeFoRand
      letI : Nonempty T.FoRand := T.nonemptyFoRand
      samplerDistAdvantage br.genSecret (cbdSecretPMF xiphos768Params)
        (kopisSpreadVecDist xiphos768Params A c) ≤ ENNReal.ofReal εSam)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos768Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
  have hbad512 : (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤ ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [τ]; rw [show (2 * 256 : ℕ) = 512 from rfl]; exact kopis768_badMat_prob_le_tau512
  have hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk xiphos768Params τ cfg br)
      (((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) :=
    kopis_publishedKeySpreadBound_of_sampler xiphos768Params cfg br w (γ := 256) hεSam_nn hSam
  have hbad1 : (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤ ENNReal.ofReal (((2 ^ 923 : ℕ) : ℝ)⁻¹) := by
    refine hbad512.trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 923 : ℕ)),
      ENNReal.ofReal_natCast]
  have hunpub : SeedAvgUnpubSpreadBound cfg
      ((((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos768Params τ)).toReal) :=
    kopis_seedAvgUnpubSpreadBound_of_published xiphos768Params τ cfg br (by positivity) hpub hbad1
  have hbadKey : badPublishedKeyProb cfg (qromAdmissiblePk xiphos768Params τ cfg br) ≤
      ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage (10 ^ 6) br.genMat
          (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal := by
    refine (kopis_badPublishedKeyProb_le xiphos768Params τ cfg br hbad512
      (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 923))).trans ?_
    gcongr
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc ((10 ^ 6 : ℕ) : ℝ) * ((2 ^ 923 : ℕ) : ℝ)⁻¹
        ≤ ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 923 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by norm_num : (10 ^ 6 : ℕ) ≤ 2 ^ 20))
            (by positivity)
      _ = ((2 ^ 903 : ℕ) : ℝ)⁻¹ := by
          rw [show (2 ^ 923 : ℕ) = 2 ^ 20 * 2 ^ 903 by rw [← Nat.pow_add],
            Nat.cast_mul, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos 20).ne'), one_mul]
  exact honest_implicit_hq_ind_cca2_u12_prob_le cfg br A hunpub hpub hbadKey hdfr hfresh

/-- **Kopis-1024 QROM IND-CCA2 + U-12 capstone with spreadness discharged (`M = 10 ^ 6`).**
Same as `kopis768_implicit_hq_spread_discharged_prob_le` for Kopis-1024 (`εBadKey = 2 ^ (-1185) +
genMatDistAdvantage M`). -/
theorem kopis1024_implicit_hq_spread_discharged_prob_le
    {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Matrix := MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring xiphos1024Params cfg br)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εDfr εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ A c,
      letI : Fintype T.FoRand := T.fintypeFoRand
      letI : Nonempty T.FoRand := T.nonemptyFoRand
      samplerDistAdvantage br.genSecret (cbdSecretPMF xiphos1024Params)
        (kopisSpreadVecDist xiphos1024Params A c) ≤ ENNReal.ofReal εSam)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos1024Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
  have hbad512 : (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤ ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [τ]; rw [show (2 * 256 : ℕ) = 512 from rfl]; exact kopis1024_badMat_prob_le_tau512
  have hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk xiphos1024Params τ cfg br)
      (((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) :=
    kopis_publishedKeySpreadBound_of_sampler xiphos1024Params cfg br w (γ := 256) hεSam_nn hSam
  have hbad1 : (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤ ENNReal.ofReal (((2 ^ 1205 : ℕ) : ℝ)⁻¹) := by
    refine hbad512.trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 1205 : ℕ)),
      ENNReal.ofReal_natCast]
  have hunpub : SeedAvgUnpubSpreadBound cfg
      ((((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos1024Params τ)).toReal) :=
    kopis_seedAvgUnpubSpreadBound_of_published xiphos1024Params τ cfg br (by positivity) hpub hbad1
  have hbadKey : badPublishedKeyProb cfg (qromAdmissiblePk xiphos1024Params τ cfg br) ≤
      ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage (10 ^ 6) br.genMat
          (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal := by
    refine (kopis_badPublishedKeyProb_le xiphos1024Params τ cfg br hbad512
      (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 1205))).trans ?_
    gcongr
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc ((10 ^ 6 : ℕ) : ℝ) * ((2 ^ 1205 : ℕ) : ℝ)⁻¹
        ≤ ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 1205 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by norm_num : (10 ^ 6 : ℕ) ≤ 2 ^ 20))
            (by positivity)
      _ = ((2 ^ 1185 : ℕ) : ℝ)⁻¹ := by
          rw [show (2 ^ 1205 : ℕ) = 2 ^ 20 * 2 ^ 1185 by rw [← Nat.pow_add],
            Nat.cast_mul, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos 20).ne'), one_mul]
  exact honest_implicit_hq_ind_cca2_u12_prob_le cfg br A hunpub hpub hbadKey hdfr hfresh

/-- **Kopis-768 linear-in-`δ` QROM capstone with spreadness discharged (`M = 10 ^ 6`).**
Same hypotheses and bounds as `kopis768_implicit_hq_spread_discharged_prob_le`, targeting
`honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le`. -/
theorem kopis768_implicit_hq_goodCoins_spread_discharged_prob_le
    {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Matrix := MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring xiphos768Params cfg br)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εDfr εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ A c,
      letI : Fintype T.FoRand := T.fintypeFoRand
      letI : Nonempty T.FoRand := T.nonemptyFoRand
      samplerDistAdvantage br.genSecret (cbdSecretPMF xiphos768Params)
        (kopisSpreadVecDist xiphos768Params A c) ≤ ENNReal.ofReal εSam)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos768Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqGoodCoinsPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqGoodCoinsPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
  have hbad512 : (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤ ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [τ]; rw [show (2 * 256 : ℕ) = 512 from rfl]; exact kopis768_badMat_prob_le_tau512
  have hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk xiphos768Params τ cfg br)
      (((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) :=
    kopis_publishedKeySpreadBound_of_sampler xiphos768Params cfg br w (γ := 256) hεSam_nn hSam
  have hbad1 : (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤ ENNReal.ofReal (((2 ^ 923 : ℕ) : ℝ)⁻¹) := by
    refine hbad512.trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 923 : ℕ)),
      ENNReal.ofReal_natCast]
  have hunpub : SeedAvgUnpubSpreadBound cfg
      ((((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos768Params τ)).toReal) :=
    kopis_seedAvgUnpubSpreadBound_of_published xiphos768Params τ cfg br (by positivity) hpub hbad1
  have hbadKey : badPublishedKeyProb cfg (qromAdmissiblePk xiphos768Params τ cfg br) ≤
      ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage (10 ^ 6) br.genMat
          (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal := by
    refine (kopis_badPublishedKeyProb_le xiphos768Params τ cfg br hbad512
      (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 923))).trans ?_
    gcongr
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc ((10 ^ 6 : ℕ) : ℝ) * ((2 ^ 923 : ℕ) : ℝ)⁻¹
        ≤ ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 923 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by norm_num : (10 ^ 6 : ℕ) ≤ 2 ^ 20))
            (by positivity)
      _ = ((2 ^ 903 : ℕ) : ℝ)⁻¹ := by
          rw [show (2 ^ 923 : ℕ) = 2 ^ 20 * 2 ^ 903 by rw [← Nat.pow_add],
            Nat.cast_mul, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos 20).ne'), one_mul]
  exact honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le cfg br A hunpub hpub hbadKey hdfr hfresh

/-- **Kopis-1024 linear-in-`δ` QROM capstone with spreadness discharged (`M = 10 ^ 6`).**
Same as `kopis768_implicit_hq_goodCoins_spread_discharged_prob_le` for Kopis-1024
(`εBadKey = 2 ^ (-1185) + genMatDistAdvantage M`). -/
theorem kopis1024_implicit_hq_goodCoins_spread_discharged_prob_le
    {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Matrix := MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring xiphos1024Params cfg br)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εDfr εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ A c,
      letI : Fintype T.FoRand := T.fintypeFoRand
      letI : Nonempty T.FoRand := T.nonemptyFoRand
      samplerDistAdvantage br.genSecret (cbdSecretPMF xiphos1024Params)
        (kopisSpreadVecDist xiphos1024Params A c) ≤ ENNReal.ofReal εSam)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos1024Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqGoodCoinsPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqGoodCoinsPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
  have hbad512 : (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤ ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [τ]; rw [show (2 * 256 : ℕ) = 512 from rfl]; exact kopis1024_badMat_prob_le_tau512
  have hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk xiphos1024Params τ cfg br)
      (((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) :=
    kopis_publishedKeySpreadBound_of_sampler xiphos1024Params cfg br w (γ := 256) hεSam_nn hSam
  have hbad1 : (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤ ENNReal.ofReal (((2 ^ 1205 : ℕ) : ℝ)⁻¹) := by
    refine hbad512.trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 1205 : ℕ)),
      ENNReal.ofReal_natCast]
  have hunpub : SeedAvgUnpubSpreadBound cfg
      ((((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos1024Params τ)).toReal) :=
    kopis_seedAvgUnpubSpreadBound_of_published xiphos1024Params τ cfg br (by positivity) hpub hbad1
  have hbadKey : badPublishedKeyProb cfg (qromAdmissiblePk xiphos1024Params τ cfg br) ≤
      ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage (10 ^ 6) br.genMat
          (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal := by
    refine (kopis_badPublishedKeyProb_le xiphos1024Params τ cfg br hbad512
      (ENNReal.inv_ne_top.mpr (natCast_two_pow_ne_zero 1205))).trans ?_
    gcongr
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    calc ((10 ^ 6 : ℕ) : ℝ) * ((2 ^ 1205 : ℕ) : ℝ)⁻¹
        ≤ ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 1205 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by norm_num : (10 ^ 6 : ℕ) ≤ 2 ^ 20))
            (by positivity)
      _ = ((2 ^ 1185 : ℕ) : ℝ)⁻¹ := by
          rw [show (2 ^ 1205 : ℕ) = 2 ^ 20 * 2 ^ 1185 by rw [← Nat.pow_add],
            Nat.cast_mul, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos 20).ne'), one_mul]
  exact honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le cfg br A hunpub hpub hbadKey hdfr hfresh

end QromDischarge

/-! ## Section 6: Classical-ROM (`UnifiedROM`) admissible-key spread discharge -/

section ClassicalRomDischarge

/-- Clamped Kopis `MKeyPkeScheme`: matches `kopisMKeyPkeScheme` on every admissible matrix and
switches `encU` to the CBD-injective embedding `vecMap (castQP P) s'` on bad matrices. -/
noncomputable def clampKopisPke (P : XiphosParams) (codec : KopisCodec P)
    (τ : ℝ≥0∞) (keyDist encDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MKeyPkeScheme (VecR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.q) P.n P.ℓ)
      (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (PolyT P) (PolyT P) (Bytes 32) where
  keyCfg := (kopisMKeyPkeScheme P keyDist encDist).keyCfg
  encSecretDist := (kopisMKeyPkeScheme P keyDist encDist).encSecretDist
  encU A s' :=
    letI : Decidable (admissibleKopisMat P τ A) := Classical.propDecidable _
    if admissibleKopisMat P τ A then compressToR10 P (matVecMul A s')
    else vecMap (castQP P) s'
  encMask := (kopisMKeyPkeScheme P keyDist encDist).encMask
  maskMsg mask m :=
    (kopisMKeyPkeScheme P keyDist encDist).maskMsg mask (codec.deserializeMsg m)
  maskMsg_bijective m :=
    (kopisMKeyPkeScheme P keyDist encDist).maskMsg_bijective (codec.deserializeMsg m)

/-- Clamped `XiphosAlg` matching `alg` on every field except `pkeEncrypt`, which switches to
`clampKopisPke` on bad matrices `¬ admissibleKopisMat P τ (genMat pk.seed)`. -/
noncomputable def clampKopisAlg
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    {T : XiphosTypes}
    (hMsgT : T.Msg = Bytes 32) (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (alg : XiphosAlg T)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ) : XiphosAlg T where
  derivePk := alg.derivePk
  pkSeed := alg.pkSeed
  pkSeed_derivePk := alg.pkSeed_derivePk
  pkeEncrypt r pk m :=
    letI : Decidable (admissibleKopisMat P τ (genMat (alg.pkSeed pk))) := Classical.propDecidable _
    if admissibleKopisMat P τ (genMat (alg.pkSeed pk)) then alg.pkeEncrypt r pk m
    else
      let vecB := (codec.deserializePk (cast hPkT pk)).1
      let s' := genSecret r
      let u := vecMap (castQP P) s'
      let cm := kopisMaskMsg P (compressToRT P (vecDot vecB (vecMap (castQP P) s')))
        (codec.deserializeMsg (cast hMsgT m))
      cast hCtT.symm (kopisEncodeCt P codec (u, cm))
  pkeDecrypt := alg.pkeDecrypt
  kaAgree := alg.kaAgree
  aeadEncrypt := alg.aeadEncrypt
  aeadDecrypt := alg.aeadDecrypt
  extractDiv := alg.extractDiv
  checkNote := alg.checkNote
  zeroDiv := alg.zeroDiv

/-- Clamped `UnifiedConfig` preserving `encodePk_roundProd` and `encodeCt_encrypt` identically
while discharging `hSpread` unconditionally for all `pk : T.Pk`. -/
noncomputable def clampKopisUnifiedConfig
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    (T : XiphosTypes)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (ucfg : UnifiedConfig T
      (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P) (PolyT P) (10 ^ 6))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).encrypt
          A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b = cast hPkT.symm (kopisEncodePk P codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P codec ct)) :
    UnifiedConfig T
      (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P) (PolyT P) (10 ^ 6) :=
  letI : DecidablePred (admissibleKopisMat P τ) := fun _ => Classical.propDecidable _
  { cfg :=
      { pke :=
          { keyCfg := ucfg.cfg.pke.keyCfg
            encSecretDist := cbdSecretPMF P
            encU := fun A s' =>
              if admissibleKopisMat P τ A then compressToR10 P (matVecMul A s')
              else vecMap (castQP P) s'
            encMask := (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).encMask
            maskMsg := fun mask m =>
              (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).maskMsg
                mask (cast hMsgT m)
            maskMsg_bijective := fun m =>
              (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).maskMsg_bijective
                (cast hMsgT m) }
        genMat := ucfg.cfg.genMat
        genSecret := ucfg.cfg.genSecret
        alg := clampKopisAlg P codec τ hMsgT hPkT hCtT ucfg.cfg.alg ucfg.cfg.genMat ucfg.cfg.genSecret
        encodePk := ucfg.cfg.encodePk
        encodeCt := ucfg.cfg.encodeCt
        diversifiers := ucfg.cfg.diversifiers
        challengeIdx := ucfg.cfg.challengeIdx
        ivkC := ucfg.cfg.ivkC
        epkStar := ucfg.cfg.epkStar
        pt0 := ucfg.cfg.pt0
        pt1 := ucfg.cfg.pt1 }
    encodePk_roundProd := ucfg.encodePk_roundProd
    encodeCt_encrypt := by
      intro s rho r m
      dsimp only [clampKopisAlg, MKeyPkeScheme.encrypt]
      rw [ucfg.cfg.alg.pkSeed_derivePk]
      by_cases hadm : admissibleKopisMat P τ (ucfg.cfg.genMat rho)
      · rw [ite_eq_left hadm, ite_eq_left hadm]
        have h1 := ucfg.encodeCt_encrypt s rho r m
        change ucfg.cfg.encodeCt (ucfg.cfg.pke.encrypt (ucfg.cfg.genMat rho)
          (ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat rho) s) (ucfg.cfg.genSecret r) m) = _ at h1
        rw [hEnc] at h1
        exact h1
      · rw [ite_eq_right hadm, ite_eq_right hadm, hEncCt]
        have hpk : cast hPkT (ucfg.cfg.alg.derivePk s rho) =
            kopisEncodePk P codec (cast hSeedT rho)
              (ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat rho) s) := by
          rw [← ucfg.encodePk_roundProd s rho, hEncPk, cast_cast, cast_eq]
        rw [hpk]; dsimp only [kopisEncodePk]
        rw [codec.deserializePk_serializePk]
        rfl
    diversifiers_injective := ucfg.diversifiers_injective }

/-- **Unconditional `hSpread` on `clampKopisAlg`** for all `pk : T.Pk` (including degenerate
`⟨0, 0⟩` and `idMat`), assuming the `(A, c)`-indexed and embedding sampler bounds. -/
theorem kopis_clamp_hSpread
    (P : XiphosParams) (codec : KopisCodec P)
    {T : XiphosTypes}
    (hMsgT : T.Msg = Bytes 32) (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (alg : XiphosAlg T)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ)
    {k : ℕ} (hμp : P.μ < P.p) (hk : 256 ≤ k)
    (hmin : ∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹)
    (hSamVec : ∀ A c,
      samplerDistAdvantage genSecret (cbdSecretPMF P) (kopisSpreadVecDist P A c) ≤
        ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    (hSamEmb : ∀ c,
      samplerDistAdvantage genSecret (cbdSecretPMF P) (kopisSpreadEmbedDist P c) ≤
        ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    (hEnc_ct : ∀ r pk m,
      (codec.deserializeCt (cast hCtT (alg.pkeEncrypt r pk m))).vecBPrime =
        compressToR10 P (matVecMul (genMat (alg.pkSeed pk)) (genSecret r))) :
    ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure
        {r | (clampKopisAlg P codec ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
          hMsgT hPkT hCtT alg genMat genSecret).pkeEncrypt r pk m' = ct} ≤
        ((2 ^ 255 : ℕ) : ℝ≥0∞)⁻¹ := by
  intro pk m' ct
  let c : VecR (ZMod P.p) P.n P.ℓ := (codec.deserializeCt (cast hCtT ct)).vecBPrime
  have hmeas_eq (f : T.FoRand → VecR (ZMod P.p) P.n P.ℓ) :
      (uniform T.FoRand).toOuterMeasure {r | f r = c} =
        ((uniform T.FoRand).map fun r => decide (f r = c)) true := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun r => by
      by_cases h : f r = c
      · simp only [Set.indicator_of_mem (show r ∈ {r | f r = c} from h), h, decide_true, ↓reduceIte]
      · simp only [Set.indicator_of_notMem (show r ∉ {r | f r = c} from h), h, decide_false,
          Bool.true_eq_false, ↓reduceIte]
  by_cases hadm : admissibleKopisMat P ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ (genMat (alg.pkSeed pk))
  · have hsub : {r | (clampKopisAlg P codec ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
        hMsgT hPkT hCtT alg genMat genSecret).pkeEncrypt r pk m' = ct} ⊆
        {r | compressToR10 P (matVecMul (genMat (alg.pkSeed pk)) (genSecret r)) = c} := by
      intro r hr
      change (@ite T.Ct _ (Classical.propDecidable _) _ _) = ct at hr
      rw [ite_eq_left hadm] at hr
      exact (hEnc_ct r pk m').symm.trans (congrArg (fun x => (codec.deserializeCt (cast hCtT x)).vecBPrime) hr)
    exact ((uniform T.FoRand).toOuterMeasure.mono hsub).trans
      ((hmeas_eq _).trans_le ((kopis_seeded_vecBPrime_prob_le P genSecret
        (γ := 256) (by simpa only [show (2 * 256 : ℕ) = 512 from rfl] using hadm) c).trans
        ((add_le_add_right (hSamVec _ c) _).trans_eq (inv_pow_add_self (by decide)))))
  · have hsub : {r | (clampKopisAlg P codec ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
        hMsgT hPkT hCtT alg genMat genSecret).pkeEncrypt r pk m' = ct} ⊆
        {r | vecMap (castQP P) (genSecret r) = c} := by
      intro r hr
      change (@ite T.Ct _ (Classical.propDecidable _) _ _) = ct at hr
      rw [ite_eq_right hadm] at hr
      have hcast := congrArg (fun x => (codec.deserializeCt (cast hCtT x)).vecBPrime) hr
      simp only [cast_cast, cast_eq, kopisEncodeCt, codec.deserializeCt_serializeCt] at hcast
      exact hcast
    refine ((uniform T.FoRand).toOuterMeasure.mono hsub).trans ((hmeas_eq _).trans_le ?_)
    have h1 : ((uniform T.FoRand).map fun r =>
        decide (vecMap (castQP P) (genSecret r) = c)) true =
        (((uniform T.FoRand).map genSecret).bind (kopisSpreadEmbedDist P c)) true := by
      rw [PMF.bind_apply]
      simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun r => ?_
      rw [tsum_eq_single (genSecret r)]
      · rw [ite_eq_left rfl]; dsimp only [kopisSpreadEmbedDist]; rw [PMF.pure_apply]
        by_cases h : vecMap (castQP P) (genSecret r) = c
        · rw [ite_eq_left (decide_eq_true h).symm, ite_eq_left (decide_eq_true h).symm, mul_one]
        · rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h]), mul_zero]
      · intro s' hs'; rw [ite_eq_right hs', zero_mul]
    have h2 : ((cbdSecretPMF P).bind (kopisSpreadEmbedDist P c)) true =
        (cbdSecretPMF P).map (vecMap (castQP P)) c := by
      rw [PMF.bind_apply, PMF.map_apply]
      exact tsum_congr fun s' => by
        dsimp only [kopisSpreadEmbedDist]; rw [PMF.pure_apply]
        by_cases h : vecMap (castQP P) s' = c
        · rw [ite_eq_left (decide_eq_true h).symm, ite_eq_left h.symm, mul_one]
        · rw [ite_eq_right (by simp [h]), ite_eq_right (fun hc => h hc.symm), mul_zero]
    rw [h1]
    exact (le_add_pmfDist _ _).trans
      ((add_le_add (h2 ▸ (kopis_castQP_target_prob_le P hμp hmin c).trans
          (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by omega) hk)))
        (hSamEmb c)).trans_eq (inv_pow_add_self (by decide)))

/-- `pkeMaxKeyDfr` on `clampKopisAlg` exceeds `pkeMaxKeyDfr` on `alg` by at most `M * εBadSingle`. -/
theorem kopis_clamp_hDFR_le
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    {T : XiphosTypes} {M : ℕ}
    (hMsgT : T.Msg = Bytes 32) (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (alg : XiphosAlg T)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ)
    (secretDist : PMF T.SecretVec) (divs : Fin M → T.Div)
    {δ_DFR εBadMat : ℝ≥0∞}
    (hDFR : ∑' s, secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr alg s (fun j => (divs j, alg.derivePk s (rho j))) ≤ δ_DFR)
    (hbadMat : (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
        {A | ¬ admissibleKopisMat P τ A} ≤ εBadMat) :
    let clampAlg := clampKopisAlg P codec τ hMsgT hPkT hCtT alg genMat genSecret
    ∑' s, secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr clampAlg s (fun j => (divs j, clampAlg.derivePk s (rho j))) ≤
      δ_DFR + ((M : ℝ≥0∞) * εBadMat +
        genMatDistAdvantage M genMat (kopisBadMatMultiDist P M τ)) := by
  intro clampAlg
  let Sbad : Set (Fin M → T.Seed) :=
    {rho | ∃ j : Fin M, ¬ admissibleKopisMat P τ (genMat (rho j))}
  have hle_pt : ∀ (s : T.SecretVec) (rho : Fin M → T.Seed),
      pkeMaxKeyDfr clampAlg s (fun j => (divs j, clampAlg.derivePk s (rho j))) ≤
        pkeMaxKeyDfr alg s (fun j => (divs j, alg.derivePk s (rho j))) +
        Set.indicator Sbad (fun _ => (1 : ℝ≥0∞)) rho := by
    intro s rho
    by_cases hbad : ∃ j : Fin M, ¬ admissibleKopisMat P τ (genMat (rho j))
    · rw [Set.indicator_of_mem (show rho ∈ Sbad from hbad)]
      refine le_trans ?_ le_add_self
      exact iSup_le fun j => iSup_le fun m' =>
        ((uniform T.FoRand).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
          (by change (uniform T.FoRand).toOuterMeasure Set.univ = 1
              rw [PMF.toOuterMeasure_apply]
              simpa only [Set.indicator_univ] using (uniform T.FoRand).tsum_coe)
    · rw [Set.indicator_of_notMem (show rho ∉ Sbad from hbad), add_zero]
      push Not at hbad
      refine iSup_le fun j => iSup_le fun m' => ?_
      have heq_set : {r | clampAlg.pkeDecrypt s (clampAlg.pkeEncrypt r (clampAlg.derivePk s (rho j)) m') ≠ m'} =
          {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m') ≠ m'} := by
        ext r; dsimp only [Set.mem_ofPred_eq, clampAlg, clampKopisAlg]
        simp only [alg.pkSeed_derivePk, hbad j, ↓reduceIte]
      rw [heq_set]
      exact pke_fail_prob_le_maxKeyDfr alg s (fun j => (divs j, alg.derivePk s (rho j))) j m'
  have hbad_avg : ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
      Set.indicator Sbad (fun _ => (1 : ℝ≥0∞)) rho ≤
      (M : ℝ≥0∞) * εBadMat + genMatDistAdvantage M genMat (kopisBadMatMultiDist P M τ) := by
    have heq : (∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        Set.indicator Sbad (fun _ => (1 : ℝ≥0∞)) rho) =
        (uniform (Fin M → T.Seed)).toOuterMeasure Sbad := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun rho => by
        by_cases h : rho ∈ Sbad
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    rw [heq]
    exact (kopis_badMat_multi_genMat_prob_le P M genMat τ).trans
      (add_le_add_left (mul_le_mul_right hbadMat _) _)
  calc ∑' s, secretDist s * ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
          pkeMaxKeyDfr clampAlg s (fun j => (divs j, clampAlg.derivePk s (rho j)))
      ≤ ∑' s, secretDist s *
          ((∑' rho, (uniform (Fin M → T.Seed)) rho *
              pkeMaxKeyDfr alg s (fun j => (divs j, alg.derivePk s (rho j)))) +
            ∑' rho, (uniform (Fin M → T.Seed)) rho *
              Set.indicator Sbad (fun _ => (1 : ℝ≥0∞)) rho) :=
        ENNReal.tsum_le_tsum fun s => mul_le_mul_right (by
          rw [← ENNReal.tsum_add]
          exact ENNReal.tsum_le_tsum fun rho => by rw [← mul_add]; exact mul_le_mul_right (hle_pt s rho) _) _
    _ = (∑' s, secretDist s * ∑' rho, (uniform (Fin M → T.Seed)) rho *
            pkeMaxKeyDfr alg s (fun j => (divs j, alg.derivePk s (rho j)))) +
          ∑' rho, (uniform (Fin M → T.Seed)) rho *
            Set.indicator Sbad (fun _ => (1 : ℝ≥0∞)) rho := by
        simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, secretDist.tsum_coe, one_mul]
    _ ≤ _ := add_le_add hDFR hbad_avg

/-- Log invariant asserting that every `.H_div` answer recorded in `log` expands to an
admissible Kopis matrix. -/
def GoodDivLog {T : XiphosTypes} (P : XiphosParams) (τ : ℝ≥0∞)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ) (log : (xiphosOracleSpec T).Log) : Prop :=
  ∀ t rho, ⟨⟨.H_div, t⟩, rho⟩ ∈ log → admissibleKopisMat P τ (genMat rho)

/-- Monotonicity of `¬ GoodDivLog` under `MultiOracleComp.runRandom`: once a bad `.H_div` answer
is in `log`, every output state of `c.runRandom log` violates `GoodDivLog`. -/
private theorem runRandom_not_goodDivLog_eq_one {T : XiphosTypes} {α : Type}
    (P : XiphosParams) (τ : ℝ≥0∞) (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (c : MultiOracleComp (xiphosOracleSpec T) α) {log : (xiphosOracleSpec T).Log}
    (hbad : ¬ GoodDivLog P τ genMat log) :
    (c.runRandom log).toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro y hy hgood
  exact hbad fun t rho hm => hgood t rho (runRandom_log_subset hy hm)

/-- Single oracle-query coupling step against `GoodDivLog`. -/
private theorem pmfDist_query_goodDiv_step {T : XiphosTypes}
    (P : XiphosParams) (τ : ℝ≥0∞) (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
    (k₁ k₂ : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool)
    (log : (xiphosOracleSpec T).Log) (hlog : GoodDivLog P τ genMat log)
    (hk : ∀ r log', GoodDivLog P τ genMat log' →
      pmfDist (((k₁ r).runRandom log').map Prod.fst) (((k₂ r).runRandom log').map Prod.fst) ≤
        ((k₁ r).runRandom log').toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}) :
    pmfDist (((MultiOracleComp.query i t k₁).runRandom log).map Prod.fst)
      (((MultiOracleComp.query i t k₂).runRandom log).map Prod.fst) ≤
    ((MultiOracleComp.query i t k₁).runRandom log).toOuterMeasure
      {y | ¬ GoodDivLog P τ genMat y.2} := by
  simp only [MultiOracleComp.runRandom]
  cases hlook : log.dlookup ⟨i, t⟩ with
  | some r => exact hk r log hlog
  | none =>
    simp only [PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    refine pmfDist_bind_le' (uniform ((xiphosOracleSpec T).range i)) _ _ _ fun r _ => ?_
    by_cases hgood : GoodDivLog P τ genMat (⟨⟨i, t⟩, r⟩ :: log)
    · exact hk r _ hgood
    · rw [runRandom_not_goodDivLog_eq_one P τ genMat (k₁ r) hgood]
      exact pmfDist_le_one _ _

/-- Bind coupling lemma against `GoodDivLog`: any shared prefix `pref` preserves the coupling
bound from its continuations. -/
private theorem runRandom_bind_goodDiv_coupling_le {T : XiphosTypes} {α : Type}
    (P : XiphosParams) (τ : ℝ≥0∞) (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (pref : MultiOracleComp (xiphosOracleSpec T) α)
    (k₁ k₂ : α → MultiOracleComp (xiphosOracleSpec T) Bool)
    (log : (xiphosOracleSpec T).Log) (hlog : GoodDivLog P τ genMat log)
    (hk : ∀ a log', GoodDivLog P τ genMat log' →
      pmfDist (((k₁ a).runRandom log').map Prod.fst) (((k₂ a).runRandom log').map Prod.fst) ≤
        ((k₁ a).runRandom log').toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}) :
    pmfDist (((pref >>= k₁).runRandom log).map Prod.fst)
      (((pref >>= k₂).runRandom log).map Prod.fst) ≤
    ((pref >>= k₁).runRandom log).toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2} := by
  induction pref generalizing log with
  | pure a => exact hk a log hlog
  | query i t k ih =>
    exact pmfDist_query_goodDiv_step P τ genMat i t (fun r => k r >>= k₁) (fun r => k r >>= k₂)
      log hlog fun r log' hlog' => ih r log' hlog'

/-- `decapU12Game0Comp` coupling between `alg` and `clampKopisAlg` under `GoodDivLog`. -/
private theorem decapU12Game0Comp_clamp_coupling_le {T : XiphosTypes}
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    (hMsgT : T.Msg = Bytes 32) (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (alg : XiphosAlg T)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk)
    (q : DecapQuery T)
    (k₁ k₂ : U12Outcome T.Note → MultiOracleComp (xiphosOracleSpec T) Bool)
    (log : (xiphosOracleSpec T).Log) (hlog : GoodDivLog P τ genMat log)
    (hk : ∀ out log', GoodDivLog P τ genMat log' →
      pmfDist (((k₁ out).runRandom log').map Prod.fst)
        (((k₂ out).runRandom log').map Prod.fst) ≤
      ((k₁ out).runRandom log').toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}) :
    let clampAlg := clampKopisAlg P codec τ hMsgT hPkT hCtT alg genMat genSecret
    pmfDist (((decapU12Game0Comp alg s matSeed z ivkC q >>= k₁).runRandom log).map Prod.fst)
      (((decapU12Game0Comp clampAlg s matSeed z ivkC q >>= k₂).runRandom log).map Prod.fst) ≤
    ((decapU12Game0Comp alg s matSeed z ivkC q >>= k₁).runRandom log).toOuterMeasure
      {y | ¬ GoodDivLog P τ genMat y.2} := by
  intro clampAlg
  dsimp only [decapU12Game0Comp, clampAlg, clampKopisAlg]
  refine pmfDist_query_goodDiv_step P τ genMat _ _ _ _ log hlog fun cth l1 hl1 => ?_
  refine pmfDist_query_goodDiv_step P τ genMat _ _ _ _ l1 hl1 fun ssX l2 hl2 => ?_
  refine pmfDist_query_goodDiv_step P τ genMat _ _ _ _ l2 hl2 fun dummyMs l3 hl3 => ?_
  refine pmfDist_query_goodDiv_step P τ genMat _ _ _ _ l3 hl3 fun kEnc l4 hl4 => ?_
  cases hpt : alg.aeadDecrypt kEnc q.aeadCt with
  | none =>
    simp only [hpt, MultiOracleComp.bind]
    refine pmfDist_query_goodDiv_step P τ genMat .H_div _ _ _ l4 hl4 fun rhoD l5 hl5 => ?_
    refine pmfDist_query_goodDiv_step P τ genMat .H_pk _ _ _ l5 hl5 fun pkhD l6 hl6 => ?_
    refine pmfDist_query_goodDiv_step P τ genMat .H_FO _ _ _ l6 hl6 fun rPrime l7 hl7 => ?_
    exact hk .botStage1 l7 hl7
  | some pt =>
    simp only [hpt, MultiOracleComp.bind]
    let t := (matSeed, alg.extractDiv pt)
    let tail₁ : T.Seed → T.PkHash → T.FoRand → MultiOracleComp (xiphosOracleSpec T) Bool :=
      fun rhoD _ rPrime =>
        (if q.ctX = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) (alg.pkeDecrypt s q.ctX)
          then match alg.checkNote ivkC q.epk pt with
            | none => MultiOracleComp.pure .botStage2
            | some n => MultiOracleComp.pure (.note n)
          else MultiOracleComp.pure .botStage1).bind k₁
    let tail₂ : T.Seed → T.PkHash → T.FoRand → MultiOracleComp (xiphosOracleSpec T) Bool :=
      fun rhoD _ rPrime =>
        (if q.ctX = (clampKopisAlg P codec τ hMsgT hPkT hCtT alg genMat genSecret).pkeEncrypt
            rPrime (alg.derivePk s rhoD) (alg.pkeDecrypt s q.ctX)
          then match alg.checkNote ivkC q.epk pt with
            | none => MultiOracleComp.pure .botStage2
            | some n => MultiOracleComp.pure (.note n)
          else MultiOracleComp.pure .botStage1).bind k₂
    change pmfDist (((MultiOracleComp.query .H_div t fun rhoD =>
        .query .H_pk (alg.derivePk s rhoD) fun pkhD =>
        .query .H_FO (alg.pkeDecrypt s q.ctX, pkhD) (tail₁ rhoD pkhD)).runRandom l4).map Prod.fst)
        (((MultiOracleComp.query .H_div t fun rhoD =>
          .query .H_pk (alg.derivePk s rhoD) fun pkhD =>
          .query .H_FO (alg.pkeDecrypt s q.ctX, pkhD) (tail₂ rhoD pkhD)).runRandom l4).map Prod.fst) ≤
      ((MultiOracleComp.query .H_div t fun rhoD =>
        .query .H_pk (alg.derivePk s rhoD) fun pkhD =>
        .query .H_FO (alg.pkeDecrypt s q.ctX, pkhD) (tail₁ rhoD pkhD)).runRandom l4).toOuterMeasure
        {y | ¬ GoodDivLog P τ genMat y.2}
    have hleaf : ∀ (rhoD : T.Seed) (pkhD : T.PkHash) (rPrime : T.FoRand)
        (l7 : (xiphosOracleSpec T).Log),
        admissibleKopisMat P τ (genMat rhoD) → GoodDivLog P τ genMat l7 →
        pmfDist (((tail₁ rhoD pkhD rPrime).runRandom l7).map Prod.fst)
          (((tail₂ rhoD pkhD rPrime).runRandom l7).map Prod.fst) ≤
        ((tail₁ rhoD pkhD rPrime).runRandom l7).toOuterMeasure
          {y | ¬ GoodDivLog P τ genMat y.2} := fun rhoD pkhD rPrime l7 hadm hl7 => by
      dsimp only [tail₁, tail₂]
      have henc : (clampKopisAlg P codec τ hMsgT hPkT hCtT alg genMat genSecret).pkeEncrypt
            rPrime (alg.derivePk s rhoD) (alg.pkeDecrypt s q.ctX) =
          alg.pkeEncrypt rPrime (alg.derivePk s rhoD) (alg.pkeDecrypt s q.ctX) := by
        dsimp only [clampKopisAlg]; simp only [alg.pkSeed_derivePk, hadm, ↓reduceIte]
      rw [henc]
      split_ifs
      · cases alg.checkNote ivkC q.epk pt <;> exact hk _ l7 hl7
      · exact hk .botStage1 l7 hl7
    have hdiv_step : ∀ (f₁ f₂ : T.Seed → MultiOracleComp (xiphosOracleSpec T) Bool),
        (∀ rhoD l5, admissibleKopisMat P τ (genMat rhoD) → GoodDivLog P τ genMat l5 →
          pmfDist (((f₁ rhoD).runRandom l5).map Prod.fst) (((f₂ rhoD).runRandom l5).map Prod.fst) ≤
            ((f₁ rhoD).runRandom l5).toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}) →
        pmfDist (((MultiOracleComp.query .H_div t f₁).runRandom l4).map Prod.fst)
          (((MultiOracleComp.query .H_div t f₂).runRandom l4).map Prod.fst) ≤
        ((MultiOracleComp.query .H_div t f₁).runRandom l4).toOuterMeasure
          {y | ¬ GoodDivLog P τ genMat y.2} := fun f₁ f₂ hf => by
      simp only [MultiOracleComp.runRandom]
      cases hlook : l4.dlookup ⟨.H_div, t⟩ with
      | some rhoD => exact hf rhoD l4 (hl4 t rhoD (List.of_mem_dlookup hlook)) hl4
      | none =>
        simp only [PMF.map_bind, PMF.toOuterMeasure_bind_apply]
        refine pmfDist_bind_le' (uniform T.Seed) _ _ _ fun rhoD _ => ?_
        by_cases hadm : admissibleKopisMat P τ (genMat rhoD)
        · exact hf rhoD _ hadm fun t' r' hm => by
            rcases List.mem_cons.mp hm with h | h
            · cases h; exact hadm
            · exact hl4 t' r' h
        · have hbad : ¬ GoodDivLog P τ genMat (⟨⟨.H_div, t⟩, rhoD⟩ :: l4) := fun h =>
            hadm (h t rhoD List.mem_cons_self)
          rw [runRandom_not_goodDivLog_eq_one P τ genMat _ hbad]
          exact pmfDist_le_one _ _
    refine hdiv_step _ _ fun rhoD l5 hadm hl5 => ?_
    refine pmfDist_query_goodDiv_step P τ genMat .H_pk _ _ _ l5 hl5 fun pkhD l6 hl6 => ?_
    refine pmfDist_query_goodDiv_step P τ genMat .H_FO _ _ _ l6 hl6 fun rPrime l7 hl7 =>
      hleaf rhoD pkhD rPrime l7 hadm hl7

/-- `compileCcaGame0` coupling between `alg` and `clampKopisAlg` under `GoodDivLog`. -/
private theorem compileCcaGame0_clamp_coupling_le {T : XiphosTypes}
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    (hMsgT : T.Msg = Bytes 32) (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (alg : XiphosAlg T)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ)
    (s : T.SecretVec) (matSeed z : T.Seed) (ivkC : T.ClassicalIvk)
    (challenge : DecapQuery T)
    (A : CcaAdversary T Bool) (log : (xiphosOracleSpec T).Log)
    (hlog : GoodDivLog P τ genMat log) :
    let clampAlg := clampKopisAlg P codec τ hMsgT hPkT hCtT alg genMat genSecret
    pmfDist (((compileCcaGame0 alg s matSeed z ivkC challenge A).runRandom log).map Prod.fst)
      (((compileCcaGame0 clampAlg s matSeed z ivkC challenge A).runRandom log).map Prod.fst) ≤
    ((compileCcaGame0 alg s matSeed z ivkC challenge A).runRandom log).toOuterMeasure
      {y | ¬ GoodDivLog P τ genMat y.2} := by
  intro clampAlg
  induction A generalizing log with
  | pure a => simp [compileCcaGame0, pmfDist_self]
  | roQuery i t k ih =>
    exact pmfDist_query_goodDiv_step P τ genMat i t _ _ log hlog fun r log' hlog' =>
      ih r log' hlog'
  | decQuery dq k ih =>
    dsimp only [compileCcaGame0]
    split_ifs
    · exact ih .botStage1 log hlog
    · exact decapU12Game0Comp_clamp_coupling_le P codec τ hMsgT hPkT hCtT alg genMat genSecret
        s matSeed z ivkC dq _ _ log hlog fun out log' hlog' => ih out log' hlog'

/-- Helper: single-query `QueryBound` step with explicit target budget `q'`. -/
private theorem qb_query_le {T : XiphosTypes} {α : Type} {i : XiphosOracleId}
    {t : (xiphosOracleSpec T).domain i}
    {k : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) α}
    {q q' : XiphosOracleId → ℕ}
    (hk : ∀ r, (k r).QueryBound q) (hi : q i + 1 ≤ q' i) (ho : ∀ j, j ≠ i → q j ≤ q' j) :
    (MultiOracleComp.query i t k).QueryBound q' :=
  (MultiOracleComp.QueryBound.query hk).mono fun j => by
    by_cases hj : j = i
    · subst hj; simpa [Function.update] using hi
    · simpa [Function.update, hj] using ho j hj

/-- `compileCcaGame0` satisfies `QueryBound (fun j => qRO j + qD)`. -/
private theorem compileCcaGame0_queryBound_add {T : XiphosTypes}
    (alg : XiphosAlg T) (s : T.SecretVec) (matSeed z : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) {α : Type}
    {A : CcaAdversary T α} {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaQueryBound A qRO qD) :
    (compileCcaGame0 alg s matSeed z ivkC challenge A).QueryBound (fun j => qRO j + qD) := by
  induction hq with
  | pure a qRO qD => exact (MultiOracleComp.QueryBound.pure a _).mono fun _ => Nat.zero_le _
  | @roQuery i t k qRO qD _ ih =>
    exact qb_query_le ih (by simp [Function.update]) fun j hj => by simp [Function.update, hj]
  | @decQuery dq k qRO qD _ ih =>
    dsimp only [compileCcaGame0]
    split_ifs
    · exact (ih .botStage1).mono fun j => by omega
    · let q0 : XiphosOracleId → ℕ := fun _ => 0
      let qF : XiphosOracleId → ℕ := fun i => if i = .H_FO then 1 else 0
      let qPF : XiphosOracleId → ℕ := fun i => if i = .H_pk ∨ i = .H_FO then 1 else 0
      let qDPF : XiphosOracleId → ℕ := fun i => if i = .H_div ∨ i = .H_pk ∨ i = .H_FO then 1 else 0
      let qKDPF : XiphosOracleId → ℕ := fun i =>
        if i = .H_KDF ∨ i = .H_div ∨ i = .H_pk ∨ i = .H_FO then 1 else 0
      let qFKDPF : XiphosOracleId → ℕ := fun i =>
        if i = .H_fb ∨ i = .H_KDF ∨ i = .H_div ∨ i = .H_pk ∨ i = .H_FO then 1 else 0
      let qSFKDPF : XiphosOracleId → ℕ := fun i =>
        if i = .H_ss ∨ i = .H_fb ∨ i = .H_KDF ∨ i = .H_div ∨ i = .H_pk ∨ i = .H_FO then 1 else 0
      let q1 : XiphosOracleId → ℕ := fun _ => 1
      have hd : (decapU12Game0Comp alg s matSeed z ivkC dq).QueryBound q1 := by
        unfold decapU12Game0Comp
        refine qb_query_le (q := qSFKDPF) (fun _ =>
          qb_query_le (q := qFKDPF) (fun _ =>
            qb_query_le (q := qKDPF) (fun _ =>
              qb_query_le (q := qDPF) (fun _ => ?_) (by decide) (fun j _ => by cases j <;> decide))
              (by decide) (fun j _ => by cases j <;> decide))
            (by decide) (fun j _ => by cases j <;> decide))
          (by decide) (fun j _ => by cases j <;> decide)
        refine qb_query_le (q := qPF) (fun _ =>
          qb_query_le (q := qF) (fun _ =>
            qb_query_le (q := q0) (fun _ => ?_)
              (by decide) (fun j _ => by cases j <;> decide))
            (by decide) (fun j _ => by cases j <;> decide))
          (by decide) (fun j _ => by cases j <;> decide)
        cases alg.aeadDecrypt _ _ with
        | none => exact MultiOracleComp.QueryBound.pure _ q0
        | some pt =>
          dsimp only
          split_ifs
          · cases alg.checkNote _ _ _ <;> exact MultiOracleComp.QueryBound.pure _ q0
          · exact MultiOracleComp.QueryBound.pure _ q0
      exact (hd.bind fun out => ih out).mono fun j => by dsimp only [q1]; omega

/-- For any `MultiOracleComp` running from an initially admissible log, the probability that any
`.H_div` answer in the final log fails `admissibleKopisMat` is at most `q .H_div * εBadSingle`. -/
private theorem runRandom_badDiv_prob_le {T : XiphosTypes} {α : Type}
    (P : XiphosParams) (τ : ℝ≥0∞)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    {c : MultiOracleComp (xiphosOracleSpec T) α} {q : XiphosOracleId → ℕ}
    (hq : c.QueryBound q) {log : (xiphosOracleSpec T).Log}
    (hlog : GoodDivLog P τ genMat log)
    {εBadSingle : ℝ≥0∞}
    (hbad1 : (uniform T.Seed).toOuterMeasure {rho | ¬ admissibleKopisMat P τ (genMat rho)} ≤
      εBadSingle) :
    (c.runRandom log).toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2} ≤
      (q .H_div : ℝ≥0∞) * εBadSingle := by
  let bad : (xiphosOracleSpec T).Log → (x : (xiphosOracleSpec T).Query) →
      Set ((xiphosOracleSpec T).range x.1) :=
    fun _ ⟨j, _⟩ =>
      match j with
      | .H_div => {rho : T.Seed | ¬ admissibleKopisMat P τ (genMat rho)}
      | _ => ∅
  let ε : XiphosOracleId → ℕ → ℝ≥0∞ := fun j _ => if j = .H_div then εBadSingle else 0
  have hlogNo : ¬ log.Hits bad := by
    induction log with
    | nil => exact id
    | cons e rest ih =>
      obtain ⟨⟨j, t⟩, r⟩ := e
      rintro (hhead | hrest)
      · cases j
        · exact hhead (hlog t r List.mem_cons_self)
        all_goals exact False.elim hhead
      · exact ih (fun t' r' hm => hlog t' r' (List.mem_cons_of_mem _ hm)) hrest
  have hhits : ∀ l : (xiphosOracleSpec T).Log, ¬ GoodDivLog P τ genMat l → l.Hits bad := by
    intro l hl
    have hex : ∃ t rho, ⟨⟨.H_div, t⟩, rho⟩ ∈ l ∧ ¬ admissibleKopisMat P τ (genMat rho) := by
      unfold GoodDivLog at hl; push Not at hl; exact hl
    obtain ⟨t, rho, hm, hbad⟩ := hex
    clear hl hlog hlogNo
    induction l with
    | nil => cases hm
    | cons e rest ih =>
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl hbad
      · exact Or.inr (ih hrest)
  calc (c.runRandom log).toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}
      ≤ (c.runRandom log).toOuterMeasure {y | y.2.Hits bad} :=
        (c.runRandom log).toOuterMeasure.mono fun y hy => hhits y.2 hy
    _ ≤ ∑ j : XiphosOracleId, ∑ n ∈ Finset.range (q j), ε j (log.count j + n) :=
        MultiOracleComp.hits_prob_le (ε := ε) (fun _ ⟨j, _⟩ => by
          cases j
          · exact hbad1
          all_goals simp [bad, ε]) hq hlogNo
    _ = (q .H_div : ℝ≥0∞) * εBadSingle := by
        simp [ε, Finset.sum_const, nsmul_eq_mul]

/-- Every coordinate `rho j` returned by `queryDivSeedsFin` is recorded in the output log. -/
private theorem queryDivSeedsFin_mem_log {T : XiphosTypes} (matSeed : T.Seed) :
    ∀ {m : ℕ} (divs : Fin m → T.Div) (log : (xiphosOracleSpec T).Log)
      (y : (Fin m → T.Seed) × (xiphosOracleSpec T).Log),
      y ∈ ((queryDivSeedsFin matSeed m divs).runRandom log).support →
      ∀ j : Fin m, ∃ t, ⟨⟨.H_div, t⟩, y.1 j⟩ ∈ y.2
  | 0, _, _, _, _, j => Fin.elim0 j
  | m + 1, divs, log, y, hy, j => by
    dsimp only [queryDivSeedsFin] at hy
    simp only [MultiOracleComp.runRandom] at hy
    cases hlook : log.dlookup ⟨.H_div, (matSeed, divs (Fin.last m))⟩ with
    | some rhoLast =>
      rw [hlook] at hy
      obtain ⟨rhoInit, log2, hinit, hpure⟩ := by simpa [runRandom_bind] using hy
      have hp : y = (Fin.snoc rhoInit rhoLast, log2) := by
        simpa [MultiOracleComp.runRandom] using hpure
      subst hp
      refine Fin.lastCases ?_ ?_ j
      · exact ⟨(matSeed, divs (Fin.last m)), by
          simpa [Fin.snoc_last] using runRandom_log_subset hinit (List.of_mem_dlookup hlook)⟩
      · intro i
        obtain ⟨t, ht⟩ := queryDivSeedsFin_mem_log matSeed (Fin.init divs) log (rhoInit, log2) hinit i
        exact ⟨t, by simpa [Fin.snoc_castSucc] using ht⟩
    | none =>
      rw [hlook] at hy
      obtain ⟨rhoLast, _, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
      obtain ⟨rhoInit, log2, hinit, hpure⟩ := by simpa [runRandom_bind] using hy'
      have hp : y = (Fin.snoc rhoInit rhoLast, log2) := by
        simpa [MultiOracleComp.runRandom] using hpure
      subst hp
      refine Fin.lastCases ?_ ?_ j
      · exact ⟨(matSeed, divs (Fin.last m)), by
          simpa [Fin.snoc_last] using runRandom_log_subset hinit List.mem_cons_self⟩
      · intro i
        obtain ⟨t, ht⟩ := queryDivSeedsFin_mem_log matSeed (Fin.init divs) _ (rhoInit, log2) hinit i
        exact ⟨t, by simpa [Fin.snoc_castSucc] using ht⟩

/-- `queryDivSeedsFin` uses at most `m` queries to `.H_div` and `0` to all other oracles. -/
private theorem queryDivSeedsFin_queryBound_H_div {T : XiphosTypes} (matSeed : T.Seed) :
    ∀ (m : ℕ) (divs : Fin m → T.Div),
      (queryDivSeedsFin matSeed m divs).QueryBound (fun i => if i = .H_div then m else 0)
  | 0, _ => MultiOracleComp.QueryBound.pure _ _
  | m + 1, divs => by
    let qm : XiphosOracleId → ℕ := fun i => if i = .H_div then m else 0
    dsimp only [queryDivSeedsFin]
    refine qb_query_le (q := qm) (fun rhoLast => ?_)
      (by simp [qm]) (fun j hj => by simp [qm, hj])
    have ih := queryDivSeedsFin_queryBound_H_div matSeed m (Fin.init divs)
    have hpure : ∀ rhoInit : Fin m → T.Seed,
        (MultiOracleComp.pure (Fin.snoc rhoInit rhoLast) :
          MultiOracleComp (xiphosOracleSpec T) (Fin (m + 1) → T.Seed)).QueryBound (fun _ => 0) :=
      fun rhoInit => MultiOracleComp.QueryBound.pure _ (fun _ => 0)
    have hbind := MultiOracleComp.QueryBound.bind (q₁ := qm) (q₂ := fun _ => 0) ih hpure
    exact hbind.mono fun j => Nat.le_of_eq (Nat.add_zero (qm j))

/-- Variant of `pmfDist_query_goodDiv_step` allowing equal query arguments `t₁ = t₂` without
rewriting inside continuations. -/
private theorem pmfDist_query_goodDiv_step_eq {T : XiphosTypes}
    (P : XiphosParams) (τ : ℝ≥0∞) (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (i : XiphosOracleId) (t₁ t₂ : (xiphosOracleSpec T).domain i) (ht : t₁ = t₂)
    (k₁ k₂ : (xiphosOracleSpec T).range i → MultiOracleComp (xiphosOracleSpec T) Bool)
    (log : (xiphosOracleSpec T).Log) (hlog : GoodDivLog P τ genMat log)
    (hk : ∀ r log', GoodDivLog P τ genMat log' →
      pmfDist (((k₁ r).runRandom log').map Prod.fst) (((k₂ r).runRandom log').map Prod.fst) ≤
        ((k₁ r).runRandom log').toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}) :
    pmfDist (((MultiOracleComp.query i t₁ k₁).runRandom log).map Prod.fst)
      (((MultiOracleComp.query i t₂ k₂).runRandom log).map Prod.fst) ≤
    ((MultiOracleComp.query i t₁ k₁).runRandom log).toOuterMeasure
      {y | ¬ GoodDivLog P τ genMat y.2} := by
  subst ht; exact pmfDist_query_goodDiv_step P τ genMat i t₁ k₁ k₂ log hlog hk

/-- Generic `toGame0Comp` coupling lemma over any `M : ℕ` and any two `UnifiedConfig`s that agree
on all fields except `pke.encU` and `alg.pkeEncrypt`, which agree on all matrices satisfying
`admissibleKopisMat P τ`. -/
private theorem toGame0Comp_clamp_coupling_le_aux
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (P : XiphosParams) (τ : ℝ≥0∞)
    (ucfg clampUcfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (hdiv : clampUcfg.cfg.diversifiers = ucfg.cfg.diversifiers)
    (hchal : clampUcfg.cfg.challengeIdx = ucfg.cfg.challengeIdx)
    (hivk : clampUcfg.cfg.ivkC = ucfg.cfg.ivkC)
    (hepk : clampUcfg.cfg.epkStar = ucfg.cfg.epkStar)
    (hpt0 : clampUcfg.cfg.pt0 = ucfg.cfg.pt0)
    (hpt1 : clampUcfg.cfg.pt1 = ucfg.cfg.pt1)
    (hgenMat : clampUcfg.cfg.genMat = ucfg.cfg.genMat)
    (hEncPk : clampUcfg.cfg.encodePk = ucfg.cfg.encodePk)
    (hEncCt : clampUcfg.cfg.encodeCt = ucfg.cfg.encodeCt)
    (hRound : clampUcfg.cfg.pke.keyCfg.roundProd = ucfg.cfg.pke.keyCfg.roundProd)
    (hAlgDerive : clampUcfg.cfg.alg.derivePk = ucfg.cfg.alg.derivePk)
    (hAlgAeadEnc : clampUcfg.cfg.alg.aeadEncrypt = ucfg.cfg.alg.aeadEncrypt)
    (hAlgEcdh : clampUcfg.cfg.challengeEcdhSS = ucfg.cfg.challengeEcdhSS)
    (hEncEq : ∀ rho s rStar mStar,
      admissibleKopisMat P τ (genMat rho) →
      clampUcfg.cfg.seededPke.encrypt rho (clampUcfg.cfg.seededPke.keyCfg.roundProd rho s)
        (clampUcfg.cfg.genSecret rStar) mStar =
      ucfg.cfg.seededPke.encrypt rho (ucfg.cfg.seededPke.keyCfg.roundProd rho s)
        (ucfg.cfg.genSecret rStar) mStar)
    (hCompEq : ∀ s matSeed z challenge A log,
      GoodDivLog P τ genMat log →
      pmfDist (((compileCcaGame0 ucfg.cfg.alg s matSeed z ucfg.cfg.ivkC challenge A).runRandom log).map Prod.fst)
        (((compileCcaGame0 clampUcfg.cfg.alg s matSeed z clampUcfg.cfg.ivkC challenge A).runRandom log).map Prod.fst) ≤
      ((compileCcaGame0 ucfg.cfg.alg s matSeed z ucfg.cfg.ivkC challenge A).runRandom log).toOuterMeasure
        {y | ¬ GoodDivLog P τ genMat y.2})
    (s : T.SecretVec) (matSeed z : T.Seed) (mStar : T.Msg) (b : Bool)
    (A : UnifiedCcaAdversary T M) :
    pmfDist (((toGame0Comp ucfg s matSeed z mStar b A).runRandom []).map Prod.fst)
      (((toGame0Comp clampUcfg s matSeed z mStar b A).runRandom []).map Prod.fst) ≤
    ((toGame0Comp ucfg s matSeed z mStar b A).runRandom []).toOuterMeasure
      {y | ¬ GoodDivLog P τ genMat y.2} := by
  dsimp only [toGame0Comp]
  rw [hdiv]
  have hpk_eq : ∀ rho s,
      clampUcfg.cfg.seededPke.keyCfg.roundProd rho s =
        ucfg.cfg.seededPke.keyCfg.roundProd rho s := fun rho s => by
    change clampUcfg.cfg.pke.keyCfg.roundProd (clampUcfg.cfg.genMat rho) s =
      ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat rho) s
    rw [hRound, hgenMat]
  have hbind_supp : ∀ {α : Type} (pref : MultiOracleComp (xiphosOracleSpec T) α)
      (k₁ k₂ : α → MultiOracleComp (xiphosOracleSpec T) Bool) (log : (xiphosOracleSpec T).Log),
      GoodDivLog P τ genMat log →
      (∀ a log', (a, log') ∈ (pref.runRandom log).support → GoodDivLog P τ genMat log' →
        pmfDist (((k₁ a).runRandom log').map Prod.fst) (((k₂ a).runRandom log').map Prod.fst) ≤
          ((k₁ a).runRandom log').toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2}) →
      pmfDist (((pref >>= k₁).runRandom log).map Prod.fst)
        (((pref >>= k₂).runRandom log).map Prod.fst) ≤
      ((pref >>= k₁).runRandom log).toOuterMeasure {y | ¬ GoodDivLog P τ genMat y.2} := by
    intro α pref k₁ k₂ log _ hk
    rw [runRandom_bind pref k₁ log, runRandom_bind pref k₂ log,
      PMF.map_bind, PMF.map_bind, PMF.toOuterMeasure_bind_apply]
    refine pmfDist_bind_le' (pref.runRandom log) _ _ _ fun ⟨a, log'⟩ hsupp => ?_
    by_cases hgood : GoodDivLog P τ genMat log'
    · exact hk a log' hsupp hgood
    · rw [runRandom_not_goodDivLog_eq_one P τ genMat (k₁ a) hgood]
      exact pmfDist_le_one _ _
  refine hbind_supp (queryDivSeedsFin matSeed M ucfg.cfg.diversifiers) _ _ []
    (fun _ _ hm => by cases hm) fun rho log1 hsupp1 hlog1 => ?_
  obtain ⟨tC, htC⟩ := queryDivSeedsFin_mem_log matSeed ucfg.cfg.diversifiers [] (rho, log1) hsupp1
    ucfg.cfg.challengeIdx
  have hadmC : admissibleKopisMat P τ (genMat (rho ucfg.cfg.challengeIdx)) :=
    hlog1 tC (rho ucfg.cfg.challengeIdx) htC
  refine pmfDist_query_goodDiv_step_eq P τ genMat .H_pk _ _
    (by rw [hAlgDerive, hchal]) _ _ log1 hlog1 fun pkhStar l2 hl2 => ?_
  refine pmfDist_query_goodDiv_step_eq P τ genMat .H_FO _ _ rfl _ _ l2 hl2
    fun rStar l3 hl3 => ?_
  have hctEq : clampUcfg.cfg.seededPke.encrypt (rho clampUcfg.cfg.challengeIdx)
      (clampUcfg.cfg.seededPke.keyCfg.roundProd (rho clampUcfg.cfg.challengeIdx) s)
      (clampUcfg.cfg.genSecret rStar) mStar =
    ucfg.cfg.seededPke.encrypt (rho ucfg.cfg.challengeIdx)
      (ucfg.cfg.seededPke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s)
      (ucfg.cfg.genSecret rStar) mStar := by
    rw [hchal]; exact hEncEq (rho ucfg.cfg.challengeIdx) s rStar mStar hadmC
  refine pmfDist_query_goodDiv_step_eq P τ genMat .H_ct _ _
    (by rw [hEncCt, hctEq]) _ _ l3 hl3 fun cthStar l4 hl4 => ?_
  refine pmfDist_query_goodDiv_step_eq P τ genMat .H_ss _ _ rfl _ _ l4 hl4
    fun ssStar l5 hl5 => ?_
  refine pmfDist_query_goodDiv_step_eq P τ genMat .H_KDF _ _
    (by rw [hAlgEcdh, hepk]) _ _ l5 hl5 fun kStar l6 hl6 => ?_
  have hpub : clampUcfg.cfg.toPublicView
      (rho, fun j => clampUcfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
      (clampUcfg.cfg.seededPke.encrypt (rho clampUcfg.cfg.challengeIdx)
        (clampUcfg.cfg.seededPke.keyCfg.roundProd (rho clampUcfg.cfg.challengeIdx) s)
        (clampUcfg.cfg.genSecret rStar) mStar)
      (clampUcfg.cfg.alg.aeadEncrypt kStar (clampUcfg.cfg.challengePt b)) =
    ucfg.cfg.toPublicView
      (rho, fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s)
      (ucfg.cfg.seededPke.encrypt (rho ucfg.cfg.challengeIdx)
        (ucfg.cfg.seededPke.keyCfg.roundProd (rho ucfg.cfg.challengeIdx) s)
        (ucfg.cfg.genSecret rStar) mStar)
      (ucfg.cfg.alg.aeadEncrypt kStar (ucfg.cfg.challengePt b)) := by
    have hr : (fun j => clampUcfg.cfg.seededPke.keyCfg.roundProd (rho j) s) =
        fun j => ucfg.cfg.seededPke.keyCfg.roundProd (rho j) s := funext fun j => hpk_eq (rho j) s
    have hpt : clampUcfg.cfg.challengePt b = ucfg.cfg.challengePt b := by
      dsimp only [Game234Config.challengePt]; rw [hpt0, hpt1]
    rw [hr, hctEq, hAlgAeadEnc, hpt]
    dsimp only [Game234Config.toPublicView]
    rw [hdiv, hivk, hepk, hEncPk, hEncCt]
  rw [hpub]
  exact hCompEq s matSeed z _ _ l6 hl6

/-- Coupling between `toGame0Comp ucfg` and `toGame0Comp clampUcfg` under `GoodDivLog`. -/
private theorem toGame0Comp_clamp_coupling_le
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    (T : XiphosTypes)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (ucfg : UnifiedConfig T
      (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P) (PolyT P) (10 ^ 6))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).encrypt
          A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b = cast hPkT.symm (kopisEncodePk P codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P codec ct))
    (s : T.SecretVec) (matSeed z : T.Seed) (mStar : T.Msg) (b : Bool)
    (A : UnifiedCcaAdversary T (10 ^ 6)) :
    let clampUcfg := clampKopisUnifiedConfig P codec τ T hSeedT hMsgT hPkT hCtT
      ucfg hEnc hEncPk hEncCt
    pmfDist (((toGame0Comp ucfg s matSeed z mStar b A).runRandom []).map Prod.fst)
      (((toGame0Comp clampUcfg s matSeed z mStar b A).runRandom []).map Prod.fst) ≤
    ((toGame0Comp ucfg s matSeed z mStar b A).runRandom []).toOuterMeasure
      {y | ¬ GoodDivLog P τ ucfg.cfg.genMat y.2} := by
  intro clampUcfg
  refine toGame0Comp_clamp_coupling_le_aux P τ ucfg clampUcfg ucfg.cfg.genMat
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun rho s rStar mStar hadmC => by
      let _ : Decidable (admissibleKopisMat P τ (ucfg.cfg.genMat rho)) :=
        Classical.propDecidable _
      change (if admissibleKopisMat P τ (ucfg.cfg.genMat rho) then
            compressToR10 P (matVecMul (ucfg.cfg.genMat rho) (ucfg.cfg.genSecret rStar))
            else vecMap (castQP P) (ucfg.cfg.genSecret rStar),
          (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).maskMsg
            ((kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).encMask
              (ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat rho) s)
              (ucfg.cfg.genSecret rStar))
            (cast hMsgT mStar)) =
        ucfg.cfg.pke.encrypt (ucfg.cfg.genMat rho)
          (ucfg.cfg.pke.keyCfg.roundProd (ucfg.cfg.genMat rho) s)
          (ucfg.cfg.genSecret rStar) mStar
      rw [ite_eq_left hadmC]
      exact (hEnc _ _ _ _).symm)
    (fun s matSeed z challenge A log hlog =>
      compileCcaGame0_clamp_coupling_le P codec τ hMsgT hPkT hCtT ucfg.cfg.alg
        ucfg.cfg.genMat ucfg.cfg.genSecret s matSeed z ucfg.cfg.ivkC challenge A log hlog)
    s matSeed z mStar b A

/-- **Game 0 clamping distance bound.** Replacing `ucfg` with `clampKopisUnifiedConfig` shifts
`unifiedGame0Dist` by at most `(10 ^ 6 + A.qRO .H_div + A.qD) * εBadSingle`. -/
theorem kopis_unifiedGame0Dist_clamp_le
    (P : XiphosParams) (codec : KopisCodec P) (τ : ℝ≥0∞)
    (T : XiphosTypes)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (hPkT : T.Pk = Bytes P.pkSize) (hCtT : T.Ct = Bytes P.ctSize)
    (ucfg : UnifiedConfig T
      (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P) (PolyT P) (10 ^ 6))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        (kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)).encrypt
          A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b = cast hPkT.symm (kopisEncodePk P codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P codec ct))
    (A : UnifiedCcaAdversary T (10 ^ 6)) (b : Bool) {εBadMat : ℝ≥0∞}
    (hbadMat : (uniform (MatR (ZMod P.q) P.n P.ℓ)).toOuterMeasure
        {A | ¬ admissibleKopisMat P τ A} ≤ εBadMat) :
    let clampUcfg := clampKopisUnifiedConfig P codec τ T hSeedT hMsgT hPkT hCtT
      ucfg hEnc hEncPk hEncCt
    let εBadSingle := εBadMat + genMatDistAdvantage 1 ucfg.cfg.genMat (kopisBadMatDist P τ)
    pmfDist (unifiedGame0Dist ucfg A b) (unifiedGame0Dist clampUcfg A b) ≤
      ((10 ^ 6 + A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) * εBadSingle := by
  intro clampUcfg εBadSingle
  have hbad1 : (uniform T.Seed).toOuterMeasure {rho | ¬ admissibleKopisMat P τ (ucfg.cfg.genMat rho)} ≤
      εBadSingle :=
    (kopis_badMat_genMat_prob_le P ucfg.cfg.genMat τ).trans (add_le_add_left hbadMat _)
  unfold unifiedGame0Dist
  refine (pmfDist_bind_le' _ _ _ (fun _ => ((10 ^ 6 + A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) * εBadSingle)
    (fun s _ => (pmfDist_bind_le' _ _ _ _ fun matSeed _ =>
      (pmfDist_bind_le' _ _ _ _ fun z _ => (pmfDist_bind_le' _ _ _ _ fun mStar _ => ?_).trans_eq
        (by rw [ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul])).trans_eq
      (by rw [ENNReal.tsum_mul_right, (uniform T.Seed).tsum_coe, one_mul])).trans_eq
    (by rw [ENNReal.tsum_mul_right, (uniform T.Seed).tsum_coe, one_mul]))).trans_eq
    (by rw [ENNReal.tsum_mul_right, ucfg.cfg.pke.keyCfg.secretDist.tsum_coe, one_mul])
  refine (toGame0Comp_clamp_coupling_le P codec τ T hSeedT hMsgT hPkT hCtT
    ucfg hEnc hEncPk hEncCt s matSeed z mStar b A).trans ?_
  have hqb : ∃ q : XiphosOracleId → ℕ,
      (toGame0Comp ucfg s matSeed z mStar b A).QueryBound q ∧
      q .H_div ≤ 10 ^ 6 + A.qRO .H_div + A.qD := by
    have hqdiv := queryDivSeedsFin_queryBound_H_div matSeed (10 ^ 6) ucfg.cfg.diversifiers
    let q0 : XiphosOracleId → ℕ := fun i => A.qRO i + A.qD + (if i = .H_div then 10 ^ 6 else 1)
    let qBase : XiphosOracleId → ℕ := fun i => A.qRO i + A.qD
    let q1 : XiphosOracleId → ℕ := fun i => qBase i + (if i = .H_KDF then 1 else 0)
    let q2 : XiphosOracleId → ℕ := fun i => qBase i + (if i = .H_ss ∨ i = .H_KDF then 1 else 0)
    let q3 : XiphosOracleId → ℕ := fun i => qBase i + (if i = .H_ct ∨ i = .H_ss ∨ i = .H_KDF then 1 else 0)
    let q4 : XiphosOracleId → ℕ := fun i =>
      qBase i + (if i = .H_FO ∨ i = .H_ct ∨ i = .H_ss ∨ i = .H_KDF then 1 else 0)
    refine ⟨q0, ?_, by simp [q0]; omega⟩
    dsimp only [toGame0Comp]
    refine (hqdiv.bind (q₂ := fun i => qBase i + (if i = .H_div then 0 else 1)) fun rho =>
      qb_query_le (q := q4) (fun _ =>
        qb_query_le (q := q3) (fun _ =>
          qb_query_le (q := q2) (fun _ =>
            qb_query_le (q := q1) (fun _ =>
              qb_query_le (q := qBase) (fun _ =>
                compileCcaGame0_queryBound_add ucfg.cfg.alg s matSeed z ucfg.cfg.ivkC _
                  (A.queryBound _))
                (by simp [qBase, q1]) (fun j hj => by simp [qBase, q1, hj]))
              (by simp [q1, q2]) (fun j hj => by cases j <;> simp [q1, q2] at hj ⊢))
            (by simp [q2, q3]) (fun j hj => by cases j <;> simp [q2, q3] at hj ⊢))
          (by simp [q3, q4]) (fun j hj => by cases j <;> simp [q3, q4] at hj ⊢))
        (by simp [q4]) (fun j hj => by cases j <;> simp [q4] at hj ⊢)).mono fun j => by
      cases j <;> simp [q0, qBase]
      exact (Nat.add_comm _ _).le
  obtain ⟨q, hq, hqd⟩ := hqb
  exact (runRandom_badDiv_prob_le P τ ucfg.cfg.genMat hq (fun _ _ hm => by cases hm) hbad1).trans
    (mul_le_mul_left (by exact_mod_cast hqd) _)

/-- Monotonicity of `game01FullErr` in `qH` and `qD` for 256-bit oracle ranges. -/
private theorem spreadBridge_game01FullErr_mono {T : XiphosTypes} {qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD' : ℕ}
    (hqRO : ∀ i, qRO i ≤ qH) (hqD : qD' ≤ qD)
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256) :
    game01FullErr (T := T) qRO qD' ≤
      ((2 * qH + 7 * qD + 9 * qD * (qH + qD) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) := by
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hSeed
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hPkh
  unfold game01FullErr
  rw [hS, hP, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have hd := hqRO .H_div; have hf := hqRO .H_fb; have hp := hqRO .H_pk; have hfo := hqRO .H_FO
  have hnat : qRO .H_div + qRO .H_fb + qD' * (1 + 3 * (qRO .H_div + qD') + 3 * (1 + qRO .H_pk + qD')) +
      qD' * (3 * (1 + qRO .H_FO + qD')) ≤ 2 * qH + 7 * qD + 9 * qD * (qH + qD) := by
    have h1 : qRO .H_div + qD' ≤ qH + qD := by omega
    have h2 : qRO .H_pk + qD' ≤ qH + qD := by omega
    have h3 : qRO .H_FO + qD' ≤ qH + qD := by omega
    nlinarith
  exact_mod_cast hnat

/-- Monotonicity of the `xiphos_unified_rom_ind_cca2_u12_prob_le` tail in `qH`, `qD`, and `δ`
for 256-bit oracle ranges. -/
private theorem spreadBridge_unified_tail_mono {T : XiphosTypes} {M qH qD : ℕ}
    {qRO : XiphosOracleId → ℕ} {qD' : ℕ} {δ γ ε_aead : ℝ≥0∞}
    (hqRO : ∀ i, qRO i ≤ qH) (hqD : qD' ≤ qD)
    (hSeed : Fintype.card T.Seed = 2 ^ 256) (hMsg : Fintype.card T.Msg = 2 ^ 256)
    (hSS : Fintype.card T.SharedSecret = 2 ^ 256) (hPkh : Fintype.card T.PkHash = 2 ^ 256)
    (hCth : Fintype.card T.CtHash = 2 ^ 256) :
    let u12 : ℝ≥0∞ :=
      (qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (qRO .H_FO : ℝ≥0∞) * δ +
      (qD' : ℝ≥0∞) * (ε_aead +
        ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    2 * (game01FullErr (T := T) qRO qD' +
      δ + (qD' : ℝ≥0∞) * ε_aead + 8 * u12 +
      7 * (((qRO .H_FO + qRO .H_ss + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
      7 * (((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
      7 * (((1 + qRO .H_pk + qD').choose 2 : ℕ) / Fintype.card T.PkHash +
        ((qRO .H_div + qD' : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
      3 * (((1 + qRO .H_ct + qD').choose 2 : ℕ) / Fintype.card T.CtHash) +
      8 * ((qD' : ℝ≥0∞) * γ) + (qRO .H_FO : ℝ≥0∞) * γ +
      13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
      9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) ≤
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * δ +
      (unifiedRomTailNum qH qD M : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
      18 * (qD : ℝ≥0∞) * ε_aead + (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ := by
  intro u12
  have hS : (Fintype.card T.Seed : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hSeed
  have hM : (Fintype.card T.Msg : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hMsg
  have hK : (Fintype.card T.SharedSecret : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hSS
  have hP : (Fintype.card T.PkHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hPkh
  have hC : (Fintype.card T.CtHash : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 256 := by exact_mod_cast hCth
  have h01 := spreadBridge_game01FullErr_mono hqRO hqD hSeed hPkh
  dsimp only [u12, unifiedRomTailNum]; rw [hS, hM, hK, hP, hC]
  have h1 := hqRO .H_div; have h2 := hqRO .H_ct; have h3 := hqRO .H_ss; have h4 := hqRO .H_fb
  have h5 := hqRO .H_pk; have h6 := hqRO .H_FO; have h7 := hqRO .H_KDF
  have hchPk := Nat.choose_le_choose 2 (show 1 + qRO .H_pk + qD' ≤ 1 + qH + qD by omega)
  have hchCt := Nat.choose_le_choose 2 (show 1 + qRO .H_ct + qD' ≤ 1 + qH + qD by omega)
  have hsum2 : qRO .H_FO + qRO .H_ss + qD' ≤ 2 * qH + qD := by omega
  have hsum3 : qRO .H_KDF + qD' ≤ qH + qD := by omega
  have hsum4 : qRO .H_div + qD' ≤ qH + qD := by omega
  have hinner : ε_aead + ((qRO .H_KDF + qD' : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        ((M + qRO .H_pk : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        (qRO .H_FO : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ ≤
      ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ :=
    (show _ = ε_aead + (((qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO : ℕ) : ℝ≥0∞) /
        ((2 : ℝ≥0∞) ^ 256) + γ by simp only [Nat.cast_add, ENNReal.add_div]; ac_rfl).le.trans
      (add_le_add_left (add_le_add_right (ENNReal.div_le_div_right (by
        exact_mod_cast (by omega : (qRO .H_KDF + qD') + (M + qRO .H_pk) + qRO .H_FO ≤
          3 * qH + qD + M)) _) _) _)
  refine (show _ ≤ 2 * (((2 * qH + 7 * qD + 9 * qD * (qH + qD) : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
        δ + (qD : ℝ≥0∞) * ε_aead +
        8 * ((qH : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + (qH : ℝ≥0∞) * δ +
          (qD : ℝ≥0∞) * (ε_aead + ((3 * qH + qD + M : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) + γ)) +
        7 * (((2 * qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        7 * (((1 + qH + qD).choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256) + ((qH + qD : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256)) +
        3 * (((1 + qH + qD).choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) +
        8 * ((qD : ℝ≥0∞) * γ) + (qH : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256)) + 9 * ((M.choose 2 : ℕ) / ((2 : ℝ≥0∞) ^ 256))) by gcongr).trans_eq ?_
  generalize ((2 : ℝ≥0∞) ^ 256)⁻¹ = inv
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- **Kopis-768 Classical-ROM IND-CCA2 + U-12 Capstone with `hSpread` discharged (`M = 10 ^ 6`,
parametric DFR).** Eliminates the unsatisfiable global `UnifiedROM.hSpread` hypothesis via
`clampKopisUnifiedConfig` at `τ = 2 ^ (-512)` and `γ = 2 ^ (-255)`. The RHS computational
advantages (`unifiedCapTotal`) are evaluated against `clampUcfg`, which equals `ucfg` everywhere
except matrices failing `admissibleKopisMat`. Exposes `hSamVec`, `hSamEmb`, `genMatDistAdvantage`,
and parametric `dfrExp` honestly. -/
theorem kopis768_unified_rom_spread_discharged
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes xiphos768Params.pkSize)
    (hCtT : T.Ct = Bytes xiphos768Params.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s = cbdSecretPMF xiphos768Params (cast hSecVec s))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        kopis768ByteMKeyPkeScheme.encrypt A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk xiphos768Params kopis768Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt xiphos768Params kopis768Codec ct))
    (hEnc_ct : ∀ r pk m,
      (kopis768Codec.deserializeCt (cast hCtT (ucfg.cfg.alg.pkeEncrypt r pk m))).vecBPrime =
        compressToR10 xiphos768Params
          (matVecMul (ucfg.cfg.genMat (ucfg.cfg.alg.pkSeed pk)) (ucfg.cfg.genSecret r)))
    (hSamVec : ∀ A c,
      samplerDistAdvantage ucfg.cfg.genSecret (cbdSecretPMF xiphos768Params)
        (kopisSpreadVecDist xiphos768Params A c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    (hSamEmb : ∀ c,
      samplerDistAdvantage ucfg.cfg.genSecret (cbdSecretPMF xiphos768Params)
        (kopisSpreadEmbedDist xiphos768Params c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    {dfrExp : ℕ} {ε_aead : ℝ≥0∞}
    (hDFR : ∑' s : T.SecretVec, cbdSecretPMF xiphos768Params (cast hSecVec s) *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hAead : ∀ c : T.AeadCt,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let τ : ℝ≥0∞ := ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
    let clampUcfg := clampKopisUnifiedConfig xiphos768Params kopis768Codec τ T
      hSeedT hMsgT hPkT hCtT ucfg hEnc hEncPk hEncCt
    let εBadSingle := ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage 1 ucfg.cfg.genMat (kopisBadMatDist xiphos768Params τ)
    let εBadMulti := ((2 ^ 903 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage (10 ^ 6) ucfg.cfg.genMat (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCapTotal clampUcfg A qH qD dfrExp ((2 ^ 255 : ℕ) : ℝ≥0∞)⁻¹ ε_aead +
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εBadMulti +
      2 * ((10 ^ 6 + qH + qD : ℕ) : ℝ≥0∞) * εBadSingle := by
  intro τ clampUcfg εBadSingle εBadMulti
  have hcard {α : Type} [Fintype α] (h : α = Bytes 32) : Fintype.card α = 2 ^ 256 := by
    subst h; exact card_bytes32
  have hSpreadC := kopis_clamp_hSpread xiphos768Params kopis768Codec hMsgT hPkT hCtT
    ucfg.cfg.alg ucfg.cfg.genMat ucfg.cfg.genSecret (by decide) (by decide)
    kopis768_ephemeral_min_entropy_error_bound.2.2 hSamVec hSamEmb hEnc_ct
  have hDFR' : ∑' s : T.SecretVec, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ := by
    simpa only [hKeyDist] using hDFR
  have hDFRC : ∑' s : T.SecretVec, clampUcfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr clampUcfg.cfg.alg s
          (fun j => (clampUcfg.cfg.diversifiers j, clampUcfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ + εBadMulti := by
    refine (kopis_clamp_hDFR_le xiphos768Params kopis768Codec τ hMsgT hPkT hCtT
      ucfg.cfg.alg ucfg.cfg.genMat ucfg.cfg.genSecret ucfg.cfg.pke.keyCfg.secretDist
      ucfg.cfg.diversifiers hDFR' kopis768_badMat_prob_le_tau512).trans ?_
    exact add_le_add_right (add_le_add_left (million_mul_inv_pow_le_eq (a := 923) (c := 903) (by decide)) _) _
  have hmain := (xiphos_unified_rom_ind_cca2_u12_prob_le clampUcfg hDFRC hSpreadC hAead A).trans
    (add_le_add le_rfl (spreadBridge_unified_tail_mono hqRO hqD
      (hcard hSeedT) (hcard hMsgT) (hcard hSST) (hcard hPkhT) (hcard hCthT)))
  have hcf := kopis_unifiedGame0Dist_clamp_le xiphos768Params kopis768Codec τ T
    hSeedT hMsgT hPkT hCtT ucfg hEnc hEncPk hEncCt A false
    kopis768_badMat_prob_le_tau512
  have hct := kopis_unifiedGame0Dist_clamp_le xiphos768Params kopis768Codec τ T
    hSeedT hMsgT hPkT hCtT ucfg hEnc hEncPk hEncCt A true
    kopis768_badMat_prob_le_tau512
  have hdiv : A.qRO .H_div ≤ qH := hqRO .H_div
  have hcf' : pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist clampUcfg A false) ≤
      ((10 ^ 6 + qH + qD : ℕ) : ℝ≥0∞) * εBadSingle :=
    hcf.trans (mul_le_mul_left (by exact_mod_cast (by omega : 10 ^ 6 + A.qRO .H_div + A.qD ≤ 10 ^ 6 + qH + qD)) _)
  have hct' : pmfDist (unifiedGame0Dist clampUcfg A true) (unifiedGame0Dist ucfg A true) ≤
      ((10 ^ 6 + qH + qD : ℕ) : ℝ≥0∞) * εBadSingle := by
    rw [pmfDist_symm]
    exact hct.trans (mul_le_mul_left (by exact_mod_cast (by omega : 10 ^ 6 + A.qRO .H_div + A.qD ≤ 10 ^ 6 + qH + qD)) _)
  have htri := (pmfDist_triangle (unifiedGame0Dist ucfg A false)
      (unifiedGame0Dist clampUcfg A false) (unifiedGame0Dist ucfg A true)).trans
    (add_le_add hcf' ((pmfDist_triangle _ (unifiedGame0Dist clampUcfg A true) _).trans
      (add_le_add hmain hct')))
  refine htri.trans_eq ?_
  rw [show (2 : ℝ≥0∞) * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ dfrExp)⁻¹ + εBadMulti) =
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εBadMulti from mul_add _ _ _]
  ring

/-- **Kopis-1024 Classical-ROM IND-CCA2 + U-12 Capstone with `hSpread` discharged (`M = 10 ^ 6`,
parametric DFR).** Same as `kopis768_unified_rom_spread_discharged` for Kopis-1024
(`εBadMat ≤ 2 ^ (-1205)`, `εBadMulti ≤ 2 ^ (-1185) + genMatDistAdvantage M`). -/
theorem kopis1024_unified_rom_spread_discharged
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes xiphos1024Params.pkSize)
    (hCtT : T.Ct = Bytes xiphos1024Params.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s = cbdSecretPMF xiphos1024Params (cast hSecVec s))
    (hEnc : ∀ A b s' (m : T.Msg),
      ucfg.cfg.pke.encrypt A b s' m =
        kopis1024ByteMKeyPkeScheme.encrypt A b s' (cast hMsgT m))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk xiphos1024Params kopis1024Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt xiphos1024Params kopis1024Codec ct))
    (hEnc_ct : ∀ r pk m,
      (kopis1024Codec.deserializeCt (cast hCtT (ucfg.cfg.alg.pkeEncrypt r pk m))).vecBPrime =
        compressToR10 xiphos1024Params
          (matVecMul (ucfg.cfg.genMat (ucfg.cfg.alg.pkSeed pk)) (ucfg.cfg.genSecret r)))
    (hSamVec : ∀ A c,
      samplerDistAdvantage ucfg.cfg.genSecret (cbdSecretPMF xiphos1024Params)
        (kopisSpreadVecDist xiphos1024Params A c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    (hSamEmb : ∀ c,
      samplerDistAdvantage ucfg.cfg.genSecret (cbdSecretPMF xiphos1024Params)
        (kopisSpreadEmbedDist xiphos1024Params c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    {dfrExp : ℕ} {ε_aead : ℝ≥0∞}
    (hDFR : ∑' s : T.SecretVec, cbdSecretPMF xiphos1024Params (cast hSecVec s) *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hAead : ∀ c : T.AeadCt,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let τ : ℝ≥0∞ := ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
    let clampUcfg := clampKopisUnifiedConfig xiphos1024Params kopis1024Codec τ T
      hSeedT hMsgT hPkT hCtT ucfg hEnc hEncPk hEncCt
    let εBadSingle := ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage 1 ucfg.cfg.genMat (kopisBadMatDist xiphos1024Params τ)
    let εBadMulti := ((2 ^ 1185 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage (10 ^ 6) ucfg.cfg.genMat (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCapTotal clampUcfg A qH qD dfrExp ((2 ^ 255 : ℕ) : ℝ≥0∞)⁻¹ ε_aead +
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εBadMulti +
      2 * ((10 ^ 6 + qH + qD : ℕ) : ℝ≥0∞) * εBadSingle := by
  intro τ clampUcfg εBadSingle εBadMulti
  have hcard {α : Type} [Fintype α] (h : α = Bytes 32) : Fintype.card α = 2 ^ 256 := by
    subst h; exact card_bytes32
  have hSpreadC := kopis_clamp_hSpread xiphos1024Params kopis1024Codec hMsgT hPkT hCtT
    ucfg.cfg.alg ucfg.cfg.genMat ucfg.cfg.genSecret (by decide) (by decide)
    kopis1024_ephemeral_min_entropy_error_bound.2.2 hSamVec hSamEmb hEnc_ct
  have hDFR' : ∑' s : T.SecretVec, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ := by
    simpa only [hKeyDist] using hDFR
  have hDFRC : ∑' s : T.SecretVec, clampUcfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, (uniform (Fin (10 ^ 6) → T.Seed)) rho *
        pkeMaxKeyDfr clampUcfg.cfg.alg s
          (fun j => (clampUcfg.cfg.diversifiers j, clampUcfg.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ + εBadMulti := by
    refine (kopis_clamp_hDFR_le xiphos1024Params kopis1024Codec τ hMsgT hPkT hCtT
      ucfg.cfg.alg ucfg.cfg.genMat ucfg.cfg.genSecret ucfg.cfg.pke.keyCfg.secretDist
      ucfg.cfg.diversifiers hDFR' kopis1024_badMat_prob_le_tau512).trans ?_
    exact add_le_add_right (add_le_add_left (million_mul_inv_pow_le_eq (a := 1205) (c := 1185) (by decide)) _) _
  have hmain := (xiphos_unified_rom_ind_cca2_u12_prob_le clampUcfg hDFRC hSpreadC hAead A).trans
    (add_le_add le_rfl (spreadBridge_unified_tail_mono hqRO hqD
      (hcard hSeedT) (hcard hMsgT) (hcard hSST) (hcard hPkhT) (hcard hCthT)))
  have hcf := kopis_unifiedGame0Dist_clamp_le xiphos1024Params kopis1024Codec τ T
    hSeedT hMsgT hPkT hCtT ucfg hEnc hEncPk hEncCt A false
    kopis1024_badMat_prob_le_tau512
  have hct := kopis_unifiedGame0Dist_clamp_le xiphos1024Params kopis1024Codec τ T
    hSeedT hMsgT hPkT hCtT ucfg hEnc hEncPk hEncCt A true
    kopis1024_badMat_prob_le_tau512
  have hdiv : A.qRO .H_div ≤ qH := hqRO .H_div
  have hcf' : pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist clampUcfg A false) ≤
      ((10 ^ 6 + qH + qD : ℕ) : ℝ≥0∞) * εBadSingle :=
    hcf.trans (mul_le_mul_left (by exact_mod_cast (by omega : 10 ^ 6 + A.qRO .H_div + A.qD ≤ 10 ^ 6 + qH + qD)) _)
  have hct' : pmfDist (unifiedGame0Dist clampUcfg A true) (unifiedGame0Dist ucfg A true) ≤
      ((10 ^ 6 + qH + qD : ℕ) : ℝ≥0∞) * εBadSingle := by
    rw [pmfDist_symm]
    exact hct.trans (mul_le_mul_left (by exact_mod_cast (by omega : 10 ^ 6 + A.qRO .H_div + A.qD ≤ 10 ^ 6 + qH + qD)) _)
  have htri := (pmfDist_triangle (unifiedGame0Dist ucfg A false)
      (unifiedGame0Dist clampUcfg A false) (unifiedGame0Dist ucfg A true)).trans
    (add_le_add hcf' ((pmfDist_triangle _ (unifiedGame0Dist clampUcfg A true) _).trans
      (add_le_add hmain hct')))
  refine htri.trans_eq ?_
  rw [show (2 : ℝ≥0∞) * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ dfrExp)⁻¹ + εBadMulti) =
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εBadMulti from mul_add _ _ _]
  ring

/-- Concrete arithmetic check for the discharged spread and bad-matrix terms at
`(qH, qD) = (2 ^ 48, 2 ^ 32)` and `(2 ^ 64, 2 ^ 40)` with `M = 10 ^ 6` and `γ = 2 ^ (-255)`. -/
theorem kopis_spread_rom_arith :
    ((32 * (2 ^ 32 : ℕ) + 2 * (2 ^ 48 : ℕ) : ℕ) : ℝ≥0∞) * ((2 ^ 255 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((2 ^ 205 : ℕ) : ℝ≥0∞)⁻¹ ∧
    ((32 * (2 ^ 40 : ℕ) + 2 * (2 ^ 64 : ℕ) : ℕ) : ℝ≥0∞) * ((2 ^ 255 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((2 ^ 189 : ℕ) : ℝ≥0∞)⁻¹ ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 ^ 903 : ℕ) : ℝ≥0∞)⁻¹ +
        2 * ((10 ^ 6 + 2 ^ 64 + 2 ^ 40 : ℕ) : ℝ≥0∞) * ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((2 ^ 833 : ℕ) : ℝ≥0∞)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 ^ 1185 : ℕ) : ℝ≥0∞)⁻¹ +
        2 * ((10 ^ 6 + 2 ^ 64 + 2 ^ 40 : ℕ) : ℝ≥0∞) * ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((2 ^ 1115 : ℕ) : ℝ≥0∞)⁻¹) := by
  have hmul_le {a b c : ℕ} (hab : c ≤ b) (h : a ≤ 2 ^ (b - c)) :
      (a : ℝ≥0∞) * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
    calc (a : ℝ≥0∞) * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹
        ≤ ((2 ^ (b - c) : ℕ) : ℝ≥0∞) * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
      _ = ((2 ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
          have hd := inv_pow_div_inv_pow (a := b) (b := b - c) (by omega)
          rw [ENNReal.div_eq_inv_mul, inv_inv, show b - (b - c) = c by omega] at hd; exact hd
  have h2mul {a b c : ℕ} (hab : c ≤ b) (h : 2 * a ≤ 2 ^ (b - c)) :
      2 * (a : ℝ≥0∞) * ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ c : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [show (2 : ℝ≥0∞) * (a : ℝ≥0∞) = ((2 * a : ℕ) : ℝ≥0∞) by
      rw [Nat.cast_mul, Nat.cast_ofNat]]
    exact hmul_le hab h
  refine ⟨hmul_le (by decide) (by norm_num), hmul_le (by decide) (by norm_num), ?_, ?_⟩
  · exact (add_le_add
        (h2mul (a := 1 + 8 * 2 ^ 64) (b := 903) (c := 834) (by decide) (by norm_num))
        (h2mul (a := 10 ^ 6 + 2 ^ 64 + 2 ^ 40) (b := 923) (c := 857) (by decide) (by norm_num))).trans
      (inv_pow_add_inv_pow_le_eq (a := 834) (b := 857) (c := 833) (by decide) (by decide))
  · exact (add_le_add
        (h2mul (a := 1 + 8 * 2 ^ 64) (b := 1185) (c := 1116) (by decide) (by norm_num))
        (h2mul (a := 10 ^ 6 + 2 ^ 64 + 2 ^ 40) (b := 1205) (c := 1139) (by decide) (by norm_num))).trans
      (inv_pow_add_inv_pow_le_eq (a := 1116) (b := 1139) (c := 1115) (by decide) (by decide))

end ClassicalRomDischarge

end Xiphos.Kopis.SpreadBridge
