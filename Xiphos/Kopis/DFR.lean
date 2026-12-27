module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Spread
public import Xiphos.Params

@[expose] public section

/-!
# Kopis decryption failure rate (DFR) via discrete Chernoff bounds

This module proves machine-checked decryption failure rate (DFR) upper bounds for Kopis-768 and
Kopis-1024 under the standard independent-uniform rounding-error model matching
`Xiphos.Kopis.PKE` and `Xiphos.Kopis.Ring`.

## What is here

* **Discrete Markov and Chernoff inequalities** (`markov_prob_le`, `chernoff_mgf_upper_prob_le`,
  `chernoff_mgf_lower_prob_le`, `chernoff_mgf_two_sided_prob_le`, and rational-base integer
  specializations `chernoff_zpow_sum_add_upper_prob_le`, `chernoff_zpow_sum_add_lower_prob_le`,
  `chernoff_zpow_sum_add_asymm_prob_le`): proved from first principles for finite-support `PMF`
  distributions using exact moment-generating-function (MGF) factorization under independence,
  together with the compact-interval exponential Taylor bound `real_exp_le_taylor_of_abs_le_one`.
* **Exact Kopis noise model matching `Xiphos.Kopis.PKE`**: `roundErrRpVal` (`[-3, 4]`, matching
  `compressToRpErr`), `roundErrRtVal` (`[-32, 31]` for Kopis-768 and `[-8, 7]` for Kopis-1024,
  matching `compressToRTErr`), `prodTermVal` (`E * S` with `S ~ cbdPMF μ`, proven sign-invariant
  via `prodTerm_mgf_neg`), `kopisCoeffNoiseQ` (`2 * ℓ * n` inner product terms plus `8 * e_cm`),
  and `kopisNoiseQExceeds` (exact negation of the sharp `[-q/4, q/4)` decryption condition in
  `pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds`).
* **Machine-checked Kopis-768 and Kopis-1024 Chernoff DFR bounds**:
  - `kopis768_single_coeff_dfr_error_bound` (`≤ 2 ^ (-139)` per coefficient) and
    `kopis768_cbd_dfr_error_bound` (`≤ 2 ^ (-131)` across all `256` coefficients via union bound).
  - `kopis1024_single_coeff_dfr_error_bound` (`≤ 2 ^ (-167)` per coefficient) and
    `kopis1024_cbd_dfr_error_bound` (`≤ 2 ^ (-159)` across all `256` coefficients via union bound).
* **Downstream PKE and capstone bridges** (`kopis_pke_decrypt_fail_prob_le_of_noise_model`,
  `kopis768_pke_decrypt_fail_prob_le_of_noise_model`,
  `kopis1024_pke_decrypt_fail_prob_le_of_noise_model`,
  `kopis768_chernoff_dfr_rom_bridge_error_bound`,
  `kopis1024_chernoff_dfr_rom_bridge_error_bound`,
  `kopis768_chernoff_dfr_qrom_cliff_error_bound`,
  `kopis1024_chernoff_dfr_qrom_cliff_error_bound`): connect the machine-checked Chernoff DFR
  bounds directly to `pkeDecrypt` failure probabilities and to the classical-ROM and naive-QROM
  formulas evaluated in `Xiphos.Capstones` and `Xiphos.QROM.Capstones`.

## Modeling assumptions and Chernoff-vs-convolution accounting

1. **Independent-uniform rounding-error model (assumed, not derived from `A`):** In actual Kopis
   and Saber PKE, the rounding errors `e_b`, `e_{b'}`, and `e_cm` are deterministic functions of
   `(A, s, s', m)`. Following the standard Saber and Kopis DFR analyses (D'Anvers–Karmakar–Sinha
   Roy–Vercauteren, <a href="https://eprint.iacr.org/2018/230">SABER: Module-LWR Based Key
   Exchange, CPA-Secure Encryption and CCA-Secure KEM</a>; Basso–Rosenberg,
   <a href="https://eprint.iacr.org/2026/2268">Kopis: A KEM for Obfuscation</a>), this
   module models `e_b`, `e_{b'}`, and `e_cm` as mutually independent uniform integer random
   variables over their exact `Ring.lean` ranges `[-3, 4]` and `[-2^(shiftPT - 1), 2^(shiftPT - 1))`,
   independent of `s, s' ~ CBD_μ`. The `256`-coefficient bound uses a union bound and does not
   assume independence across polynomial coordinates.
2. **Exact Chernoff exponents vs. published convolution figures:** Exact discrete convolution in
   the Saber and Kopis specifications yields `δ_768 ≈ 2 ^ (-136)` and `δ_1024 ≈ 2 ^ (-165)`
   (used as deployed literals in `Xiphos.Capstones` and `Xiphos.QROM.Capstones`). The exponential
   Chernoff bound drops the Gaussian tail prefactor `1 / (t * √(2π)) ≈ 2 ^ (-5.1)` (for `t ≈ 14`–`15`),
   yielding sharp Chernoff optima `2 ^ (-131.04)` (Kopis-768) and `2 ^ (-159.995)` (Kopis-1024),
   proved here cleanly as `2 ^ (-131)` and `2 ^ (-159)`. No claim is made that Chernoff recovers
   `2 ^ (-136)` or `2 ^ (-165)`; the bridge theorems evaluate the exact downstream consequences of
   the machine-checked `2 ^ (-131)` and `2 ^ (-159)` bounds alongside those published figures.
-/

namespace Xiphos.Kopis

open Finset Xiphos.Oracle
open scoped BigOperators ENNReal

/-! ## Finite-support probability, expectation, Markov, and Chernoff inequalities -/

/-- Real-valued probability of a decidable event `E` under a finite-support `PMF μ`. -/
noncomputable def pmfProb {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Ω → Prop) [DecidablePred E] :
    ℝ :=
  ∑ ω : Ω, if E ω then (μ ω).toReal else 0

/-- Real-valued expectation of `X : Ω → ℝ` under a finite-support `PMF μ`. -/
noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (μ ω).toReal * X ω

/-- Every point mass of a `PMF` is finite (`≠ ⊤`), since all masses sum to `1`. -/
private theorem pmf_apply_ne_top {Ω : Type*} (μ : PMF Ω) (ω : Ω) : μ ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ ω)

/-- Finite-support event probability `pmfProb μ E` is non-negative. -/
theorem pmfProb_nonneg {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E : Ω → Prop) [DecidablePred E] :
    0 ≤ pmfProb μ E := by
  unfold pmfProb
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `pmfProb μ E` equals the real value of the `PMF` outer measure `μ.toOuterMeasure {ω | E ω}`. -/
theorem pmfProb_eq_toOuterMeasure_toReal {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (E : Ω → Prop) [DecidablePred E] :
    pmfProb μ E = (μ.toOuterMeasure {ω | E ω}).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hne : ∀ ω ∈ (Finset.univ : Finset Ω),
      Set.indicator {ω | E ω} (fun a => μ a) ω ≠ ⊤ := by
    intro ω _
    by_cases h : ω ∈ ({ω | E ω} : Set Ω)
    · rw [Set.indicator_of_mem h]
      exact pmf_apply_ne_top μ ω
    · rw [Set.indicator_of_notMem h]
      exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum hne]
  unfold pmfProb
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ ({ω | E ω} : Set Ω)
  · rw [Set.indicator_of_mem h, ite_eq_left_iff]
    intro hne'
    exact absurd h hne'
  · rw [Set.indicator_of_notMem h, ENNReal.toReal_zero, ite_eq_right_iff]
    intro h'
    exact absurd h' h

/-- Lift a real-valued `pmfProb μ E ≤ ε` bound (with `0 ≤ ε`) to an `ℝ≥0∞` outer-measure bound
`μ.toOuterMeasure {ω | E ω} ≤ ENNReal.ofReal ε`. -/
theorem toOuterMeasure_le_of_pmfProb_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (E : Ω → Prop) [DecidablePred E] {ε : ℝ} (h : pmfProb μ E ≤ ε) :
    μ.toOuterMeasure {ω | E ω} ≤ ENNReal.ofReal ε := by
  have hle1 : μ.toOuterMeasure {ω | E ω} ≤ 1 := by
    calc μ.toOuterMeasure {ω | E ω}
        ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by
          rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
          exact μ.tsum_coe
  have hfin : μ.toOuterMeasure {ω | E ω} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (pmfProb_eq_toOuterMeasure_toReal μ E ▸ h)

/-- Monotonicity of `pmfProb`: if `E₁` implies `E₂` pointwise, then `pmfProb μ E₁ ≤ pmfProb μ E₂`. -/
theorem pmfProb_mono {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {E₁ E₂ : Ω → Prop}
    [DecidablePred E₁] [DecidablePred E₂] (h : ∀ ω, E₁ ω → E₂ ω) :
    pmfProb μ E₁ ≤ pmfProb μ E₂ := by
  unfold pmfProb
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h1 : E₁ ω
  · simp [h1, h ω h1]
  · split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- Two-event union bound: `pmfProb μ (fun ω => E₁ ω ∨ E₂ ω) ≤ pmfProb μ E₁ + pmfProb μ E₂`. -/
theorem pmfProb_or_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (E₁ E₂ : Ω → Prop)
    [DecidablePred E₁] [DecidablePred E₂] :
    pmfProb μ (fun ω => E₁ ω ∨ E₂ ω) ≤ pmfProb μ E₁ + pmfProb μ E₂ := by
  unfold pmfProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hnn : 0 ≤ (μ ω).toReal := ENNReal.toReal_nonneg
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2, hnn]

/-- Finite union bound over `Fin n`: `Pr[∃ k, E k] ≤ ∑ k, Pr[E k]`, requiring no independence
assumption between the events `E k`. -/
theorem pmfProb_exists_le_sum {Ω : Type*} [Fintype Ω] {n : ℕ} (μ : PMF Ω)
    (E : Fin n → Ω → Prop) [∀ k, DecidablePred (E k)] :
    pmfProb μ (fun ω => ∃ k : Fin n, E k ω) ≤ ∑ k : Fin n, pmfProb μ (E k) := by
  unfold pmfProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hex : ∃ k : Fin n, E k ω
  · obtain ⟨k₀, hk₀⟩ := hex
    have hpos : (if ∃ k : Fin n, E k ω then (μ ω).toReal else 0) = (μ ω).toReal :=
      ite_eq_left_iff.mpr (fun h => absurd ⟨k₀, hk₀⟩ h)
    rw [hpos]
    calc (μ ω).toReal
        = (if E k₀ ω then (μ ω).toReal else 0) :=
          (ite_eq_left_iff.mpr (fun h => absurd hk₀ h)).symm
      _ ≤ ∑ k : Fin n, (if E k ω then (μ ω).toReal else 0) :=
          Finset.single_le_sum (f := fun k : Fin n => if E k ω then (μ ω).toReal else 0)
            (fun k _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ k₀)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-- **Discrete Markov inequality.** For any non-negative random variable `X : Ω → ℝ` on a finite
probability space `(Ω, μ)` and any threshold `a > 0`, `Pr[a ≤ X] ≤ E[X] / a`. -/
theorem markov_prob_le {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    pmfProb μ (fun ω => a ≤ X ω) ≤ pmfExpect μ X / a := by
  rw [le_div_iff₀ ha]
  unfold pmfProb pmfExpect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hp : 0 ≤ (μ ω).toReal := ENNReal.toReal_nonneg
  by_cases h : a ≤ X ω
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    exact mul_le_mul_of_nonneg_left h hp
  · rw [ite_eq_right_iff.mpr (fun hp' => absurd hp' h), zero_mul]
    exact mul_nonneg hp (hX ω)

/-- Product `PMF` over a finite family of independent finite-support distributions on `Fin N`. -/
noncomputable def piPMF {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) : PMF (∀ i : Fin N, α i) :=
  PMF.ofFintype (fun x => ∏ i : Fin N, D i (x i)) <| by
    have hsum :
        ∑ x : (∀ i : Fin N, α i), ∏ i : Fin N, D i (x i) =
          ∏ i : Fin N, ∑ a : α i, D i a :=
      (Fintype.prod_sum (fun i a => D i a)).symm
    rw [hsum]
    have h1 : ∀ i : Fin N, ∑ a : α i, D i a = 1 := fun i => by
      simpa only [tsum_fintype] using (D i).tsum_coe
    simp [h1]

/-- Pointwise evaluation of `piPMF`. -/
theorem piPMF_apply {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (x : ∀ i : Fin N, α i) :
    piPMF D x = ∏ i : Fin N, D i (x i) := rfl

/-- Independent pair product `PMF` on `α × β`. -/
noncomputable def prodPMF {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) : PMF (α × β) :=
  PMF.ofFintype (fun p => μ p.1 * ν p.2) <| by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have hν : ∑ b : β, ν b = 1 := by simpa only [tsum_fintype] using ν.tsum_coe
    have hμ : ∑ a : α, μ a = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    simp [hν, hμ]

/-- Pointwise evaluation of `prodPMF`. -/
theorem prodPMF_apply {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (p : α × β) :
    prodPMF μ ν p = μ p.1 * ν p.2 := rfl

/-- Expectation of a product of independent random variables over `piPMF` factorizes into the
product of individual expectations. -/
theorem pmfExpect_piPMF_prod {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (f : ∀ i : Fin N, α i → ℝ) :
    pmfExpect (piPMF D) (fun x => ∏ i : Fin N, f i (x i)) =
      ∏ i : Fin N, pmfExpect (D i) (f i) := by
  unfold pmfExpect
  have hpoint : ∀ x : (∀ i : Fin N, α i),
      (piPMF D x).toReal * (∏ i : Fin N, f i (x i)) =
        ∏ i : Fin N, (D i (x i)).toReal * f i (x i) := fun x => by
    rw [piPMF_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [hpoint]
  exact (Fintype.prod_sum (fun i a => (D i a).toReal * f i a)).symm

/-- Expectation of a product of two independent random variables over `prodPMF` factorizes. -/
theorem pmfExpect_prodPMF_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (f : α → ℝ) (g : β → ℝ) :
    pmfExpect (prodPMF μ ν) (fun p => f p.1 * g p.2) =
      pmfExpect μ f * pmfExpect ν g := by
  unfold pmfExpect
  rw [Fintype.sum_prod_type]
  have hstep : ∀ a : α,
      ∑ b : β, (prodPMF μ ν (a, b)).toReal * (f a * g b) =
        ((μ a).toReal * f a) * ∑ b : β, (ν b).toReal * g b := fun a => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [prodPMF_apply, ENNReal.toReal_mul]
    ring
  simp_rw [hstep, ← Finset.sum_mul]

/-- **MGF factorization under independence.** The moment generating function of a sum of
independent finite-support random variables equals the product of their individual MGFs. -/
theorem pmfExpect_piPMF_exp_sum {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (X : ∀ i : Fin N, α i → ℝ) (t : ℝ) :
    pmfExpect (piPMF D) (fun x => Real.exp (t * ∑ i : Fin N, X i (x i))) =
      ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) := by
  have hrew : (fun x : (∀ i : Fin N, α i) => Real.exp (t * ∑ i : Fin N, X i (x i))) =
      (fun x => ∏ i : Fin N, Real.exp (t * X i (x i))) := by
    funext x
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hrew]
  exact pmfExpect_piPMF_prod D (fun i a => Real.exp (t * X i a))

/-- **Discrete Chernoff upper-tail inequality.** For independent finite-support real random
variables `X_i`, any `t > 0`, and any threshold `T`,
`Pr[∑ i, X_i ≥ T] ≤ exp(-t * T) * ∏ i, E[exp(t * X_i)]`. -/
theorem chernoff_mgf_upper_prob_le {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (X : ∀ i : Fin N, α i → ℝ)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (piPMF D) (fun x => T ≤ ∑ i : Fin N, X i (x i)) ≤
      Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) := by
  have himp : ∀ x : (∀ i : Fin N, α i),
      T ≤ ∑ i : Fin N, X i (x i) →
        Real.exp (t * T) ≤ Real.exp (t * ∑ i : Fin N, X i (x i)) := fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le)
  have h1 := pmfProb_mono (piPMF D) himp
  have h2 := markov_prob_le (piPMF D)
    (fun x => Real.exp (t * ∑ i : Fin N, X i (x i)))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (t * T))
  rw [pmfExpect_piPMF_exp_sum] at h2
  have h3 : (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a))) / Real.exp (t * T) =
      Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) := by
    rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg, neg_mul]
  exact h1.trans (h2.trans_eq h3)

/-- **Discrete Chernoff lower-tail inequality.** For independent finite-support real random
variables `X_i`, any `t > 0`, and any threshold `T`,
`Pr[∑ i, X_i ≤ -T] ≤ exp(-t * T) * ∏ i, E[exp(-t * X_i)]`. -/
theorem chernoff_mgf_lower_prob_le {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (X : ∀ i : Fin N, α i → ℝ)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (piPMF D) (fun x => ∑ i : Fin N, X i (x i) ≤ -T) ≤
      Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a)) := by
  have himp : ∀ x : (∀ i : Fin N, α i),
      ∑ i : Fin N, X i (x i) ≤ -T → T ≤ ∑ i : Fin N, -(X i (x i)) := fun x hx => by
    rw [Finset.sum_neg_distrib]
    linarith
  have h1 := pmfProb_mono (piPMF D) himp
  have h2 := chernoff_mgf_upper_prob_le D (fun i a => -(X i a)) ht T
  have hneg : ∀ i a, Real.exp (t * -(X i a)) = Real.exp (-t * X i a) := fun i a => by
    congr 1; ring
  simp_rw [hneg] at h2
  exact h1.trans h2

/-- **Discrete Chernoff two-sided tail inequality.** Combines `chernoff_mgf_upper_prob_le` and
`chernoff_mgf_lower_prob_le` via the two-event union bound to bound `Pr[|∑ i, X_i| ≥ T]`. -/
theorem chernoff_mgf_two_sided_prob_le {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (X : ∀ i : Fin N, α i → ℝ)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (piPMF D) (fun x => T ≤ |∑ i : Fin N, X i (x i)|) ≤
      Real.exp (-t * T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) +
         ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a))) := by
  have himp : ∀ x : (∀ i : Fin N, α i),
      T ≤ |∑ i : Fin N, X i (x i)| →
        T ≤ ∑ i : Fin N, X i (x i) ∨ ∑ i : Fin N, X i (x i) ≤ -T := fun x hx => by
    rcases le_abs.mp hx with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (by linarith)
  have h1 := (pmfProb_mono (piPMF D) himp).trans (pmfProb_or_le (piPMF D) _ _)
  have hu := chernoff_mgf_upper_prob_le D X ht T
  have hl := chernoff_mgf_lower_prob_le D X ht T
  calc pmfProb (piPMF D) (fun x => T ≤ |∑ i : Fin N, X i (x i)|)
      ≤ pmfProb (piPMF D) (fun x => T ≤ ∑ i : Fin N, X i (x i)) +
          pmfProb (piPMF D) (fun x => ∑ i : Fin N, X i (x i) ≤ -T) := h1
    _ ≤ Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) +
          Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a)) :=
        add_le_add hu hl
    _ = Real.exp (-t * T) *
          (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) +
           ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a))) := by ring

/-- **Chernoff upper-tail bound for an independent sum plus an extra independent term** (`∑ X_i + Y`),
matching the Kopis noise decomposition `pkeInnerNoiseQ + 2^shiftQP * pkeCiphertextNoiseP`. -/
theorem chernoff_mgf_sum_add_upper_prob_le {N : ℕ} {α : Fin N → Type*} {β : Type*}
    [∀ i, Fintype (α i)] [Fintype β]
    (D : ∀ i : Fin N, PMF (α i)) (ν : PMF β)
    (X : ∀ i : Fin N, α i → ℝ) (Y : β → ℝ)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) ≤
      Real.exp (-t * T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a))) *
        pmfExpect ν (fun b => Real.exp (t * Y b)) := by
  have himp : ∀ p : (∀ i : Fin N, α i) × β,
      T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2 →
        Real.exp (t * T) ≤
          Real.exp (t * ∑ i : Fin N, X i (p.1 i)) * Real.exp (t * Y p.2) := fun p hp => by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht.le)
  have h1 := pmfProb_mono (prodPMF (piPMF D) ν) himp
  have h2 := markov_prob_le (prodPMF (piPMF D) ν)
    (fun p => Real.exp (t * ∑ i : Fin N, X i (p.1 i)) * Real.exp (t * Y p.2))
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos (t * T))
  rw [pmfExpect_prodPMF_mul (piPMF D) ν
      (fun x => Real.exp (t * ∑ i : Fin N, X i (x i))) (fun b => Real.exp (t * Y b)),
    pmfExpect_piPMF_exp_sum] at h2
  have h3 :
      ((∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a))) *
        pmfExpect ν (fun b => Real.exp (t * Y b))) / Real.exp (t * T) =
      Real.exp (-t * T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a))) *
        pmfExpect ν (fun b => Real.exp (t * Y b)) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    ring
  exact h1.trans (h2.trans_eq h3)

/-- **Chernoff lower-tail bound for an independent sum plus an extra independent term**
(`∑ X_i + Y ≤ -T`). -/
theorem chernoff_mgf_sum_add_lower_prob_le {N : ℕ} {α : Fin N → Type*} {β : Type*}
    [∀ i, Fintype (α i)] [Fintype β]
    (D : ∀ i : Fin N, PMF (α i)) (ν : PMF β)
    (X : ∀ i : Fin N, α i → ℝ) (Y : β → ℝ)
    {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T) ≤
      Real.exp (-t * T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a))) *
        pmfExpect ν (fun b => Real.exp (-t * Y b)) := by
  have himp : ∀ p : (∀ i : Fin N, α i) × β,
      (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T →
        T ≤ (∑ i : Fin N, -(X i (p.1 i))) + -(Y p.2) := fun p hp => by
    rw [Finset.sum_neg_distrib]
    linarith
  have h1 := pmfProb_mono (prodPMF (piPMF D) ν) himp
  have h2 := chernoff_mgf_sum_add_upper_prob_le D ν (fun i a => -(X i a)) (fun b => -(Y b)) ht T
  have hx : ∀ i a, Real.exp (t * -(X i a)) = Real.exp (-t * X i a) := fun i a => by
    congr 1; ring
  have hy : ∀ b, Real.exp (t * -(Y b)) = Real.exp (-t * Y b) := fun b => by
    congr 1; ring
  simp_rw [hx, hy] at h2
  exact h1.trans h2

/-- Convert `Real.exp (Real.log r * (k : ℝ))` to integer power `r ^ k` for `r > 0` and `k : ℤ`.
Used to instantiate the general `Real.exp` Chernoff theorem at an exact rational base `r > 1`. -/
private theorem exp_log_mul_intCast {r : ℝ} (hr : 0 < r) (k : ℤ) :
    Real.exp (Real.log r * (k : ℝ)) = r ^ k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, mul_comm, Real.exp_nat_mul, Real.exp_log hr,
      zpow_natCast]
  | negSucc n =>
    rw [Int.cast_negSucc, mul_neg, Real.exp_neg, mul_comm]
    have hnat : Real.exp (((n + 1 : ℕ) : ℝ) * Real.log r) = r ^ (n + 1) := by
      rw [Real.exp_nat_mul, Real.exp_log hr]
    rw [hnat, zpow_negSucc]

/-- **Rational-base integer Chernoff upper-tail bound.** Instantiating `t = Real.log r > 0` in
`chernoff_mgf_sum_add_upper_prob_le` expresses the upper tail of an integer sum `∑ X_i + Y` purely
in terms of integer powers `r ^ k` without transcendental approximation loss. -/
theorem chernoff_zpow_sum_add_upper_prob_le {N : ℕ} {α : Fin N → Type*} {β : Type*}
    [∀ i, Fintype (α i)] [Fintype β]
    (D : ∀ i : Fin N, PMF (α i)) (ν : PMF β)
    (X : ∀ i : Fin N, α i → ℤ) (Y : β → ℤ)
    {r : ℝ} (hr : 1 < r) (T : ℤ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) ≤
      r ^ (-T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (X i a))) *
        pmfExpect ν (fun b => r ^ (Y b)) := by
  have hrpos : 0 < r := by linarith
  have ht : 0 < Real.log r := Real.log_pos hr
  have hcast : ∀ p : (∀ i : Fin N, α i) × β,
      T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2 →
        (T : ℝ) ≤ (∑ i : Fin N, (X i (p.1 i) : ℝ)) + (Y p.2 : ℝ) := fun p hp => by
    exact_mod_cast hp
  have h1 := pmfProb_mono (prodPMF (piPMF D) ν) hcast
  have h2 := chernoff_mgf_sum_add_upper_prob_le D ν
    (fun i a => (X i a : ℝ)) (fun b => (Y b : ℝ)) ht (T : ℝ)
  have hT : Real.exp (-Real.log r * (T : ℝ)) = r ^ (-T) := by
    have : -Real.log r * (T : ℝ) = Real.log r * ((-T : ℤ) : ℝ) := by push_cast; ring
    rw [this, exp_log_mul_intCast hrpos (-T)]
  have hX : ∀ i a, Real.exp (Real.log r * (X i a : ℝ)) = r ^ (X i a) := fun i a =>
    exp_log_mul_intCast hrpos (X i a)
  have hY : ∀ b, Real.exp (Real.log r * (Y b : ℝ)) = r ^ (Y b) := fun b =>
    exp_log_mul_intCast hrpos (Y b)
  rw [hT] at h2
  simp_rw [hX, hY] at h2
  exact h1.trans h2

/-- **Rational-base integer Chernoff lower-tail bound.** Instantiating `t = Real.log r > 0` in
`chernoff_mgf_sum_add_lower_prob_le` bounds `Pr[∑ X_i + Y ≤ -T]` purely via integer powers. -/
theorem chernoff_zpow_sum_add_lower_prob_le {N : ℕ} {α : Fin N → Type*} {β : Type*}
    [∀ i, Fintype (α i)] [Fintype β]
    (D : ∀ i : Fin N, PMF (α i)) (ν : PMF β)
    (X : ∀ i : Fin N, α i → ℤ) (Y : β → ℤ)
    {r : ℝ} (hr : 1 < r) (T : ℤ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T) ≤
      r ^ (-T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (-(X i a)))) *
        pmfExpect ν (fun b => r ^ (-(Y b))) := by
  have hrpos : 0 < r := by linarith
  have ht : 0 < Real.log r := Real.log_pos hr
  have hcast : ∀ p : (∀ i : Fin N, α i) × β,
      (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T →
        (∑ i : Fin N, (X i (p.1 i) : ℝ)) + (Y p.2 : ℝ) ≤ -(T : ℝ) := fun p hp => by
    exact_mod_cast hp
  have h1 := pmfProb_mono (prodPMF (piPMF D) ν) hcast
  have h2 := chernoff_mgf_sum_add_lower_prob_le D ν
    (fun i a => (X i a : ℝ)) (fun b => (Y b : ℝ)) ht (T : ℝ)
  have hT : Real.exp (-Real.log r * (T : ℝ)) = r ^ (-T) := by
    have : -Real.log r * (T : ℝ) = Real.log r * ((-T : ℤ) : ℝ) := by push_cast; ring
    rw [this, exp_log_mul_intCast hrpos (-T)]
  have hX : ∀ i a, Real.exp (-Real.log r * (X i a : ℝ)) = r ^ (-(X i a)) := fun i a => by
    have : -Real.log r * (X i a : ℝ) = Real.log r * ((-(X i a) : ℤ) : ℝ) := by push_cast; ring
    rw [this, exp_log_mul_intCast hrpos (-(X i a))]
  have hY : ∀ b, Real.exp (-Real.log r * (Y b : ℝ)) = r ^ (-(Y b)) := fun b => by
    have : -Real.log r * (Y b : ℝ) = Real.log r * ((-(Y b) : ℤ) : ℝ) := by push_cast; ring
    rw [this, exp_log_mul_intCast hrpos (-(Y b))]
  rw [hT] at h2
  simp_rw [hX, hY] at h2
  exact h1.trans h2

/-- **Rational-base asymmetric two-sided integer Chernoff bound.** Bounds the exact sharp PKE
failure event `S < -T ∨ T ≤ S` (equivalently `S ≤ -(T + 1) ∨ T ≤ S`) for `S = ∑ X_i + Y`. -/
theorem chernoff_zpow_sum_add_asymm_prob_le {N : ℕ} {α : Fin N → Type*} {β : Type*}
    [∀ i, Fintype (α i)] [Fintype β]
    (D : ∀ i : Fin N, PMF (α i)) (ν : PMF β)
    (X : ∀ i : Fin N, α i → ℤ) (Y : β → ℤ)
    {r : ℝ} (hr : 1 < r) (T : ℤ) :
    pmfProb (prodPMF (piPMF D) ν)
        (fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 < -T ∨
          T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) ≤
      r ^ (-T) * (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (X i a))) *
        pmfExpect ν (fun b => r ^ (Y b)) +
      r ^ (-(T + 1)) * (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (-(X i a)))) *
        pmfExpect ν (fun b => r ^ (-(Y b))) := by
  have himp : ∀ p : (∀ i : Fin N, α i) × β,
      ((∑ i : Fin N, X i (p.1 i)) + Y p.2 < -T ∨ T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) →
      (T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2 ∨
        (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -(T + 1)) := fun p hp => by
    rcases hp with hlt | hge
    · exact Or.inr (by omega)
    · exact Or.inl hge
  have h1 := (pmfProb_mono (prodPMF (piPMF D) ν) himp).trans
    (pmfProb_or_le (prodPMF (piPMF D) ν) _ _)
  exact h1.trans (add_le_add
    (chernoff_zpow_sum_add_upper_prob_le D ν X Y hr T)
    (chernoff_zpow_sum_add_lower_prob_le D ν X Y hr (T + 1)))

/-- **Compact-interval Taylor upper bound for `Real.exp`.** For any `|x| ≤ 1` and `n > 0`,
`Real.exp x` is bounded above by its degree-`(n - 1)` Taylor polynomial plus the explicit
remainder `|x| ^ n * ((n + 1) / (n! * n))`, following directly from `Real.exp_bound`. -/
theorem real_exp_le_taylor_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤
      (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
        |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound hx hn
  have hsub := (abs_sub_le_iff.mp hb).1
  linarith

/-! ## Exact Kopis noise model matching `Xiphos.Kopis.PKE` and `Xiphos.Kopis.Ring` -/

/-- Exact signed `CompressToR10` rounding error value `h₁ - k` for residue `k : Fin (2 ^ shiftQP)`.
For Kopis (`h₁ = 4`, `shiftQP = 3`), this enumerates `[-3, 4]` identically to `compressToRpErr`. -/
def roundErrRpVal (P : XiphosParams) (k : Fin (2 ^ P.shiftQP)) : ℤ :=
  (P.h1 : ℤ) - (k.val : ℤ)

/-- `compressToRpErr P x` in `Xiphos.Kopis.Ring` equals `roundErrRpVal P` on the exact mod-`2^shiftQP`
residue of `(x + h₁).val`. -/
theorem compressToRpErr_eq_roundErrRpVal (P : XiphosParams) (x : ZMod P.q) :
    compressToRpErr P x =
      roundErrRpVal P
        ⟨(x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP, Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)⟩ :=
  rfl

/-- Every `roundErrRpVal P k` lies in the exact `CompressToR10` error range `(-h₁, h₁]`
(`[-3, 4]` for Kopis). -/
theorem roundErrRpVal_bounds (P : XiphosParams) (k : Fin (2 ^ P.shiftQP)) :
    -(P.h1 : ℤ) < roundErrRpVal P k ∧ roundErrRpVal P k ≤ (P.h1 : ℤ) := by
  unfold roundErrRpVal
  have hk : k.val < 2 * P.h1 := P.two_pow_shiftQP_eq_two_mul_h1 ▸ k.isLt
  omega

/-- Exact signed `CompressToRt` rounding error value `k - 2 ^ (shiftPT - 1)` for residue
`k : Fin (2 ^ shiftPT)`. Enumerates `[-32, 31]` for Kopis-768 and `[-8, 7]` for Kopis-1024,
identically to `compressToRTErr`. -/
def roundErrRtVal (P : XiphosParams) (k : Fin (2 ^ P.shiftPT)) : ℤ :=
  (k.val : ℤ) - (2 ^ (P.shiftPT - 1) : ℤ)

/-- `compressToRTErr P r` in `Xiphos.Kopis.Ring` equals `roundErrRtVal P` on the exact
mod-`2^shiftPT` residue of `(r + h₁).val`. -/
theorem compressToRTErr_eq_roundErrRtVal (P : XiphosParams) (r : ZMod P.p) :
    compressToRTErr P r =
      roundErrRtVal P
        ⟨(r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT, Nat.mod_lt _ (Nat.two_pow_pos P.shiftPT)⟩ :=
  rfl

/-- Every `roundErrRtVal P k` lies in `[-2^(shiftPT - 1), 2^(shiftPT - 1))` (`[-32, 31]` for
Kopis-768, `[-8, 7]` for Kopis-1024). -/
theorem roundErrRtVal_bounds (P : XiphosParams) (k : Fin (2 ^ P.shiftPT)) :
    -(2 ^ (P.shiftPT - 1) : ℤ) ≤ roundErrRtVal P k ∧
      roundErrRtVal P k < (2 ^ (P.shiftPT - 1) : ℤ) := by
  unfold roundErrRtVal
  have hpow : 2 ^ P.shiftPT = 2 * 2 ^ (P.shiftPT - 1) := by
    have hpos := P.shiftPT_pos
    have h : P.shiftPT = (P.shiftPT - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hk : k.val < 2 * 2 ^ (P.shiftPT - 1) := hpow ▸ k.isLt
  have hkZ : (k.val : ℤ) < 2 * (2 ^ (P.shiftPT - 1) : ℤ) := by exact_mod_cast hk
  omega

/-- `Nonempty` instance for `Fin (2 ^ k)` since `2 ^ k > 0`. -/
private instance instNonemptyFinTwoPow (k : ℕ) : Nonempty (Fin (2 ^ k)) :=
  ⟨⟨0, Nat.two_pow_pos k⟩⟩

/-- Uniform index distribution over the `2 ^ shiftQP` residues of `CompressToR10`. -/
noncomputable def roundErrRpIndexPMF (P : XiphosParams) : PMF (Fin (2 ^ P.shiftQP)) :=
  uniform (Fin (2 ^ P.shiftQP))

/-- Uniform `CompressToR10` rounding-error distribution over `ℤ` (supported on `[-3, 4]` for Kopis). -/
noncomputable def roundErrRpPMF (P : XiphosParams) : PMF ℤ :=
  (roundErrRpIndexPMF P).map (roundErrRpVal P)

/-- Uniform index distribution over the `2 ^ shiftPT` residues of `CompressToRt`. -/
noncomputable def roundErrRtIndexPMF (P : XiphosParams) : PMF (Fin (2 ^ P.shiftPT)) :=
  uniform (Fin (2 ^ P.shiftPT))

/-- Uniform `CompressToRt` rounding-error distribution over `ℤ` (supported on
`[-2^(shiftPT - 1), 2^(shiftPT - 1))`). -/
noncomputable def roundErrRtPMF (P : XiphosParams) : PMF ℤ :=
  (roundErrRtIndexPMF P).map (roundErrRtVal P)

/-- Kopis-768 `CompressToRt` rounding-error PMF (uniform on `[-32, 31]`, `64` values). -/
noncomputable def roundErrRt768PMF : PMF ℤ :=
  roundErrRtPMF xiphos768Params

/-- Kopis-1024 `CompressToRt` rounding-error PMF (uniform on `[-8, 7]`, `16` values). -/
noncomputable def roundErrRt1024PMF : PMF ℤ :=
  roundErrRtPMF xiphos1024Params

/-- Sample space for one independent `E * S` product term (`E` from `CompressToR10`, `S` from
`CBD_μ`). -/
abbrev ProdTermSample (P : XiphosParams) := Fin (2 ^ P.shiftQP) × Fin (P.μ + 1)

/-- Integer value `E * S` of a single product term in `pkeInnerNoiseQ`. -/
def prodTermVal (P : XiphosParams) (p : ProdTermSample P) : ℤ :=
  roundErrRpVal P p.1 * cbdVal P.μ p.2

/-- Independent joint distribution of one `(E, S)` pair (`E ~ roundErrRp`, `S ~ CBD_μ`). -/
noncomputable def prodTermSamplePMF (P : XiphosParams) : PMF (ProdTermSample P) :=
  prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ)

/-- Pushforward distribution on `ℤ` of one independent product term `Z = E * S`. -/
noncomputable def prodTermPMF (P : XiphosParams) : PMF ℤ :=
  (prodTermSamplePMF P).map (prodTermVal P)

/-- Reversing the binomial index `k ↦ μ - k` negates `cbdVal μ k` whenever `μ` is even. -/
theorem cbdVal_rev {μ : ℕ} (hμ : 2 ∣ μ) (k : Fin (μ + 1)) :
    cbdVal μ (Fin.rev k) = -cbdVal μ k := by
  unfold cbdVal
  have hrev : (Fin.rev k).val = μ - k.val := by
    simp [Fin.rev]
  have hk : k.val ≤ μ := Nat.lt_succ_iff.mp k.isLt
  obtain ⟨m, rfl⟩ := hμ
  have hdiv : 2 * m / 2 = m := Nat.mul_div_right m (by omega)
  rw [hrev, hdiv]
  omega

/-- `CBD_μ` is symmetric under index reversal: `cbdPMF μ (Fin.rev k) = cbdPMF μ k`. -/
theorem cbdPMF_rev (μ : ℕ) (k : Fin (μ + 1)) :
    cbdPMF μ (Fin.rev k) = cbdPMF μ k := by
  rw [cbdPMF_apply, cbdPMF_apply]
  have hrev : (Fin.rev k).val = μ - k.val := by simp [Fin.rev]
  have hk : k.val ≤ μ := Nat.lt_succ_iff.mp k.isLt
  rw [hrev, Nat.choose_symm hk]

/-- **Sign-invariance of the single-term MGF.** Because `S ~ CBD_μ` is symmetric (`S` and `-S`
have identical distribution), negating `prodTermVal` leaves `E[r ^ (E * S)]` unchanged. Thus the
negacyclic convolution signs `±1` and the subtraction in `e_{b'} ⋅ s - e_b ⋅ s'` do not alter any
term's MGF. -/
theorem prodTerm_mgf_neg (P : XiphosParams) (r : ℝ) :
    pmfExpect (prodTermSamplePMF P) (fun p => r ^ (-(prodTermVal P p))) =
      pmfExpect (prodTermSamplePMF P) (fun p => r ^ (prodTermVal P p)) := by
  unfold pmfExpect prodTermSamplePMF
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
  change (prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) (e, s)).toReal *
      r ^ (-(prodTermVal P (e, s))) =
    (prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) (e, Fin.rev s)).toReal *
      r ^ (prodTermVal P (e, Fin.rev s))
  rw [prodPMF_apply, prodPMF_apply, cbdPMF_rev]
  congr 2
  unfold prodTermVal
  rw [cbdVal_rev P.hμ_even s, mul_neg]

/-- Number `2 * ℓ * n` of independent `E * S` product terms contributing to each coefficient of
`pkeInnerNoiseQ = e_{b'} ⋅ s - e_b ⋅ s'` (`1536` for Kopis-768, `2048` for Kopis-1024). -/
def kopisInnerTerms (P : XiphosParams) : ℕ :=
  2 * P.ℓ * P.n

/-- Bridge equation: Kopis-768 has `1536 = 2 * 3 * 256` inner product terms per coefficient. -/
theorem kopis768_innerTerms_eq : kopisInnerTerms xiphos768Params = 1536 := rfl

/-- Bridge equation: Kopis-1024 has `2048 = 2 * 4 * 256` inner product terms per coefficient. -/
theorem kopis1024_innerTerms_eq : kopisInnerTerms xiphos1024Params = 2048 := rfl

/-- Sample space for one coefficient's noise in the independent-uniform Kopis noise model:
`2 * ℓ * n` independent `(E, S)` pairs plus one independent `CompressToRt` residue `e_cm`. -/
abbrev KopisCoeffSample (P : XiphosParams) :=
  (Fin (kopisInnerTerms P) → ProdTermSample P) × Fin (2 ^ P.shiftPT)

/-- Independent-uniform rounding-error distribution for a single coefficient of `pkeNoiseQ`. -/
noncomputable def kopisCoeffSamplePMF (P : XiphosParams) : PMF (KopisCoeffSample P) :=
  prodPMF (piPMF fun _ : Fin (kopisInnerTerms P) => prodTermSamplePMF P) (roundErrRtIndexPMF P)

/-- Modeled `R_q`-scale single-coefficient noise value
`(∑ i, E_i * S_i) + 2 ^ shiftQP * e_cm`, matching `pkeNoiseQ` in `Xiphos.Kopis.PKE`. -/
def kopisCoeffNoiseQ (P : XiphosParams) (ω : KopisCoeffSample P) : ℤ :=
  (∑ i : Fin (kopisInnerTerms P), prodTermVal P (ω.1 i)) +
    ((2 ^ P.shiftQP : ℕ) : ℤ) * roundErrRtVal P ω.2

/-- Exact `R_q`-scale single-coefficient decryption-failure predicate `z < -q/4 ∨ q/4 ≤ z`,
matching the exact negation of the sharp decryption bound `[-q/4, q/4)` in
`pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds`. -/
def kopisNoiseQExceeds (P : XiphosParams) (z : ℤ) : Prop :=
  z < -((P.q / 4 : ℕ) : ℤ) ∨ ((P.q / 4 : ℕ) : ℤ) ≤ z

/-- Computable `DecidablePred` instance for `kopisNoiseQExceeds P`. -/
instance instDecidablePredKopisNoiseQExceeds (P : XiphosParams) :
    DecidablePred (kopisNoiseQExceeds P) := fun z =>
  inferInstanceAs (Decidable (z < -((P.q / 4 : ℕ) : ℤ) ∨ ((P.q / 4 : ℕ) : ℤ) ≤ z))

/-- **Exact correspondence with `Xiphos.Kopis.PKE` correctness.** Whenever no coefficient of
`pkeNoiseQ` satisfies `kopisNoiseQExceeds`, `pkeDecrypt` recovers `m` identically. -/
theorem pkeDecrypt_eq_of_not_kopisNoiseQExceeds (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (h : ∀ k : Fin P.n, ¬ kopisNoiseQExceeds P ((pkeNoiseQ P A s s' m).coeff k)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m := by
  apply pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds P A s s' m
  intro k
  have hk := h k
  unfold kopisNoiseQExceeds at hk
  push Not at hk
  exact hk

/-! ## Exact rational MGF evaluation and geometric-series `e_cm` bound -/

/-- Computable exact rational MGF `E[r ^ (E * S)]` of a single product term at base `r : ℚ`. -/
def prodTermRatMGF (P : XiphosParams) (r : ℚ) : ℚ :=
  ∑ e : Fin (2 ^ P.shiftQP), ∑ s : Fin (P.μ + 1),
    (1 / (2 ^ P.shiftQP : ℚ)) * cbdWeight P.μ s * r ^ (roundErrRpVal P e * cbdVal P.μ s)

/-- `ENNReal.toReal` of `cbdPMF μ s` equals the real cast of the rational weight `cbdWeight μ s`. -/
private theorem cbdPMF_toReal_eq (μ : ℕ) (s : Fin (μ + 1)) :
    (cbdPMF μ s).toReal = (cbdWeight μ s : ℝ) := by
  rw [cbdPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  unfold cbdWeight
  push_cast
  rfl

/-- `ENNReal.toReal` of `roundErrRpIndexPMF P e` equals `1 / 2 ^ P.shiftQP`. -/
private theorem roundErrRpIndexPMF_toReal_eq (P : XiphosParams) (e : Fin (2 ^ P.shiftQP)) :
    (roundErrRpIndexPMF P e).toReal = (1 / (2 ^ P.shiftQP : ℚ) : ℝ) := by
  unfold roundErrRpIndexPMF Xiphos.Oracle.uniform
  rw [PMF.ofFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rw [one_div]

/-- `ENNReal.toReal` of `roundErrRtIndexPMF P k` equals `1 / 2 ^ P.shiftPT`. -/
private theorem roundErrRtIndexPMF_toReal_eq (P : XiphosParams) (k : Fin (2 ^ P.shiftPT)) :
    (roundErrRtIndexPMF P k).toReal = ((2 ^ P.shiftPT : ℝ))⁻¹ := by
  unfold roundErrRtIndexPMF Xiphos.Oracle.uniform
  rw [PMF.ofFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- The real MGF `E[(r : ℝ) ^ (E * S)]` equals the real cast of the computable rational MGF
`prodTermRatMGF P r`. -/
theorem pmfExpect_prodTerm_zpow_eq (P : XiphosParams) (r : ℚ) :
    pmfExpect (prodTermSamplePMF P) (fun p => (r : ℝ) ^ (prodTermVal P p)) =
      (prodTermRatMGF P r : ℝ) := by
  unfold pmfExpect prodTermSamplePMF prodTermRatMGF prodTermVal
  rw [Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [prodPMF_apply, ENNReal.toReal_mul, roundErrRpIndexPMF_toReal_eq, cbdPMF_toReal_eq]
  push_cast
  rfl

/-- Exact geometric-series upper bound on a uniform sum over `Fin (2 * L)` shifted by `-L`:
for `a > 1`, `(1 / (2 * L)) * ∑_{k=0}^{2L-1} a ^ (k - L) ≤ a ^ L / (2 * L * (a - 1))`. -/
private theorem uniform_shifted_geom_sum_le {a : ℝ} (ha : 1 < a) (L : ℕ) (hL : 0 < L) :
    ((2 * L : ℝ))⁻¹ * (∑ k : Fin (2 * L), a ^ ((k.val : ℤ) - (L : ℤ))) ≤
      a ^ L / ((2 * L : ℝ) * (a - 1)) := by
  have hapos : 0 < a := by linarith
  have ha0 : a ≠ 0 := hapos.ne'
  have ha1 : 0 < a - 1 := by linarith
  have h2L : (0 : ℝ) < (2 * L : ℝ) := by positivity
  -- Factor out `a ^ (-L)` to obtain a standard geometric series `∑_{k=0}^{2L-1} a^k`.
  have hfac :
      ∑ k : Fin (2 * L), a ^ ((k.val : ℤ) - (L : ℤ)) =
        a ^ (-(L : ℤ)) * ∑ k ∈ Finset.range (2 * L), a ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => a ^ k) (2 * L), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg, add_comm, zpow_add₀ ha0, zpow_natCast]
  rw [hfac]
  have hgeom : (∑ k ∈ Finset.range (2 * L), a ^ k) * (a - 1) = a ^ (2 * L) - 1 :=
    geom_sum_mul a (2 * L)
  have hsum_eq : ∑ k ∈ Finset.range (2 * L), a ^ k = (a ^ (2 * L) - 1) / (a - 1) :=
    eq_div_of_mul_eq ha1.ne' hgeom
  rw [hsum_eq]
  have hnum : a ^ (-(L : ℤ)) * (a ^ (2 * L) - 1) ≤ a ^ L := by
    have hmul : a ^ (-(L : ℤ)) * a ^ (2 * L) = a ^ L := by
      rw [← zpow_natCast a (2 * L), ← zpow_add₀ ha0]
      have hexp : -(L : ℤ) + ((2 * L : ℕ) : ℤ) = (L : ℤ) := by push_cast; omega
      rw [hexp, zpow_natCast]
    have hpos_neg : 0 ≤ a ^ (-(L : ℤ)) := zpow_nonneg hapos.le _
    calc a ^ (-(L : ℤ)) * (a ^ (2 * L) - 1)
        = a ^ (-(L : ℤ)) * a ^ (2 * L) - a ^ (-(L : ℤ)) := by ring
      _ = a ^ L - a ^ (-(L : ℤ)) := by rw [hmul]
      _ ≤ a ^ L := sub_le_self _ hpos_neg
  calc ((2 * L : ℝ))⁻¹ * (a ^ (-(L : ℤ)) * ((a ^ (2 * L) - 1) / (a - 1)))
      = (a ^ (-(L : ℤ)) * (a ^ (2 * L) - 1)) / ((2 * L : ℝ) * (a - 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv ((2 * L : ℝ)) (a - 1)]
        ring
    _ ≤ a ^ L / ((2 * L : ℝ) * (a - 1)) :=
        div_le_div_of_nonneg_right hnum (mul_nonneg h2L.le ha1.le)

/-- Power-of-two factorization `2 ^ P.shiftPT = 2 * 2 ^ (P.shiftPT - 1)`. -/
private theorem two_pow_shiftPT_eq_two_mul (P : XiphosParams) :
    2 ^ P.shiftPT = 2 * 2 ^ (P.shiftPT - 1) := by
  have hpos := P.shiftPT_pos
  have h : P.shiftPT = (P.shiftPT - 1) + 1 := by omega
  conv_lhs => rw [h]
  rw [Nat.pow_succ, Nat.mul_comm]

/-- **Geometric-series MGF upper bound for `2^shiftQP * e_cm` (upper tail).** For any rational
`r > 1`, `E[r ^ (2^shiftQP * e_cm)] ≤ r ^ (2^shiftQP * 2^(shiftPT - 1)) / (2^shiftPT * (r^(2^shiftQP) - 1))`. -/
theorem pmfExpect_roundErrRt_zpow_le (P : XiphosParams) {r : ℚ} (hr : 1 < r) :
    pmfExpect (roundErrRtIndexPMF P)
        (fun k => (r : ℝ) ^ (((2 ^ P.shiftQP : ℕ) : ℤ) * roundErrRtVal P k)) ≤
      ((r ^ (2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1)) /
        ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1)) : ℚ) : ℝ) := by
  set S : ℕ := 2 ^ P.shiftQP
  set L : ℕ := 2 ^ (P.shiftPT - 1)
  have hSpos : 0 < S := Nat.two_pow_pos P.shiftQP
  have hLpos : 0 < L := Nat.two_pow_pos (P.shiftPT - 1)
  have h2L : 2 ^ P.shiftPT = 2 * L := two_pow_shiftPT_eq_two_mul P
  have h2LR : (2 ^ P.shiftPT : ℝ) = 2 * (L : ℝ) := by exact_mod_cast h2L
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have ha : (1 : ℝ) < (r : ℝ) ^ S := one_lt_pow₀ hrR hSpos.ne'
  unfold pmfExpect
  simp_rw [roundErrRtIndexPMF_toReal_eq, ← Finset.mul_sum]
  have hrew :
      ∑ k : Fin (2 ^ P.shiftPT), (r : ℝ) ^ ((S : ℤ) * roundErrRtVal P k) =
        ∑ k : Fin (2 * L), ((r : ℝ) ^ S) ^ ((k.val : ℤ) - (L : ℤ)) := by
    refine Fintype.sum_equiv (finCongr h2L) _ _ fun k => ?_
    unfold roundErrRtVal
    have hval : ((finCongr h2L) k).val = k.val := rfl
    rw [hval, ← zpow_natCast (r : ℝ) S, ← zpow_mul]
    rfl
  rw [hrew, h2LR]
  have hbound := uniform_shifted_geom_sum_le ha L hLpos
  push_cast at hbound ⊢
  rw [h2LR]
  calc ((2 : ℝ) * (L : ℝ))⁻¹ * ∑ k : Fin (2 * L), ((r : ℝ) ^ S) ^ ((k.val : ℤ) - (L : ℤ))
      ≤ ((r : ℝ) ^ S) ^ L / ((2 : ℝ) * (L : ℝ) * ((r : ℝ) ^ S - 1)) := hbound
    _ = (r : ℝ) ^ (S * L) / ((2 : ℝ) * (L : ℝ) * ((r : ℝ) ^ S - 1)) := by
        rw [← pow_mul]

/-- **Geometric-series MGF upper bound for `-(2^shiftQP * e_cm)` (lower tail).** Because
`e_cm ∈ [-L, L - 1]` has negation `-e_cm ∈ [-(L - 1), L]`, reversing `Fin (2 * L)` shifts the
geometric sum by one factor of `r ^ (2^shiftQP)`. -/
theorem pmfExpect_roundErrRt_neg_zpow_le (P : XiphosParams) {r : ℚ} (hr : 1 < r) :
    pmfExpect (roundErrRtIndexPMF P)
        (fun k => (r : ℝ) ^ (-(((2 ^ P.shiftQP : ℕ) : ℤ) * roundErrRtVal P k))) ≤
      ((r ^ (2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1) + 2 ^ P.shiftQP) /
        ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1)) : ℚ) : ℝ) := by
  set S : ℕ := 2 ^ P.shiftQP
  set L : ℕ := 2 ^ (P.shiftPT - 1)
  have hSpos : 0 < S := Nat.two_pow_pos P.shiftQP
  have hLpos : 0 < L := Nat.two_pow_pos (P.shiftPT - 1)
  have h2L : 2 ^ P.shiftPT = 2 * L := two_pow_shiftPT_eq_two_mul P
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  -- Re-index `k ↦ Fin.rev k` on `Fin (2 * L)`: `-(k - L) = (rev k - L) + 1`.
  have hshift :
      pmfExpect (roundErrRtIndexPMF P)
          (fun k => (r : ℝ) ^ (-((S : ℤ) * roundErrRtVal P k))) =
        (r : ℝ) ^ S *
          pmfExpect (roundErrRtIndexPMF P)
            (fun k => (r : ℝ) ^ ((S : ℤ) * roundErrRtVal P k)) := by
    unfold pmfExpect
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    change (roundErrRtIndexPMF P k).toReal * (r : ℝ) ^ (-((S : ℤ) * roundErrRtVal P k)) =
      (r : ℝ) ^ S *
        ((roundErrRtIndexPMF P (Fin.rev k)).toReal *
          (r : ℝ) ^ ((S : ℤ) * roundErrRtVal P (Fin.rev k)))
    rw [roundErrRtIndexPMF_toReal_eq, roundErrRtIndexPMF_toReal_eq]
    have hrev_val : -(roundErrRtVal P k) = roundErrRtVal P (Fin.rev k) + 1 := by
      unfold roundErrRtVal
      have hrev : (Fin.rev k).val = 2 ^ P.shiftPT - (k.val + 1) := by simp [Fin.rev]
      have hk : k.val < 2 ^ P.shiftPT := k.isLt
      have hLcast : (2 ^ (P.shiftPT - 1) : ℤ) = (L : ℤ) := by norm_cast
      have h2Lcast : ((2 ^ P.shiftPT : ℕ) : ℤ) = 2 * (L : ℤ) := by exact_mod_cast h2L
      rw [hrev, hLcast]
      omega
    have hexp : -((S : ℤ) * roundErrRtVal P k) =
        (S : ℤ) + (S : ℤ) * roundErrRtVal P (Fin.rev k) := by
      rw [← mul_neg, hrev_val, mul_add, mul_one, add_comm]
    rw [hexp, zpow_add₀ hr0, zpow_natCast]
    ring
  rw [hshift]
  have hup := pmfExpect_roundErrRt_zpow_le P hr
  have hmul := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ S)
  refine hmul.trans_eq ?_
  push_cast
  rw [pow_add]
  ring

/-- **Master rational Chernoff bound for a single Kopis noise coefficient.** For any parameter set
`P`, rational base `r > 1`, and rational upper bound `M ≥ prodTermRatMGF P r`, the probability
that `kopisCoeffNoiseQ P` falls outside `[-q/4, q/4)` is bounded by a closed-form rational
expression in `(M, r)`. -/
theorem kopis_single_coeff_chernoff_prob_le (P : XiphosParams) {r M : ℚ}
    (hr : 1 < r) (hM : prodTermRatMGF P r ≤ M)
    (hmargin : 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1) ≤ P.q / 4) :
    pmfProb (kopisCoeffSamplePMF P)
        (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤
      (((M ^ kopisInnerTerms P /
          r ^ (P.q / 4 - 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1))) *
        ((1 + r ^ (2 ^ P.shiftQP - 1)) /
          ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1))) : ℚ) : ℝ) := by
  set N : ℕ := kopisInnerTerms P
  set S : ℕ := 2 ^ P.shiftQP
  set L : ℕ := 2 ^ (P.shiftPT - 1)
  set Q : ℕ := P.q / 4
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr0 : (r : ℝ) ≠ 0 := hrpos.ne'
  have hMnn : (0 : ℝ) ≤ (prodTermRatMGF P r : ℝ) := by
    rw [← pmfExpect_prodTerm_zpow_eq P r]
    unfold pmfExpect
    exact Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  have hMR : (prodTermRatMGF P r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) ≤ (M : ℝ) := hMnn.trans hMR
  -- Apply the rational-base asymmetric Chernoff inequality directly to `kopisCoeffSamplePMF P`.
  have hch := chernoff_zpow_sum_add_asymm_prob_le
    (fun _ : Fin N => prodTermSamplePMF P) (roundErrRtIndexPMF P)
    (fun _ p => prodTermVal P p) (fun k => ((S : ℕ) : ℤ) * roundErrRtVal P k)
    hrR (Q : ℤ)
  -- Evaluate the i.i.d. product of single-term MGFs (identical for `+` and `-` by `prodTerm_mgf_neg`).
  have hprod_pos :
      (∏ _i : Fin N, pmfExpect (prodTermSamplePMF P) (fun p => (r : ℝ) ^ (prodTermVal P p))) =
        (prodTermRatMGF P r : ℝ) ^ N := by
    simp_rw [pmfExpect_prodTerm_zpow_eq P r, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_neg :
      (∏ _i : Fin N, pmfExpect (prodTermSamplePMF P) (fun p => (r : ℝ) ^ (-(prodTermVal P p)))) =
        (prodTermRatMGF P r : ℝ) ^ N := by
    simp_rw [prodTerm_mgf_neg P (r : ℝ), pmfExpect_prodTerm_zpow_eq P r,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod_pos, hprod_neg] at hch
  have hMpow : (prodTermRatMGF P r : ℝ) ^ N ≤ (M : ℝ) ^ N := pow_le_pow_left₀ hMnn hMR N
  have hcm_u := pmfExpect_roundErrRt_zpow_le P hr
  have hcm_l := pmfExpect_roundErrRt_neg_zpow_le P hr
  have hcm_u_nn : 0 ≤ pmfExpect (roundErrRtIndexPMF P)
      (fun k => (r : ℝ) ^ (((S : ℕ) : ℤ) * roundErrRtVal P k)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  have hcm_l_nn : 0 ≤ pmfExpect (roundErrRtIndexPMF P)
      (fun k => (r : ℝ) ^ (-(((S : ℕ) : ℤ) * roundErrRtVal P k))) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  -- Combine upper and lower bounds and cancel `r ^ (S * L)` against `r ^ (-Q)`.
  have hSpos : 1 ≤ S := Nat.two_pow_pos P.shiftQP
  have hupper :
      (r : ℝ) ^ (-(Q : ℤ)) * (prodTermRatMGF P r : ℝ) ^ N *
        pmfExpect (roundErrRtIndexPMF P)
          (fun k => (r : ℝ) ^ (((S : ℕ) : ℤ) * roundErrRtVal P k)) ≤
      (r : ℝ) ^ (-(Q : ℤ)) * (M : ℝ) ^ N *
        ((r ^ (S * L) / ((2 ^ P.shiftPT : ℚ) * (r ^ S - 1)) : ℚ) : ℝ) := by
    have h1 : (r : ℝ) ^ (-(Q : ℤ)) * (prodTermRatMGF P r : ℝ) ^ N ≤
        (r : ℝ) ^ (-(Q : ℤ)) * (M : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left hMpow (zpow_nonneg hrpos.le _)
    exact mul_le_mul h1 hcm_u hcm_u_nn (mul_nonneg (zpow_nonneg hrpos.le _) (pow_nonneg hMpos N))
  have hlower :
      (r : ℝ) ^ (-((Q : ℤ) + 1)) * (prodTermRatMGF P r : ℝ) ^ N *
        pmfExpect (roundErrRtIndexPMF P)
          (fun k => (r : ℝ) ^ (-(((S : ℕ) : ℤ) * roundErrRtVal P k))) ≤
      (r : ℝ) ^ (-((Q : ℤ) + 1)) * (M : ℝ) ^ N *
        ((r ^ (S * L + S) / ((2 ^ P.shiftPT : ℚ) * (r ^ S - 1)) : ℚ) : ℝ) := by
    have h1 : (r : ℝ) ^ (-((Q : ℤ) + 1)) * (prodTermRatMGF P r : ℝ) ^ N ≤
        (r : ℝ) ^ (-((Q : ℤ) + 1)) * (M : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left hMpow (zpow_nonneg hrpos.le _)
    exact mul_le_mul h1 hcm_l hcm_l_nn (mul_nonneg (zpow_nonneg hrpos.le _) (pow_nonneg hMpos N))
  refine hch.trans ((add_le_add hupper hlower).trans_eq ?_)
  -- Algebraic simplification of exponents: `Q = (Q - S*L) + S*L` and `S = (S - 1) + 1`.
  have hQeq : Q = (Q - S * L) + S * L := (Nat.sub_add_cancel hmargin).symm
  have hSeq : S = (S - 1) + 1 := (Nat.sub_add_cancel hSpos).symm
  have hcancel_u : (r : ℝ) ^ (-(Q : ℤ)) * (r : ℝ) ^ (S * L) = ((r : ℝ) ^ (Q - S * L))⁻¹ := by
    rw [← zpow_natCast (r : ℝ) (S * L), ← zpow_add₀ hr0, ← zpow_natCast (r : ℝ) (Q - S * L),
      ← zpow_neg]
    congr 1
    omega
  have hcancel_l :
      (r : ℝ) ^ (-((Q : ℤ) + 1)) * (r : ℝ) ^ (S * L + S) =
        ((r : ℝ) ^ (Q - S * L))⁻¹ * (r : ℝ) ^ (S - 1) := by
    rw [← zpow_natCast (r : ℝ) (S * L + S), ← zpow_add₀ hr0,
      ← zpow_natCast (r : ℝ) (Q - S * L), ← zpow_neg,
      ← zpow_natCast (r : ℝ) (S - 1), ← zpow_add₀ hr0]
    congr 1
    omega
  push_cast
  have hfactor :
      (r : ℝ) ^ (-(Q : ℤ)) * (M : ℝ) ^ N *
          ((r : ℝ) ^ (S * L) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) +
        (r : ℝ) ^ (-((Q : ℤ) + 1)) * (M : ℝ) ^ N *
          ((r : ℝ) ^ (S * L + S) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) =
      ((M : ℝ) ^ N / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) *
        ((r : ℝ) ^ (-(Q : ℤ)) * (r : ℝ) ^ (S * L) +
          (r : ℝ) ^ (-((Q : ℤ) + 1)) * (r : ℝ) ^ (S * L + S)) := by
    ring
  rw [hfactor, hcancel_u, hcancel_l]
  ring

/-! ## Dyadic squaring helper and exact rational MGF bounds -/

/-- One dyadic squaring step avoiding large exponents in `norm_num`: if `0 ≤ x ≤ a / 2^k`,
`a ^ 2 * 2 ^ δ ≤ b`, and `2 * k + δ = k'`, then `x ^ 2 ≤ b / 2 ^ k'`. Taking `k'` via an
explicit equality avoids kernel `isDefEq` reduction on large powers of `2`. -/
private theorem dyadic_sq_le {x a b : ℚ} {k k' : ℕ} (δ : ℕ)
    (hx0 : 0 ≤ x) (hx : x ≤ a / (2 ^ k : ℚ)) (hab : a ^ 2 * (2 ^ δ : ℚ) ≤ b)
    (hk : 2 * k + δ = k') :
    x ^ 2 ≤ b / (2 ^ k' : ℚ) := by
  subst hk
  have hsq : x ^ 2 ≤ (a / (2 ^ k : ℚ)) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have hrew : (a / (2 ^ k : ℚ)) ^ 2 = (a ^ 2 * (2 ^ δ : ℚ)) / (2 ^ (2 * k + δ) : ℚ) := by
    have h2 : (2 ^ δ : ℚ) ≠ 0 := by positivity
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_add, mul_div_mul_right _ _ h2]
  exact hsq.trans (hrew ▸ div_le_div_of_nonneg_right hab (by positivity))

/-- Final dyadic combination step: if `0 ≤ x ≤ a / 2^k`, `0 ≤ p ≤ p_hi`, `a * p_hi * 2 ^ δ ≤ 1`,
and `k + δ = m`, then `x * p ≤ (2 ^ m)⁻¹`. -/
private theorem dyadic_mul_le_inv_two_pow {x p a p_hi : ℚ} {k m : ℕ} (δ : ℕ)
    (hx0 : 0 ≤ x) (hp0 : 0 ≤ p)
    (hx : x ≤ a / (2 ^ k : ℚ)) (hp : p ≤ p_hi)
    (hprod : a * p_hi * (2 ^ δ : ℚ) ≤ 1) (hm : k + δ = m) :
    x * p ≤ (2 ^ m : ℚ)⁻¹ := by
  subst hm
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ a / (2 ^ k : ℚ) := hx0.trans hx
    exact (div_nonneg_iff.mp h1).resolve_right
      (fun h => by linarith [h.2, show (0 : ℚ) < 2 ^ k by positivity]) |>.1
  have h1 : x * p ≤ (a / (2 ^ k : ℚ)) * p_hi := mul_le_mul hx hp hp0 (div_nonneg ha0 (by positivity))
  have h2 : (a / (2 ^ k : ℚ)) * p_hi = (a * p_hi * (2 ^ δ : ℚ)) / (2 ^ (k + δ) : ℚ) := by
    have h2δ : (2 ^ δ : ℚ) ≠ 0 := by positivity
    rw [pow_add]
    field_simp
  refine h1.trans (h2 ▸ ?_)
  rw [← one_div]
  exact div_le_div_of_nonneg_right hprod (by positivity)

/-- Abstract 8-fold squaring identity `(((((((y^2)^2)^2)^2)^2)^2)^2)^2 = y^256` on a free
variable `y : ℚ` so concrete proofs never trigger `whnf` on `256`-th powers of rational literals. -/
private theorem sq8_eq_pow256 (y : ℚ) :
    (((((((y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = y ^ 256 := by ring

/-- Abstract 6-fold squaring identity `(((((y^2)^2)^2)^2)^2)^2 = y^64` on a free variable `y : ℚ`. -/
private theorem sq6_eq_pow64 (y : ℚ) :
    (((((y ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = y ^ 64 := by ring

/-- Abstract exponent-factorization identity for rational quotients:
`a ^ (p * k) / b ^ (q * k) = (a ^ p / b ^ q) ^ k`. -/
private theorem div_pow_mul_eq (a b : ℚ) (p q k : ℕ) :
    a ^ (p * k) / b ^ (q * k) = (a ^ p / b ^ q) ^ k := by
  rw [div_pow, ← pow_mul, ← pow_mul]

/-- Inner `CBD_8` MGF sum for a fixed integer rounding error `e : ℤ` and base `r : ℚ`. -/
private theorem cbd8_inner_mgf_eq (r : ℚ) (e : ℤ) :
    (∑ s : Fin 9, (1 / 8 : ℚ) * cbdWeight 8 s * r ^ (e * cbdVal 8 s)) =
      (70 +
        56 * (r ^ e + r ^ (-e)) +
        28 * (r ^ (2 * e) + r ^ (-(2 * e))) +
        8 * (r ^ (3 * e) + r ^ (-(3 * e))) +
        (r ^ (4 * e) + r ^ (-(4 * e)))) / 2048 := by
  have hrange :
      (∑ s : Fin 9, (1 / 8 : ℚ) * cbdWeight 8 s * r ^ (e * cbdVal 8 s)) =
        ∑ k ∈ Finset.range 9,
          (1 / 8 : ℚ) * ((Nat.choose 8 k : ℚ) / (2 ^ 8 : ℚ)) * r ^ (e * ((k : ℤ) - 4)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hrange]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : (Nat.choose 8 0 : ℚ) = 1 := by decide
  have hc1 : (Nat.choose 8 1 : ℚ) = 8 := by decide
  have hc2 : (Nat.choose 8 2 : ℚ) = 28 := by decide
  have hc3 : (Nat.choose 8 3 : ℚ) = 56 := by decide
  have hc4 : (Nat.choose 8 4 : ℚ) = 70 := by decide
  have hc5 : (Nat.choose 8 5 : ℚ) = 56 := by decide
  have hc6 : (Nat.choose 8 6 : ℚ) = 28 := by decide
  have hc7 : (Nat.choose 8 7 : ℚ) = 8 := by decide
  have hc8 : (Nat.choose 8 8 : ℚ) = 1 := by decide
  have he0 : e * (((4 : ℕ) : ℤ) - 4) = 0 := by omega
  have he1 : e * (((5 : ℕ) : ℤ) - 4) = e := by omega
  have hem1 : e * (((3 : ℕ) : ℤ) - 4) = -e := by omega
  have he2 : e * (((6 : ℕ) : ℤ) - 4) = 2 * e := by omega
  have hem2 : e * (((2 : ℕ) : ℤ) - 4) = -(2 * e) := by omega
  have he3 : e * (((7 : ℕ) : ℤ) - 4) = 3 * e := by omega
  have hem3 : e * (((1 : ℕ) : ℤ) - 4) = -(3 * e) := by omega
  have he4 : e * (((8 : ℕ) : ℤ) - 4) = 4 * e := by omega
  have hem4 : e * (((0 : ℕ) : ℤ) - 4) = -(4 * e) := by omega
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    he0, he1, hem1, he2, hem2, he3, hem3, he4, hem4, zpow_zero]
  ring

/-- Grouped closed-form expression for the Kopis-768 single-term rational MGF at any `r : ℚ`,
collecting the `72` `(E, S)` pairs by `|E * S| ∈ {0, 1, 2, 3, 4, 6, 8, 9, 12, 16}` via
`cbd8_inner_mgf_eq` so `norm_num` evaluates `prodTermRatMGF xiphos768Params (31 / 28)` quickly. -/
private theorem prodTermRatMGF_kopis768_eq (r : ℚ) :
    prodTermRatMGF xiphos768Params r =
      (746 +
        112 * (r ^ 1 + (r ^ 1)⁻¹) +
        168 * (r ^ 2 + (r ^ 2)⁻¹) +
        128 * (r ^ 3 + (r ^ 3)⁻¹) +
        114 * (r ^ 4 + (r ^ 4)⁻¹) +
        72 * (r ^ 6 + (r ^ 6)⁻¹) +
        30 * (r ^ 8 + (r ^ 8)⁻¹) +
        16 * (r ^ 9 + (r ^ 9)⁻¹) +
        10 * (r ^ 12 + (r ^ 12)⁻¹) +
        (r ^ 16 + (r ^ 16)⁻¹)) / 2048 := by
  unfold prodTermRatMGF
  have hrew :
      (∑ e : Fin (2 ^ xiphos768Params.shiftQP), ∑ s : Fin (xiphos768Params.μ + 1),
          (1 / (2 ^ xiphos768Params.shiftQP : ℚ)) * cbdWeight xiphos768Params.μ s *
            r ^ (roundErrRpVal xiphos768Params e * cbdVal xiphos768Params.μ s)) =
      ∑ k ∈ Finset.range 8, ∑ s : Fin 9,
          (1 / 8 : ℚ) * cbdWeight 8 s * r ^ (((4 : ℤ) - (k : ℤ)) * cbdVal 8 s) := by
    have hpow8 : (2 ^ xiphos768Params.shiftQP : ℚ) = 8 := by
      norm_num [xiphos768Params, XiphosParams.shiftQP]
    rw [← Fin.sum_univ_eq_sum_range]
    change ∑ e : Fin 8, ∑ s : Fin 9,
      (1 / (2 ^ xiphos768Params.shiftQP : ℚ)) * cbdWeight 8 s *
        r ^ (roundErrRpVal xiphos768Params e * cbdVal 8 s) = _
    simp_rw [hpow8, roundErrRpVal, xiphos768Params_h1]
    rfl
  rw [hrew]
  simp_rw [cbd8_inner_mgf_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Int.reduceSub, Int.reduceMul,
    zpow_neg, zpow_ofNat, inv_inv]
  ring

/-- Exact rational upper bound on the Kopis-768 single-term MGF at `r = 31 / 28`:
`prodTermRatMGF xiphos768Params (31 / 28) ≤ 105987 / 100000`. -/
private theorem prodTermRatMGF_kopis768_le :
    prodTermRatMGF xiphos768Params (31 / 28) ≤ 105987 / 100000 := by
  rw [prodTermRatMGF_kopis768_eq (31 / 28)]
  norm_num

/-- Inner `CBD_6` MGF sum for a fixed integer rounding error `e : ℤ` and base `r : ℚ`. -/
private theorem cbd6_inner_mgf_eq (r : ℚ) (e : ℤ) :
    (∑ s : Fin 7, (1 / 8 : ℚ) * cbdWeight 6 s * r ^ (e * cbdVal 6 s)) =
      (20 +
        15 * (r ^ e + r ^ (-e)) +
        6 * (r ^ (2 * e) + r ^ (-(2 * e))) +
        (r ^ (3 * e) + r ^ (-(3 * e)))) / 512 := by
  have hrange :
      (∑ s : Fin 7, (1 / 8 : ℚ) * cbdWeight 6 s * r ^ (e * cbdVal 6 s)) =
        ∑ k ∈ Finset.range 7,
          (1 / 8 : ℚ) * ((Nat.choose 6 k : ℚ) / (2 ^ 6 : ℚ)) * r ^ (e * ((k : ℤ) - 3)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [hrange]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc0 : (Nat.choose 6 0 : ℚ) = 1 := by decide
  have hc1 : (Nat.choose 6 1 : ℚ) = 6 := by decide
  have hc2 : (Nat.choose 6 2 : ℚ) = 15 := by decide
  have hc3 : (Nat.choose 6 3 : ℚ) = 20 := by decide
  have hc4 : (Nat.choose 6 4 : ℚ) = 15 := by decide
  have hc5 : (Nat.choose 6 5 : ℚ) = 6 := by decide
  have hc6 : (Nat.choose 6 6 : ℚ) = 1 := by decide
  have he0 : e * (((3 : ℕ) : ℤ) - 3) = 0 := by omega
  have he1 : e * (((4 : ℕ) : ℤ) - 3) = e := by omega
  have hem1 : e * (((2 : ℕ) : ℤ) - 3) = -e := by omega
  have he2 : e * (((5 : ℕ) : ℤ) - 3) = 2 * e := by omega
  have hem2 : e * (((1 : ℕ) : ℤ) - 3) = -(2 * e) := by omega
  have he3 : e * (((6 : ℕ) : ℤ) - 3) = 3 * e := by omega
  have hem3 : e * (((0 : ℕ) : ℤ) - 3) = -(3 * e) := by omega
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6,
    he0, he1, hem1, he2, hem2, he3, hem3, zpow_zero]
  ring

/-- Grouped closed-form expression for the Kopis-1024 single-term rational MGF at any `r : ℚ`,
collecting the `56` `(E, S)` pairs by `|E * S| ∈ {0, 1, 2, 3, 4, 6, 8, 9, 12}`. -/
private theorem prodTermRatMGF_kopis1024_eq (r : ℚ) :
    prodTermRatMGF xiphos1024Params r =
      (204 +
        30 * (r ^ 1 + (r ^ 1)⁻¹) +
        42 * (r ^ 2 + (r ^ 2)⁻¹) +
        32 * (r ^ 3 + (r ^ 3)⁻¹) +
        27 * (r ^ 4 + (r ^ 4)⁻¹) +
        14 * (r ^ 6 + (r ^ 6)⁻¹) +
        6 * (r ^ 8 + (r ^ 8)⁻¹) +
        2 * (r ^ 9 + (r ^ 9)⁻¹) +
        (r ^ 12 + (r ^ 12)⁻¹)) / 512 := by
  unfold prodTermRatMGF
  have hrew :
      (∑ e : Fin (2 ^ xiphos1024Params.shiftQP), ∑ s : Fin (xiphos1024Params.μ + 1),
          (1 / (2 ^ xiphos1024Params.shiftQP : ℚ)) * cbdWeight xiphos1024Params.μ s *
            r ^ (roundErrRpVal xiphos1024Params e * cbdVal xiphos1024Params.μ s)) =
      ∑ k ∈ Finset.range 8, ∑ s : Fin 7,
          (1 / 8 : ℚ) * cbdWeight 6 s * r ^ (((4 : ℤ) - (k : ℤ)) * cbdVal 6 s) := by
    have hpow8 : (2 ^ xiphos1024Params.shiftQP : ℚ) = 8 := by
      norm_num [xiphos1024Params, XiphosParams.shiftQP]
    rw [← Fin.sum_univ_eq_sum_range]
    change ∑ e : Fin 8, ∑ s : Fin 7,
      (1 / (2 ^ xiphos1024Params.shiftQP : ℚ)) * cbdWeight 6 s *
        r ^ (roundErrRpVal xiphos1024Params e * cbdVal 6 s) = _
    simp_rw [hpow8, roundErrRpVal, xiphos1024Params_h1]
    rfl
  rw [hrew]
  simp_rw [cbd6_inner_mgf_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Int.reduceSub, Int.reduceMul,
    zpow_neg, zpow_ofNat, inv_inv]
  ring

/-- Exact rational upper bound on the Kopis-1024 single-term MGF at `r = 9 / 8`:
`prodTermRatMGF xiphos1024Params (9 / 8) ≤ 10601 / 10000`. -/
private theorem prodTermRatMGF_kopis1024_le :
    prodTermRatMGF xiphos1024Params (9 / 8) ≤ 10601 / 10000 := by
  rw [prodTermRatMGF_kopis1024_eq (9 / 8)]
  norm_num

/-! ## Concrete Kopis-768 and Kopis-1024 DFR bounds -/

/-- Exact rational Chernoff arithmetic for Kopis-768: using `1536 = 6 * 256`, `1792 = 7 * 256`,
and an 8-step dyadic squaring chain, proves the rational single-coefficient bound is `≤ 2 ^ (-139)`. -/
private theorem kopis768_chernoff_rat_le :
    (((105987 / 100000 : ℚ) ^ 1536 / (31 / 28 : ℚ) ^ 1792) *
      ((1 + (31 / 28 : ℚ) ^ 7) / ((64 : ℚ) * ((31 / 28 : ℚ) ^ 8 - 1)))) ≤ (2 ^ 139 : ℚ)⁻¹ := by
  have hm1 : 1536 = 6 * 256 := rfl
  have hm2 : 1792 = 7 * 256 := rfl
  rw [hm1, hm2, div_pow_mul_eq]
  generalize hxdef : (105987 / 100000 : ℚ) ^ 6 / (31 / 28 : ℚ) ^ 7 = x
  have hx0 : 0 ≤ x := by rw [← hxdef]; positivity
  -- 8 dyadic squaring steps on abstract `x` (`x → x^2 → ... → x^256 ≤ (818816 / 10^6) / 2^134`).
  have h0 : x ≤ (695169 / 1000000 : ℚ) / (2 ^ 0 : ℚ) := by rw [← hxdef]; norm_num
  have h1 : x ^ 2 ≤ (966520 / 1000000 : ℚ) / (2 ^ 1 : ℚ) :=
    dyadic_sq_le 1 hx0 h0 (by norm_num) rfl
  have h2 : (x ^ 2) ^ 2 ≤ (934161 / 1000000 : ℚ) / (2 ^ 2 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h1 (by norm_num) rfl
  have h3 : ((x ^ 2) ^ 2) ^ 2 ≤ (872657 / 1000000 : ℚ) / (2 ^ 4 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h2 (by norm_num) rfl
  have h4 : (((x ^ 2) ^ 2) ^ 2) ^ 2 ≤ (761531 / 1000000 : ℚ) / (2 ^ 8 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h3 (by norm_num) rfl
  have h5 : ((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (579930 / 1000000 : ℚ) / (2 ^ 16 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h4 (by norm_num) rfl
  have h6 : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (672638 / 1000000 : ℚ) / (2 ^ 33 : ℚ) :=
    dyadic_sq_le 1 (sq_nonneg _) h5 (by norm_num) rfl
  have h7 : ((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (904884 / 1000000 : ℚ) / (2 ^ 67 : ℚ) :=
    dyadic_sq_le 1 (sq_nonneg _) h6 (by norm_num) rfl
  have h8 : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤
      (818816 / 1000000 : ℚ) / (2 ^ 134 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h7 (by norm_num) rfl
  have h256 : x ^ 256 ≤ (818816 / 1000000 : ℚ) / (2 ^ 134 : ℚ) :=
    sq8_eq_pow256 x ▸ h8
  have hpref : (1 + (31 / 28 : ℚ) ^ 7) / ((64 : ℚ) * ((31 / 28 : ℚ) ^ 8 - 1)) ≤ 189 / 5000 := by
    norm_num
  have hpref0 : 0 ≤ (1 + (31 / 28 : ℚ) ^ 7) / ((64 : ℚ) * ((31 / 28 : ℚ) ^ 8 - 1)) := by
    norm_num
  exact dyadic_mul_le_inv_two_pow 5 (pow_nonneg hx0 256) hpref0 h256 hpref (by norm_num) rfl

/-- **Kopis-768 single-coefficient DFR bound (`≤ 2 ^ (-139)`).** Under the independent-uniform
rounding-error model (`e_b, e_{b'} ~ U([-3, 4])`, `s, s' ~ CBD_8`, `e_cm ~ U([-32, 31])`), the
probability that a single coefficient of `pkeNoiseQ` falls outside `[-2048, 2048)` is at most
`2 ^ (-139)` (both in `ℝ` and in `ℝ≥0∞`). -/
theorem kopis768_single_coeff_dfr_error_bound :
    pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
      (2 ^ 139 : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF xiphos768Params).toOuterMeasure
        {ω | kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)} ≤
      ((2 : ℝ≥0∞) ^ 139)⁻¹ := by
  have hch := kopis_single_coeff_chernoff_prob_le xiphos768Params
    (r := 31 / 28) (M := 105987 / 100000) (by norm_num) prodTermRatMGF_kopis768_le (by decide)
  have he1 : xiphos768Params.q / 4 -
      2 ^ xiphos768Params.shiftQP * 2 ^ (xiphos768Params.shiftPT - 1) = 1792 := rfl
  have he2 : 2 ^ xiphos768Params.shiftQP - 1 = 7 := rfl
  have he3 : (2 ^ xiphos768Params.shiftPT : ℚ) = 64 := by
    norm_num [xiphos768Params, XiphosParams.shiftPT]
  have he4 : 2 ^ xiphos768Params.shiftQP = 8 := rfl
  have hrat :
      (((105987 / 100000 : ℚ) ^ kopisInnerTerms xiphos768Params /
          (31 / 28 : ℚ) ^ (xiphos768Params.q / 4 -
            2 ^ xiphos768Params.shiftQP * 2 ^ (xiphos768Params.shiftPT - 1))) *
        ((1 + (31 / 28 : ℚ) ^ (2 ^ xiphos768Params.shiftQP - 1)) /
          ((2 ^ xiphos768Params.shiftPT : ℚ) *
            ((31 / 28 : ℚ) ^ (2 ^ xiphos768Params.shiftQP) - 1))) : ℚ) ≤
      (2 ^ 139 : ℚ)⁻¹ := by
    rw [kopis768_innerTerms_eq, he1, he2, he3, he4]
    exact kopis768_chernoff_rat_le
  have hreal :
      pmfProb (kopisCoeffSamplePMF xiphos768Params)
          (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
        (2 ^ 139 : ℝ)⁻¹ := by
    refine hch.trans ?_
    have hcastR := (Rat.cast_le (K := ℝ)).mpr hrat
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using hcastR
  refine ⟨hreal, ?_⟩
  have henn := toOuterMeasure_le_of_pmfProb_le (kopisCoeffSamplePMF xiphos768Params)
    (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) hreal
  have hofReal : ENNReal.ofReal ((2 ^ 139 : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ 139)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rwa [hofReal] at henn

/-- **Kopis-768 full-polynomial CBD DFR bound (`≤ 2 ^ (-131)` across all `256` coefficients).**
Applies the `256`-coefficient union bound (`256 * 2 ^ (-139) = 2 ^ (-131)`), requiring no
independence assumption across polynomial coordinates.

Conditional on the independent-uniform rounding-error model for each coefficient's marginal
(`hmarg`), establishes that at least one of the `256` coefficients exceeds `[-2048, 2048)` with
probability at most `2 ^ (-131)` (both in `ℝ` and in `ℝ≥0∞`). -/
theorem kopis768_cbd_dfr_error_bound :
    (256 : ℝ) *
        pmfProb (kopisCoeffSamplePMF xiphos768Params)
          (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
      (2 ^ 131 : ℝ)⁻¹ ∧
    (∀ {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (noise : Ω → Fin 256 → ℤ),
      (∀ k : Fin 256,
        pmfProb ν (fun ω => kopisNoiseQExceeds xiphos768Params (noise ω k)) ≤
          pmfProb (kopisCoeffSamplePMF xiphos768Params)
            (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω))) →
      pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k)) ≤
          (2 ^ 131 : ℝ)⁻¹ ∧
        ν.toOuterMeasure {ω | ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k)} ≤
          ((2 : ℝ≥0∞) ^ 131)⁻¹) := by
  have hsingle := kopis768_single_coeff_dfr_error_bound.1
  have h256 : (256 : ℝ) *
      pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
      (2 ^ 131 : ℝ)⁻¹ := by
    calc (256 : ℝ) * _
        ≤ (256 : ℝ) * (2 ^ 139 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
      _ = (2 ^ 131 : ℝ)⁻¹ := by norm_num
  refine ⟨h256, fun ν noise hmarg => ?_⟩
  have hunion :
      pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k)) ≤
        (2 ^ 131 : ℝ)⁻¹ := by
    calc pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k))
        ≤ ∑ k : Fin 256, pmfProb ν (fun ω => kopisNoiseQExceeds xiphos768Params (noise ω k)) :=
          pmfProb_exists_le_sum ν (fun k ω => kopisNoiseQExceeds xiphos768Params (noise ω k))
      _ ≤ ∑ _k : Fin 256,
            pmfProb (kopisCoeffSamplePMF xiphos768Params)
              (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) :=
          Finset.sum_le_sum fun k _ => hmarg k
      _ = (256 : ℝ) *
            pmfProb (kopisCoeffSamplePMF xiphos768Params)
              (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ ≤ (2 ^ 131 : ℝ)⁻¹ := h256
  refine ⟨hunion, ?_⟩
  have henn := toOuterMeasure_le_of_pmfProb_le ν
    (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k)) hunion
  have hofReal : ENNReal.ofReal ((2 ^ 131 : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ 131)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rwa [hofReal] at henn

/-- Exact rational Chernoff arithmetic for Kopis-1024: using `2048 = 32 * 64`, `1984 = 31 * 64`,
a degree-8 split for `m^32 / r^31`, and a 6-step dyadic squaring chain, proves the rational
single-coefficient bound is `≤ 2 ^ (-167)`. -/
private theorem kopis1024_chernoff_rat_le :
    (((10601 / 10000 : ℚ) ^ 2048 / (9 / 8 : ℚ) ^ 1984) *
      ((1 + (9 / 8 : ℚ) ^ 7) / ((16 : ℚ) * ((9 / 8 : ℚ) ^ 8 - 1)))) ≤ (2 ^ 167 : ℚ)⁻¹ := by
  have hm1 : 2048 = 32 * 64 := rfl
  have hm2 : 1984 = 31 * 64 := rfl
  rw [hm1, hm2, div_pow_mul_eq]
  generalize hxdef : (10601 / 10000 : ℚ) ^ 32 / (9 / 8 : ℚ) ^ 31 = x
  have hx0 : 0 ≤ x := by rw [← hxdef]; positivity
  -- Bound `x = (m^8 / r^8)^3 * (m^8 / r^7)` using only degree-8 powers.
  have hu1 : (10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 8 ≤ 62167 / 100000 := by norm_num
  have hu2 : (10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 7 ≤ 34969 / 50000 := by norm_num
  have hsplit : ∀ a b : ℚ, a ^ 32 / b ^ 31 = (a ^ 8 / b ^ 8) ^ 3 * (a ^ 8 / b ^ 7) := fun a b => by
    ring
  have h0 : x ≤ (6722 / 10000 : ℚ) / (2 ^ 2 : ℚ) := by
    rw [← hxdef, hsplit]
    have h3 : ((10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 8) ^ 3 ≤ (62167 / 100000 : ℚ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hu1 3
    have hmul :
        ((10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 8) ^ 3 *
            ((10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 7) ≤
          (62167 / 100000 : ℚ) ^ 3 * (34969 / 50000 : ℚ) :=
      mul_le_mul h3 hu2 (by positivity) (by positivity)
    exact hmul.trans (by norm_num)
  -- 6 dyadic squaring steps on abstract `x` (`x → x^2 → ... → x^64 ≤ (6302 / 10^4) / 2^164`).
  have h1 : x ^ 2 ≤ (9038 / 10000 : ℚ) / (2 ^ 5 : ℚ) :=
    dyadic_sq_le 1 hx0 h0 (by norm_num) rfl
  have h2 : (x ^ 2) ^ 2 ≤ (8169 / 10000 : ℚ) / (2 ^ 10 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h1 (by norm_num) rfl
  have h3 : ((x ^ 2) ^ 2) ^ 2 ≤ (6674 / 10000 : ℚ) / (2 ^ 20 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h2 (by norm_num) rfl
  have h4 : (((x ^ 2) ^ 2) ^ 2) ^ 2 ≤ (8909 / 10000 : ℚ) / (2 ^ 41 : ℚ) :=
    dyadic_sq_le 1 (sq_nonneg _) h3 (by norm_num) rfl
  have h5 : ((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (7938 / 10000 : ℚ) / (2 ^ 82 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h4 (by norm_num) rfl
  have h6 : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 ≤ (6302 / 10000 : ℚ) / (2 ^ 164 : ℚ) :=
    dyadic_sq_le 0 (sq_nonneg _) h5 (by norm_num) rfl
  have h64 : x ^ 64 ≤ (6302 / 10000 : ℚ) / (2 ^ 164 : ℚ) :=
    sq6_eq_pow64 x ▸ h6
  have hpref : (1 + (9 / 8 : ℚ) ^ 7) / ((16 : ℚ) * ((9 / 8 : ℚ) ^ 8 - 1)) ≤ 131 / 1000 := by
    norm_num
  have hpref0 : 0 ≤ (1 + (9 / 8 : ℚ) ^ 7) / ((16 : ℚ) * ((9 / 8 : ℚ) ^ 8 - 1)) := by
    norm_num
  exact dyadic_mul_le_inv_two_pow 3 (pow_nonneg hx0 64) hpref0 h64 hpref (by norm_num) rfl

/-- **Kopis-1024 single-coefficient DFR bound (`≤ 2 ^ (-167)`).** Under the independent-uniform
rounding-error model (`e_b, e_{b'} ~ U([-3, 4])`, `s, s' ~ CBD_6`, `e_cm ~ U([-8, 7])`), the
probability that a single coefficient of `pkeNoiseQ` falls outside `[-2048, 2048)` is at most
`2 ^ (-167)` (both in `ℝ` and in `ℝ≥0∞`). -/
theorem kopis1024_single_coeff_dfr_error_bound :
    pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
      (2 ^ 167 : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF xiphos1024Params).toOuterMeasure
        {ω | kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)} ≤
      ((2 : ℝ≥0∞) ^ 167)⁻¹ := by
  have hch := kopis_single_coeff_chernoff_prob_le xiphos1024Params
    (r := 9 / 8) (M := 10601 / 10000) (by norm_num) prodTermRatMGF_kopis1024_le (by decide)
  have he1 : xiphos1024Params.q / 4 -
      2 ^ xiphos1024Params.shiftQP * 2 ^ (xiphos1024Params.shiftPT - 1) = 1984 := rfl
  have he2 : 2 ^ xiphos1024Params.shiftQP - 1 = 7 := rfl
  have he3 : (2 ^ xiphos1024Params.shiftPT : ℚ) = 16 := by
    norm_num [xiphos1024Params, XiphosParams.shiftPT]
  have he4 : 2 ^ xiphos1024Params.shiftQP = 8 := rfl
  have hrat :
      (((10601 / 10000 : ℚ) ^ kopisInnerTerms xiphos1024Params /
          (9 / 8 : ℚ) ^ (xiphos1024Params.q / 4 -
            2 ^ xiphos1024Params.shiftQP * 2 ^ (xiphos1024Params.shiftPT - 1))) *
        ((1 + (9 / 8 : ℚ) ^ (2 ^ xiphos1024Params.shiftQP - 1)) /
          ((2 ^ xiphos1024Params.shiftPT : ℚ) *
            ((9 / 8 : ℚ) ^ (2 ^ xiphos1024Params.shiftQP) - 1))) : ℚ) ≤
      (2 ^ 167 : ℚ)⁻¹ := by
    rw [kopis1024_innerTerms_eq, he1, he2, he3, he4]
    exact kopis1024_chernoff_rat_le
  have hreal :
      pmfProb (kopisCoeffSamplePMF xiphos1024Params)
          (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
        (2 ^ 167 : ℝ)⁻¹ := by
    refine hch.trans ?_
    have hcastR := (Rat.cast_le (K := ℝ)).mpr hrat
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using hcastR
  refine ⟨hreal, ?_⟩
  have henn := toOuterMeasure_le_of_pmfProb_le (kopisCoeffSamplePMF xiphos1024Params)
    (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) hreal
  have hofReal : ENNReal.ofReal ((2 ^ 167 : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ 167)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rwa [hofReal] at henn

/-- **Kopis-1024 full-polynomial CBD DFR bound (`≤ 2 ^ (-159)` across all `256` coefficients).**
Applies the `256`-coefficient union bound (`256 * 2 ^ (-167) = 2 ^ (-159)`), requiring no
independence assumption across polynomial coordinates.

Conditional on the independent-uniform rounding-error model for each coefficient's marginal
(`hmarg`), establishes that at least one of the `256` coefficients exceeds `[-2048, 2048)` with
probability at most `2 ^ (-159)` (both in `ℝ` and in `ℝ≥0∞`). -/
theorem kopis1024_cbd_dfr_error_bound :
    (256 : ℝ) *
        pmfProb (kopisCoeffSamplePMF xiphos1024Params)
          (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
      (2 ^ 159 : ℝ)⁻¹ ∧
    (∀ {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (noise : Ω → Fin 256 → ℤ),
      (∀ k : Fin 256,
        pmfProb ν (fun ω => kopisNoiseQExceeds xiphos1024Params (noise ω k)) ≤
          pmfProb (kopisCoeffSamplePMF xiphos1024Params)
            (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω))) →
      pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k)) ≤
          (2 ^ 159 : ℝ)⁻¹ ∧
        ν.toOuterMeasure {ω | ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k)} ≤
          ((2 : ℝ≥0∞) ^ 159)⁻¹) := by
  have hsingle := kopis1024_single_coeff_dfr_error_bound.1
  have h256 : (256 : ℝ) *
      pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
      (2 ^ 159 : ℝ)⁻¹ := by
    calc (256 : ℝ) * _
        ≤ (256 : ℝ) * (2 ^ 167 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
      _ = (2 ^ 159 : ℝ)⁻¹ := by norm_num
  refine ⟨h256, fun ν noise hmarg => ?_⟩
  have hunion :
      pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k)) ≤
        (2 ^ 159 : ℝ)⁻¹ := by
    calc pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k))
        ≤ ∑ k : Fin 256, pmfProb ν (fun ω => kopisNoiseQExceeds xiphos1024Params (noise ω k)) :=
          pmfProb_exists_le_sum ν (fun k ω => kopisNoiseQExceeds xiphos1024Params (noise ω k))
      _ ≤ ∑ _k : Fin 256,
            pmfProb (kopisCoeffSamplePMF xiphos1024Params)
              (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) :=
          Finset.sum_le_sum fun k _ => hmarg k
      _ = (256 : ℝ) *
            pmfProb (kopisCoeffSamplePMF xiphos1024Params)
              (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ ≤ (2 ^ 159 : ℝ)⁻¹ := h256
  refine ⟨hunion, ?_⟩
  have henn := toOuterMeasure_le_of_pmfProb_le ν
    (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k)) hunion
  have hofReal : ENNReal.ofReal ((2 ^ 159 : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rwa [hofReal] at henn

/-! ## PKE decryption-failure and capstone bridges -/

/-- **Generic PKE-to-DFR bridge.** For any finite distribution `ν` over `(A, s, s')` and any
message `m`, if every coordinate `k : Fin P.n` of `pkeNoiseQ P A s s' m` exceeds `[-q/4, q/4)`
with probability at most `ε_coeff`, then `pkeDecrypt` fails with probability at most
`P.n * ε_coeff` (in `ℝ≥0∞`, directly matching the `hDFR` premise shape of `Xiphos.Capstones`). -/
theorem kopis_pke_decrypt_fail_prob_le_of_noise_model (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ)
    (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) {ε_coeff : ℝ}
    (hmarg : ∀ k : Fin P.n,
      pmfProb ν (fun ω =>
        kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤ ε_coeff) :
    ν.toOuterMeasure
        {ω | pkeDecrypt P (secS ω)
          (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ENNReal.ofReal ((P.n : ℝ) * ε_coeff) := by
  have hsub :
      {ω : Ω | pkeDecrypt P (secS ω)
          (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ⊆
      {ω : Ω | ∃ k : Fin P.n,
          kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)} := by
    intro ω hfail
    by_contra hno
    exact hfail (pkeDecrypt_eq_of_not_kopisNoiseQExceeds P (matA ω) (secS ω) (secS' ω) m
      (fun k hk => hno ⟨k, hk⟩))
  have hmono := ν.toOuterMeasure.mono hsub
  have hunion :
      pmfProb ν (fun ω => ∃ k : Fin P.n,
          kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤
        (P.n : ℝ) * ε_coeff := by
    calc pmfProb ν (fun ω => ∃ k : Fin P.n,
            kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k))
        ≤ ∑ k : Fin P.n,
            pmfProb ν (fun ω =>
              kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)) :=
          pmfProb_exists_le_sum ν _
      _ ≤ ∑ _k : Fin P.n, ε_coeff := Finset.sum_le_sum fun k _ => hmarg k
      _ = (P.n : ℝ) * ε_coeff := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact hmono.trans (toOuterMeasure_le_of_pmfProb_le ν _ hunion)

/-- **Kopis-768 PKE decryption-failure bridge (`≤ 2 ^ (-131)`).** Conditional on each noise
coordinate's marginal being bounded by the independent-uniform Kopis-768 model (`hmarg`),
`pkeDecrypt` fails on `xiphos768Params` with `toOuterMeasure` probability at most `2 ^ (-131)`. -/
theorem kopis768_pke_decrypt_fail_prob_le_of_noise_model
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hmarg : ∀ k : Fin 256,
      pmfProb ν (fun ω =>
        kopisNoiseQExceeds xiphos768Params
          ((pkeNoiseQ xiphos768Params (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤
      pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω))) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos768Params (secS ω)
          (pkeEncryptFromNonce xiphos768Params
            (pkeKeyGenFromSamples xiphos768Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 131)⁻¹ := by
  have h1 := kopis_pke_decrypt_fail_prob_le_of_noise_model xiphos768Params ν matA secS secS' m
    (ε_coeff := (2 ^ 139 : ℝ)⁻¹)
    (fun k => (hmarg k).trans kopis768_single_coeff_dfr_error_bound.1)
  have hval : ((xiphos768Params.n : ℝ) * (2 ^ 139 : ℝ)⁻¹) = (2 ^ 131 : ℝ)⁻¹ := by
    change (256 : ℝ) * (2 ^ 139 : ℝ)⁻¹ = (2 ^ 131 : ℝ)⁻¹
    norm_num
  have hofReal : ENNReal.ofReal ((2 ^ 131 : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ 131)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rwa [hval, hofReal] at h1

/-- **Kopis-1024 PKE decryption-failure bridge (`≤ 2 ^ (-159)`).** Conditional on each noise
coordinate's marginal being bounded by the independent-uniform Kopis-1024 model (`hmarg`),
`pkeDecrypt` fails on `xiphos1024Params` with `toOuterMeasure` probability at most `2 ^ (-159)`. -/
theorem kopis1024_pke_decrypt_fail_prob_le_of_noise_model
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hmarg : ∀ k : Fin 256,
      pmfProb ν (fun ω =>
        kopisNoiseQExceeds xiphos1024Params
          ((pkeNoiseQ xiphos1024Params (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤
      pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω))) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos1024Params (secS ω)
          (pkeEncryptFromNonce xiphos1024Params
            (pkeKeyGenFromSamples xiphos1024Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
  have h1 := kopis_pke_decrypt_fail_prob_le_of_noise_model xiphos1024Params ν matA secS secS' m
    (ε_coeff := (2 ^ 167 : ℝ)⁻¹)
    (fun k => (hmarg k).trans kopis1024_single_coeff_dfr_error_bound.1)
  have hval : ((xiphos1024Params.n : ℝ) * (2 ^ 167 : ℝ)⁻¹) = (2 ^ 159 : ℝ)⁻¹ := by
    change (256 : ℝ) * (2 ^ 167 : ℝ)⁻¹ = (2 ^ 159 : ℝ)⁻¹
    norm_num
  have hofReal : ENNReal.ofReal ((2 ^ 159 : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ 159)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  rwa [hval, hofReal] at h1

/-- Helper bounding `2 * qH * (2 ^ dfrExp)⁻¹ + num / 2 ^ 256 ≤ (2 ^ outExp)⁻¹` in `ℝ≥0∞`. -/
private theorem ennreal_chernoff_rom_sum_le {qH num dfrExp outExp : ℕ}
    (hdfr : 2 * qH * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp)
    (hrom : num * 2 ^ (outExp + 1) ≤ 2 ^ 256) :
    2 * (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ + (num : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
  have hdiv : ∀ {a m k : ℕ}, a * 2 ^ k ≤ 2 ^ m →
      (a : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ m) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    intro a m k h
    have hm0 : ((2 : ℝ≥0∞) ^ m) ≠ 0 := by positivity
    have hmT : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    have hk0 : ((2 : ℝ≥0∞) ^ k) ≠ 0 := by positivity
    have hkT : ((2 : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [ENNReal.div_le_iff_le_mul (Or.inl hm0) (Or.inl hmT)]
    have hcast : (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ k) ≤ (2 : ℝ≥0∞) ^ m := by exact_mod_cast h
    calc (a : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) := by
          rw [mul_comm (a : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hk0 hkT, one_mul]
      _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ m) := by gcongr
  have ht1 : 2 * (qH : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ := by
    have h := hdiv hdfr
    simpa only [div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat] using h
  have ht2 : (num : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤ ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ := hdiv hrom
  have hhalf :
      ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ =
        ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
    have hp0 : ((2 : ℝ≥0∞) ^ outExp) ≠ 0 := by positivity
    have hpT : ((2 : ℝ≥0∞) ^ outExp) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [pow_succ, ENNReal.mul_inv (Or.inl hp0) (Or.inl hpT), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  exact (add_le_add ht1 ht2).trans (le_of_eq hhalf)

/-- **Kopis-768 classical-ROM capstone bridge using the machine-checked Chernoff DFR `2 ^ (-131)`.**
Evaluates the combined classical-ROM + DFR error expression from `Xiphos.Capstones` when the
external `2 ^ (-136)` convolution literal is replaced by the machine-checked `2 ^ (-131)` Chernoff
bound: `≤ 2 ^ (-81)` at `(qH = 2^48, qD = 2^32, M = 10^6)` and `≤ 2 ^ (-65)` at
`(qH = 2^64, qD = 2^40, M = 10^6)` (5 bits looser than `2 ^ (-86)` and `2 ^ (-70)` under exact
convolution, reflecting the exact Gaussian tail prefactor dropped by Chernoff). -/
theorem kopis768_chernoff_dfr_rom_bridge_error_bound :
    (2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 131)⁻¹ +
        ((12 * 2 ^ 48 + 2 * 2 ^ 32 * (3 * 2 ^ 48 + 2 ^ 32 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 81)⁻¹) ∧
    (2 * ((2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 131)⁻¹ +
        ((12 * 2 ^ 64 + 2 * 2 ^ 40 * (3 * 2 ^ 64 + 2 ^ 40 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 65)⁻¹) :=
  ⟨ennreal_chernoff_rom_sum_le (by norm_num) (by norm_num),
   ennreal_chernoff_rom_sum_le (by norm_num) (by norm_num)⟩

/-- **Kopis-1024 classical-ROM capstone bridge using the machine-checked Chernoff DFR `2 ^ (-159)`.**
Evaluates the combined classical-ROM + DFR error expression from `Xiphos.Capstones` when the
external `2 ^ (-165)` convolution literal is replaced by the machine-checked `2 ^ (-159)` Chernoff
bound: `≤ 2 ^ (-109)` at `(qH = 2^48, qD = 2^32, M = 10^6)` and `≤ 2 ^ (-93)` at
`(qH = 2^64, qD = 2^40, M = 10^6)` (6 bits looser than `2 ^ (-115)` and `2 ^ (-99)` under exact
convolution). -/
theorem kopis1024_chernoff_dfr_rom_bridge_error_bound :
    (2 * ((2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ +
        ((12 * 2 ^ 48 + 2 * 2 ^ 32 * (3 * 2 ^ 48 + 2 ^ 32 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 109)⁻¹) ∧
    (2 * ((2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ +
        ((12 * 2 ^ 64 + 2 * 2 ^ 40 * (3 * 2 ^ 64 + 2 ^ 40 + 10 ^ 6) : ℕ) : ℝ≥0∞) /
          ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 93)⁻¹) :=
  ⟨ennreal_chernoff_rom_sum_le (by norm_num) (by norm_num),
   ennreal_chernoff_rom_sum_le (by norm_num) (by norm_num)⟩

/-- **Kopis-768 naive-QROM DFR cliff bridge using the machine-checked Chernoff DFR `2 ^ (-131)`.**
Evaluates the naive HHK17 quadratic QROM DFR formula `8 * qH ^ 2 * δ` at `δ = 2 ^ (-131)`:
`2 ^ (-32)` at `qH = 2 ^ 48`, and `1` (completely vacuous) at `qH = 2 ^ 64`, reinforcing why
`Xiphos.QROM.Capstones` uses the non-generic HHM22 + DFMS22 QROM reduction instead of naive HHK17. -/
theorem kopis768_chernoff_dfr_qrom_cliff_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 131 : ℝ)⁻¹ = (2 ^ 32 : ℝ)⁻¹ ∧
      8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 131 : ℝ)⁻¹ = 1 :=
  ⟨by norm_num, by norm_num⟩

/-- **Kopis-1024 naive-QROM DFR cliff bridge using the machine-checked Chernoff DFR `2 ^ (-159)`.**
Evaluates the naive HHK17 quadratic QROM DFR formula `8 * qH ^ 2 * δ` at `δ = 2 ^ (-159)`:
`2 ^ (-60)` at `qH = 2 ^ 48`, and `2 ^ (-28)` at `qH = 2 ^ 64`. -/
theorem kopis1024_chernoff_dfr_qrom_cliff_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 159 : ℝ)⁻¹ = (2 ^ 60 : ℝ)⁻¹ ∧
      8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 159 : ℝ)⁻¹ = (2 ^ 28 : ℝ)⁻¹ :=
  ⟨by norm_num, by norm_num⟩

end Xiphos.Kopis
