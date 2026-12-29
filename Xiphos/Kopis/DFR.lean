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

Proves machine-checked DFR upper bounds for Kopis-768 (`≤ 2 ^ (-131)`) and Kopis-1024
(`≤ 2 ^ (-159)`) under the independent-uniform rounding-error model matching `Xiphos.Kopis.PKE`
and `Xiphos.Kopis.Ring` (Saber, <https://eprint.iacr.org/2018/230>; Kopis,
<https://eprint.iacr.org/2026/2268>). Includes Markov/Chernoff inequalities, exact rational MGF
evaluation, 256-coordinate union bounds, and fixed-message multi-key union bounds.

## DFR quantity taxonomy (keep these four distinct)

1. **Deterministic identity / rounding-error form** (`pkeNoiseQ_eq_shift_mul_pkeNoiseP`,
   `pkeNoiseQ_coeff_eq_dfrLinearForm`, `pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds`): proved
   unconditionally.
2. **Fixed-message single-key conditional bound** (`kopis{768,1024}_pke_decrypt_fail_prob_le_of_independence`:
   `2 ^ (-131)` / `2 ^ (-159)`): proved conditional on `KopisDfrIndependenceAssumption` (CF-12).
   A finite union bound over `M = 10 ^ 6` keys for a **fixed** message loses `~2 ^ 20`
   (`2 ^ (-111)` / `2 ^ (-139)` in `kopis{768,1024}_pke_multi_key_fixed_msg_union_bound`).
3. **Key-averaged max over `M` keys and messages** (`𝔼_{s,rho}[pkeMaxKeyDfr]` where
   `pkeMaxKeyDfr = ⨆ j : Fin M, ⨆ m : Msg, Pr_r[Fail]`): used in `Xiphos.Security.UnifiedROM`
   and `Xiphos.Capstones` with external targets `2 ^ (-136)` / `2 ^ (-165)`. **Not** proved from
   (2) in `DFR.lean` (the `⨆ j, ⨆ m` sits inside the expectation). See `Xiphos.Kopis.DFRBridge`
   for Fourier/Bahadur–Rao single-key bounds (`2 ^ (-136)` / `2 ^ (-165)`), algebraic message
   invariance (`⨆ m`, 0 bits lost given `hfail`), and honest `M = 10 ^ 6` union bridges
   (`2 ^ (-116)` / `2 ^ (-145)`).
4. **HHM22 fixed-candidate bound** (`∀ (j, m, r), Pr_sk[Fail] ≤ δ_ind` in
   `Xiphos.QROM.FailingGracefully`): distinct from (2) and (3); external and unproved in Lean.
-/

namespace Xiphos.Kopis

open Finset Xiphos.Oracle
open scoped BigOperators ENNReal

/-! ## Finite-support probability, expectation, Markov, and Chernoff inequalities -/

private theorem pmf_apply_ne_top {Ω : Type*} (μ : PMF Ω) (ω : Ω) : μ ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ ω)
private theorem ofReal_inv_two_pow (k : ℕ) : ENNReal.ofReal ((2 ^ k : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]

section FiniteProb
variable {Ω : Type*} [Fintype Ω] (μ : PMF Ω)

/-- Real-valued probability of `E` under a finite-support `PMF μ`. -/
noncomputable def pmfProb (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ ω : Ω, if E ω then (μ ω).toReal else 0
/-- Real-valued expectation of `X : Ω → ℝ` under a finite-support `PMF μ`. -/
noncomputable def pmfExpect (X : Ω → ℝ) : ℝ := ∑ ω : Ω, (μ ω).toReal * X ω

/-- Finite-support event probability `pmfProb μ E` is non-negative. -/
theorem pmfProb_nonneg (E : Ω → Prop) [DecidablePred E] : 0 ≤ pmfProb μ E :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- `pmfProb μ E` equals `(μ.toOuterMeasure {ω | E ω}).toReal`. -/
theorem pmfProb_eq_toOuterMeasure_toReal (E : Ω → Prop) [DecidablePred E] :
    pmfProb μ E = (μ.toOuterMeasure {ω | E ω}).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum fun ω _ => by
    by_cases h : ω ∈ ({ω | E ω} : Set Ω)
    · simpa [Set.indicator_of_mem h] using pmf_apply_ne_top μ ω
    · simp [Set.indicator_of_notMem h]]
  exact Finset.sum_congr rfl fun ω _ => by by_cases h : E ω <;> simp [Set.indicator, h]

/-- Lift `pmfProb μ E ≤ ε` to `μ.toOuterMeasure {ω | E ω} ≤ ENNReal.ofReal ε`. -/
theorem toOuterMeasure_le_of_pmfProb_le (E : Ω → Prop) [DecidablePred E] {ε : ℝ}
    (h : pmfProb μ E ≤ ε) : μ.toOuterMeasure {ω | E ω} ≤ ENNReal.ofReal ε := by
  have hfin : μ.toOuterMeasure {ω | E ω} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top <|
    (μ.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      (show μ.toOuterMeasure Set.univ = 1 by rw [PMF.toOuterMeasure_apply, Set.indicator_univ]; exact μ.tsum_coe)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (pmfProb_eq_toOuterMeasure_toReal μ E ▸ h)

/-- Pointwise implication between events preserves `pmfProb` order. -/
theorem pmfProb_mono {E₁ E₂ : Ω → Prop} [DecidablePred E₁] [DecidablePred E₂]
    (h : ∀ ω, E₁ ω → E₂ ω) : pmfProb μ E₁ ≤ pmfProb μ E₂ :=
  Finset.sum_le_sum fun ω _ => by
    by_cases h1 : E₁ ω <;> [simp [h1, h ω h1]; (split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]

/-- Two-event union bound: `Pr[E₁ ∨ E₂] ≤ Pr[E₁] + Pr[E₂]`. -/
theorem pmfProb_or_le (E₁ E₂ : Ω → Prop) [DecidablePred E₁] [DecidablePred E₂] :
    pmfProb μ (fun ω => E₁ ω ∨ E₂ ω) ≤ pmfProb μ E₁ + pmfProb μ E₂ := by
  unfold pmfProb; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := (ENNReal.toReal_nonneg : 0 ≤ (μ ω).toReal)
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2, this]

/-- Finite union bound over `Fin n`: `Pr[∃ k, E k] ≤ ∑ k, Pr[E k]`. -/
theorem pmfProb_exists_le_sum {n : ℕ} (E : Fin n → Ω → Prop) [∀ k, DecidablePred (E k)] :
    pmfProb μ (fun ω => ∃ k : Fin n, E k ω) ≤ ∑ k : Fin n, pmfProb μ (E k) := by
  unfold pmfProb; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hex : ∃ k : Fin n, E k ω
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨k₀, hk₀⟩ h]
    exact (ite_eq_left_iff.mpr fun h => absurd hk₀ h).symm.trans_le
      (Finset.single_le_sum (f := fun k : Fin n => if E k ω then (μ ω).toReal else 0)
        (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) (Finset.mem_univ k₀))
  · rw [ite_eq_right_iff.mpr fun h => absurd h hex]
    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- **Discrete Markov inequality:** `Pr[a ≤ X] ≤ E[X] / a` for `X ≥ 0` and `a > 0`. -/
theorem markov_prob_le (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    pmfProb μ (fun ω => a ≤ X ω) ≤ pmfExpect μ X / a := by
  rw [le_div_iff₀ ha]; unfold pmfProb pmfExpect; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : a ≤ X ω <;>
    [simpa [h] using mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg;
     simpa [h] using mul_nonneg ENNReal.toReal_nonneg (hX ω)]

end FiniteProb

/-- Independent product `PMF` over `Fin N`. -/
noncomputable def piPMF {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) : PMF (∀ i : Fin N, α i) :=
  PMF.ofFintype (fun x => ∏ i : Fin N, D i (x i)) <| by
    rw [(Fintype.prod_sum (fun i a => D i a)).symm]
    simp [fun i => show ∑ a : α i, D i a = 1 by simpa only [tsum_fintype] using (D i).tsum_coe]
/-- Pointwise evaluation of `piPMF`. -/
theorem piPMF_apply {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (x : ∀ i : Fin N, α i) : piPMF D x = ∏ i : Fin N, D i (x i) := rfl

/-- Independent pair product `PMF` on `α × β`. -/
noncomputable def prodPMF {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β) : PMF (α × β) :=
  PMF.ofFintype (fun p => μ p.1 * ν p.2) <| by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    simp [show ∑ b : β, ν b = 1 by simpa only [tsum_fintype] using ν.tsum_coe,
      show ∑ a : α, μ a = 1 by simpa only [tsum_fintype] using μ.tsum_coe]
/-- Pointwise evaluation of `prodPMF`. -/
theorem prodPMF_apply {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (ν : PMF β) (p : α × β) :
    prodPMF μ ν p = μ p.1 * ν p.2 := rfl

/-- Expectation of a product of independent variables over `piPMF` factorizes. -/
theorem pmfExpect_piPMF_prod {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (f : ∀ i : Fin N, α i → ℝ) :
    pmfExpect (piPMF D) (fun x => ∏ i : Fin N, f i (x i)) = ∏ i : Fin N, pmfExpect (D i) (f i) := by
  unfold pmfExpect; simp_rw [piPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (D i a).toReal * f i a)).symm

/-- Expectation of a product of two independent variables over `prodPMF` factorizes. -/
theorem pmfExpect_prodPMF_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (ν : PMF β) (f : α → ℝ) (g : β → ℝ) :
    pmfExpect (prodPMF μ ν) (fun p => f p.1 * g p.2) = pmfExpect μ f * pmfExpect ν g := by
  unfold pmfExpect; rw [Fintype.sum_prod_type]
  have hstep : ∀ a : α, ∑ b : β, (prodPMF μ ν (a, b)).toReal * (f a * g b) =
      ((μ a).toReal * f a) * ∑ b : β, (ν b).toReal * g b := fun a => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [prodPMF_apply, ENNReal.toReal_mul]; ring
  simp_rw [hstep, ← Finset.sum_mul]

/-- **MGF factorization under independence.** -/
theorem pmfExpect_piPMF_exp_sum {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i : Fin N, PMF (α i)) (X : ∀ i : Fin N, α i → ℝ) (t : ℝ) :
    pmfExpect (piPMF D) (fun x => Real.exp (t * ∑ i : Fin N, X i (x i))) =
      ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact pmfExpect_piPMF_prod D (fun i a => Real.exp (t * X i a))

section Chernoff
variable {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)] (D : ∀ i : Fin N, PMF (α i))

/-- **Discrete Chernoff upper-tail inequality.** -/
theorem chernoff_mgf_upper_prob_le (X : ∀ i : Fin N, α i → ℝ) {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (piPMF D) (fun x => T ≤ ∑ i : Fin N, X i (x i)) ≤
      Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) := by
  have h1 := pmfProb_mono (piPMF D) (E₁ := fun x => T ≤ ∑ i : Fin N, X i (x i))
    (E₂ := fun x => Real.exp (t * T) ≤ Real.exp (t * ∑ i : Fin N, X i (x i)))
    fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht.le)
  have h2 := markov_prob_le (piPMF D) (fun x => Real.exp (t * ∑ i : Fin N, X i (x i)))
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos (t * T))
  rw [pmfExpect_piPMF_exp_sum] at h2
  exact h1.trans (h2.trans_eq (by rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg, neg_mul]))

/-- **Discrete Chernoff lower-tail inequality.** -/
theorem chernoff_mgf_lower_prob_le (X : ∀ i : Fin N, α i → ℝ) {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (piPMF D) (fun x => ∑ i : Fin N, X i (x i) ≤ -T) ≤
      Real.exp (-t * T) * ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a)) := by
  simpa only [mul_neg, ← neg_mul] using
    (pmfProb_mono (piPMF D) (E₁ := fun x => ∑ i : Fin N, X i (x i) ≤ -T)
      (E₂ := fun x => T ≤ ∑ i : Fin N, -(X i (x i)))
      fun _ hx => by rw [Finset.sum_neg_distrib]; linarith).trans
      (chernoff_mgf_upper_prob_le D (fun i a => -(X i a)) ht T)

/-- **Discrete Chernoff two-sided tail inequality.** -/
theorem chernoff_mgf_two_sided_prob_le (X : ∀ i : Fin N, α i → ℝ) {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (piPMF D) (fun x => T ≤ |∑ i : Fin N, X i (x i)|) ≤
      Real.exp (-t * T) *
        (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a)) +
         ∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a))) :=
  ((pmfProb_mono (piPMF D) (E₁ := fun x => T ≤ |∑ i : Fin N, X i (x i)|)
      (E₂ := fun x => T ≤ ∑ i : Fin N, X i (x i) ∨ ∑ i : Fin N, X i (x i) ≤ -T)
      fun _ hx => by rcases le_abs.mp hx with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]).trans
    (pmfProb_or_le (piPMF D) _ _)).trans
    ((add_le_add (chernoff_mgf_upper_prob_le D X ht T) (chernoff_mgf_lower_prob_le D X ht T)).trans_eq (by ring))

end Chernoff

section ChernoffSumAdd
variable {N : ℕ} {α : Fin N → Type*} {β : Type*} [∀ i, Fintype (α i)] [Fintype β]
  (D : ∀ i : Fin N, PMF (α i)) (ν : PMF β)

/-- **Chernoff upper-tail bound for `∑ X_i + Y` with independent `Y`.** -/
theorem chernoff_mgf_sum_add_upper_prob_le
    (X : ∀ i : Fin N, α i → ℝ) (Y : β → ℝ) {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) ≤
      Real.exp (-t * T) * (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (t * X i a))) *
        pmfExpect ν (fun b => Real.exp (t * Y b)) := by
  have h1 := pmfProb_mono (prodPMF (piPMF D) ν)
    (E₁ := fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2)
    (E₂ := fun p => Real.exp (t * T) ≤ Real.exp (t * ∑ i : Fin N, X i (p.1 i)) * Real.exp (t * Y p.2))
    fun _ hp => by rw [← Real.exp_add, ← mul_add]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp ht.le)
  have h2 := markov_prob_le (prodPMF (piPMF D) ν)
    (fun p => Real.exp (t * ∑ i : Fin N, X i (p.1 i)) * Real.exp (t * Y p.2))
    (fun _ => by positivity) (Real.exp_pos (t * T))
  rw [pmfExpect_prodPMF_mul (piPMF D) ν (fun x => Real.exp (t * ∑ i : Fin N, X i (x i)))
      (fun b => Real.exp (t * Y b)), pmfExpect_piPMF_exp_sum] at h2
  exact h1.trans (h2.trans_eq (by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]; ring))

/-- **Chernoff lower-tail bound for `∑ X_i + Y ≤ -T` with independent `Y`.** -/
theorem chernoff_mgf_sum_add_lower_prob_le
    (X : ∀ i : Fin N, α i → ℝ) (Y : β → ℝ) {t : ℝ} (ht : 0 < t) (T : ℝ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T) ≤
      Real.exp (-t * T) * (∏ i : Fin N, pmfExpect (D i) (fun a => Real.exp (-t * X i a))) *
        pmfExpect ν (fun b => Real.exp (-t * Y b)) := by
  have h2 := chernoff_mgf_sum_add_upper_prob_le D ν (fun i a => -(X i a)) (fun b => -(Y b)) ht T
  simp_rw [show ∀ i a, Real.exp (t * -(X i a)) = Real.exp (-t * X i a) from fun _ _ => by congr 1; ring,
    show ∀ b, Real.exp (t * -(Y b)) = Real.exp (-t * Y b) from fun _ => by congr 1; ring] at h2
  exact (pmfProb_mono (prodPMF (piPMF D) ν)
    (E₁ := fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T)
    (E₂ := fun p => T ≤ (∑ i : Fin N, -(X i (p.1 i))) + -(Y p.2))
    fun _ hp => by rw [Finset.sum_neg_distrib]; linarith).trans h2

private theorem exp_log_mul_intCast {r : ℝ} (hr : 0 < r) (k : ℤ) : Real.exp (Real.log r * (k : ℝ)) = r ^ k := by
  cases k with
  | ofNat n => simp [mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  | negSucc n => rw [Int.cast_negSucc, mul_neg, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr, zpow_negSucc]

/-- **Rational-base integer Chernoff upper-tail bound** (`t = log r`, `r > 1`). -/
theorem chernoff_zpow_sum_add_upper_prob_le
    (X : ∀ i : Fin N, α i → ℤ) (Y : β → ℤ) {r : ℝ} (hr : 1 < r) (T : ℤ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) ≤
      r ^ (-T) * (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (X i a))) *
        pmfExpect ν (fun b => r ^ (Y b)) := by
  have hlog : ∀ k : ℤ, Real.exp (Real.log r * (k : ℝ)) = r ^ k := exp_log_mul_intCast (by linarith)
  have h2 := chernoff_mgf_sum_add_upper_prob_le D ν
    (fun i a => (X i a : ℝ)) (fun b => (Y b : ℝ)) (Real.log_pos hr) (T : ℝ)
  rw [show Real.exp (-Real.log r * (T : ℝ)) = r ^ (-T) by
    rw [show -Real.log r * (T : ℝ) = Real.log r * ((-T : ℤ) : ℝ) by push_cast; ring, hlog]] at h2
  simp_rw [hlog] at h2
  exact (pmfProb_mono (prodPMF (piPMF D) ν)
    (E₁ := fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2)
    (E₂ := fun p => (T : ℝ) ≤ (∑ i : Fin N, (X i (p.1 i) : ℝ)) + (Y p.2 : ℝ))
    fun _ hp => by exact_mod_cast hp).trans h2

/-- **Rational-base integer Chernoff lower-tail bound** (`t = log r`, `r > 1`). -/
theorem chernoff_zpow_sum_add_lower_prob_le
    (X : ∀ i : Fin N, α i → ℤ) (Y : β → ℤ) {r : ℝ} (hr : 1 < r) (T : ℤ) :
    pmfProb (prodPMF (piPMF D) ν) (fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T) ≤
      r ^ (-T) * (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (-(X i a)))) *
        pmfExpect ν (fun b => r ^ (-(Y b))) :=
  (pmfProb_mono (prodPMF (piPMF D) ν)
    (E₁ := fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -T)
    (E₂ := fun p => T ≤ (∑ i : Fin N, -(X i (p.1 i))) + -(Y p.2))
    fun _ hp => by rw [Finset.sum_neg_distrib]; omega).trans
    (chernoff_zpow_sum_add_upper_prob_le D ν (fun i a => -(X i a)) (fun b => -(Y b)) hr T)

/-- **Rational-base asymmetric two-sided integer Chernoff bound** for `S < -T ∨ T ≤ S`. -/
theorem chernoff_zpow_sum_add_asymm_prob_le
    (X : ∀ i : Fin N, α i → ℤ) (Y : β → ℤ) {r : ℝ} (hr : 1 < r) (T : ℤ) :
    pmfProb (prodPMF (piPMF D) ν)
        (fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 < -T ∨ T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2) ≤
      r ^ (-T) * (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (X i a))) * pmfExpect ν (fun b => r ^ (Y b)) +
      r ^ (-(T + 1)) * (∏ i : Fin N, pmfExpect (D i) (fun a => r ^ (-(X i a)))) * pmfExpect ν (fun b => r ^ (-(Y b))) :=
  ((pmfProb_mono (prodPMF (piPMF D) ν)
      (E₁ := fun p => (∑ i : Fin N, X i (p.1 i)) + Y p.2 < -T ∨ T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2)
      (E₂ := fun p => T ≤ (∑ i : Fin N, X i (p.1 i)) + Y p.2 ∨ (∑ i : Fin N, X i (p.1 i)) + Y p.2 ≤ -(T + 1))
      fun _ hp => by rcases hp with h | h <;> [exact Or.inr (by omega); exact Or.inl h]).trans
    (pmfProb_or_le (prodPMF (piPMF D) ν) _ _)).trans
    (add_le_add (chernoff_zpow_sum_add_upper_prob_le D ν X Y hr T)
      (chernoff_zpow_sum_add_lower_prob_le D ν X Y hr (T + 1)))

end ChernoffSumAdd

/-- **Compact-interval Taylor upper bound for `Real.exp`** (`|x| ≤ 1`, `n > 0`). -/
theorem real_exp_le_taylor_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
  linarith [(abs_sub_le_iff.mp (Real.exp_bound hx hn)).1]

/-! ## Exact Kopis noise model matching `Xiphos.Kopis.PKE` and `Xiphos.Kopis.Ring` -/

private instance instNonemptyFinTwoPow (k : ℕ) : Nonempty (Fin (2 ^ k)) := ⟨⟨0, Nat.two_pow_pos k⟩⟩
private theorem two_pow_shiftPT_eq_two_mul (P : XiphosParams) : 2 ^ P.shiftPT = 2 * 2 ^ (P.shiftPT - 1) := by
  conv_lhs => rw [show P.shiftPT = (P.shiftPT - 1) + 1 by have := P.shiftPT_pos; omega]
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Exact signed `CompressToR10` rounding error `h₁ - k` on residue `k : Fin (2 ^ shiftQP)`. -/
def roundErrRpVal (P : XiphosParams) (k : Fin (2 ^ P.shiftQP)) : ℤ := (P.h1 : ℤ) - (k.val : ℤ)
/-- `compressToRpErr P x` equals `roundErrRpVal P` on `(x + h₁).val % 2^shiftQP`. -/
theorem compressToRpErr_eq_roundErrRpVal (P : XiphosParams) (x : ZMod P.q) :
    compressToRpErr P x = roundErrRpVal P
      ⟨(x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP, Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)⟩ := rfl
/-- Every `roundErrRpVal P k` lies in `(-h₁, h₁]` (`[-3, 4]` for Kopis). -/
theorem roundErrRpVal_bounds (P : XiphosParams) (k : Fin (2 ^ P.shiftQP)) :
    -(P.h1 : ℤ) < roundErrRpVal P k ∧ roundErrRpVal P k ≤ (P.h1 : ℤ) := by
  unfold roundErrRpVal
  have hk : k.val < 2 * P.h1 := P.two_pow_shiftQP_eq_two_mul_h1 ▸ k.isLt
  omega

/-- Exact signed `CompressToRt` rounding error `k - 2 ^ (shiftPT - 1)` on `Fin (2 ^ shiftPT)`. -/
def roundErrRtVal (P : XiphosParams) (k : Fin (2 ^ P.shiftPT)) : ℤ := (k.val : ℤ) - (2 ^ (P.shiftPT - 1) : ℤ)
/-- `compressToRTErr P r` equals `roundErrRtVal P` on `(r + h₁).val % 2^shiftPT`. -/
theorem compressToRTErr_eq_roundErrRtVal (P : XiphosParams) (r : ZMod P.p) :
    compressToRTErr P r = roundErrRtVal P
      ⟨(r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT, Nat.mod_lt _ (Nat.two_pow_pos P.shiftPT)⟩ := rfl
/-- Every `roundErrRtVal P k` lies in `[-2^(shiftPT - 1), 2^(shiftPT - 1))`. -/
theorem roundErrRtVal_bounds (P : XiphosParams) (k : Fin (2 ^ P.shiftPT)) :
    -(2 ^ (P.shiftPT - 1) : ℤ) ≤ roundErrRtVal P k ∧ roundErrRtVal P k < (2 ^ (P.shiftPT - 1) : ℤ) := by
  unfold roundErrRtVal
  have : (k.val : ℤ) < 2 * (2 ^ (P.shiftPT - 1) : ℤ) := by
    exact_mod_cast (two_pow_shiftPT_eq_two_mul P ▸ k.isLt : k.val < 2 * 2 ^ (P.shiftPT - 1))
  omega

/-- Uniform index distribution over the `2 ^ shiftQP` residues of `CompressToR10`. -/
noncomputable def roundErrRpIndexPMF (P : XiphosParams) : PMF (Fin (2 ^ P.shiftQP)) := uniform _
/-- Uniform `CompressToR10` rounding-error distribution over `ℤ`. -/
noncomputable def roundErrRpPMF (P : XiphosParams) : PMF ℤ := (roundErrRpIndexPMF P).map (roundErrRpVal P)
/-- Uniform index distribution over the `2 ^ shiftPT` residues of `CompressToRt`. -/
noncomputable def roundErrRtIndexPMF (P : XiphosParams) : PMF (Fin (2 ^ P.shiftPT)) := uniform _
/-- Uniform `CompressToRt` rounding-error distribution over `ℤ`. -/
noncomputable def roundErrRtPMF (P : XiphosParams) : PMF ℤ := (roundErrRtIndexPMF P).map (roundErrRtVal P)
/-- Kopis-768 `CompressToRt` rounding-error PMF (uniform on `[-32, 31]`). -/
noncomputable def roundErrRt768PMF : PMF ℤ := roundErrRtPMF xiphos768Params
/-- Kopis-1024 `CompressToRt` rounding-error PMF (uniform on `[-8, 7]`). -/
noncomputable def roundErrRt1024PMF : PMF ℤ := roundErrRtPMF xiphos1024Params

/-- Sample space for one independent `(E, S)` product term. -/
abbrev ProdTermSample (P : XiphosParams) := Fin (2 ^ P.shiftQP) × Fin (P.μ + 1)
/-- Integer value `E * S` of one product term in `pkeInnerNoiseQ`. -/
def prodTermVal (P : XiphosParams) (p : ProdTermSample P) : ℤ := roundErrRpVal P p.1 * cbdVal P.μ p.2
/-- Independent joint distribution of one `(E, S)` pair. -/
noncomputable def prodTermSamplePMF (P : XiphosParams) : PMF (ProdTermSample P) :=
  prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ)
/-- Pushforward distribution on `ℤ` of one product term `E * S`. -/
noncomputable def prodTermPMF (P : XiphosParams) : PMF ℤ := (prodTermSamplePMF P).map (prodTermVal P)

/-- Reversing the binomial index `k ↦ μ - k` negates `cbdVal μ k` for even `μ`. -/
theorem cbdVal_rev {μ : ℕ} (hμ : 2 ∣ μ) (k : Fin (μ + 1)) : cbdVal μ (Fin.rev k) = -cbdVal μ k := by
  obtain ⟨m, rfl⟩ := hμ
  have hrev : (Fin.rev k).val = 2 * m - k.val := by simp [Fin.rev]
  have hk : k.val ≤ 2 * m := Nat.lt_succ_iff.mp k.isLt
  unfold cbdVal; rw [hrev, Nat.mul_div_right m (by omega)]; omega
/-- `CBD_μ` is symmetric under index reversal. -/
theorem cbdPMF_rev (μ : ℕ) (k : Fin (μ + 1)) : cbdPMF μ (Fin.rev k) = cbdPMF μ k := by
  rw [cbdPMF_apply, cbdPMF_apply, show (Fin.rev k).val = μ - k.val by simp [Fin.rev],
    Nat.choose_symm (Nat.lt_succ_iff.mp k.isLt)]

/-- **Sign-invariance of the single-term MGF** under `CBD_μ` symmetry. -/
theorem prodTerm_mgf_neg (P : XiphosParams) (r : ℝ) :
    pmfExpect (prodTermSamplePMF P) (fun p => r ^ (-(prodTermVal P p))) =
      pmfExpect (prodTermSamplePMF P) (fun p => r ^ (prodTermVal P p)) := by
  unfold pmfExpect prodTermSamplePMF; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
  change (prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) (e, s)).toReal * r ^ (-(prodTermVal P (e, s))) =
    (prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) (e, Fin.rev s)).toReal * r ^ (prodTermVal P (e, Fin.rev s))
  rw [prodPMF_apply, prodPMF_apply, cbdPMF_rev]; congr 2; unfold prodTermVal
  rw [cbdVal_rev P.hμ_even s, mul_neg]

/-- Number `2 * ℓ * n` of `E * S` product terms per coefficient (`1536` / `2048`). -/
def kopisInnerTerms (P : XiphosParams) : ℕ := 2 * P.ℓ * P.n
/-- Bridge equation: Kopis-768 has `1536` inner product terms per coefficient. -/
theorem kopis768_innerTerms_eq : kopisInnerTerms xiphos768Params = 1536 := rfl
/-- Bridge equation: Kopis-1024 has `2048` inner product terms per coefficient. -/
theorem kopis1024_innerTerms_eq : kopisInnerTerms xiphos1024Params = 2048 := rfl

/-- Sample space for one coefficient's modeled noise (`2 * ℓ * n` pairs plus `e_cm`). -/
abbrev KopisCoeffSample (P : XiphosParams) := (Fin (kopisInnerTerms P) → ProdTermSample P) × Fin (2 ^ P.shiftPT)
/-- Independent-uniform rounding-error distribution for one coefficient of `pkeNoiseQ`. -/
noncomputable def kopisCoeffSamplePMF (P : XiphosParams) : PMF (KopisCoeffSample P) :=
  prodPMF (piPMF fun _ : Fin (kopisInnerTerms P) => prodTermSamplePMF P) (roundErrRtIndexPMF P)
/-- Modeled `R_q`-scale single-coefficient noise matching `pkeNoiseQ`. -/
def kopisCoeffNoiseQ (P : XiphosParams) (ω : KopisCoeffSample P) : ℤ :=
  (∑ i : Fin (kopisInnerTerms P), prodTermVal P (ω.1 i)) + ((2 ^ P.shiftQP : ℕ) : ℤ) * roundErrRtVal P ω.2
/-- Exact negation of the sharp decryption bound `[-q/4, q/4)`. -/
def kopisNoiseQExceeds (P : XiphosParams) (z : ℤ) : Prop :=
  z < -((P.q / 4 : ℕ) : ℤ) ∨ ((P.q / 4 : ℕ) : ℤ) ≤ z
/-- Computable `DecidablePred` instance for `kopisNoiseQExceeds P`. -/
instance instDecidablePredKopisNoiseQExceeds (P : XiphosParams) : DecidablePred (kopisNoiseQExceeds P) :=
  fun z => inferInstanceAs (Decidable (z < -((P.q / 4 : ℕ) : ℤ) ∨ ((P.q / 4 : ℕ) : ℤ) ≤ z))

/-! ### Exact deterministic algebraic identity `pkeNoiseQ = dfrLinearForm` (CF-12) -/

/-- Exact linear form matching `kopisCoeffNoiseQ`: the sum of `2 * ℓ * n` signed `(e, s)` product
terms plus `2 ^ shiftQP * e_cm`. -/
def dfrLinearForm (P : XiphosParams)
    (terms : Fin (kopisInnerTerms P) → ℤ × ℤ) (eCm : ℤ) : ℤ :=
  (∑ idx : Fin (kopisInnerTerms P), (terms idx).1 * (terms idx).2) +
    ((2 ^ P.shiftQP : ℕ) : ℤ) * eCm

/-- The modeled coefficient noise `kopisCoeffNoiseQ` is definitionally an instance of
`dfrLinearForm`. -/
theorem kopisCoeffNoiseQ_eq_dfrLinearForm (P : XiphosParams) (ω : KopisCoeffSample P) :
    kopisCoeffNoiseQ P ω =
      dfrLinearForm P
        (fun idx => (roundErrRpVal P (ω.1 idx).1, cbdVal P.μ (ω.1 idx).2))
        (roundErrRtVal P ω.2) := rfl

/-- Canonical equivalence indexing the `2 * ℓ * n` inner rounding-product terms of `pkeInnerNoiseQ`
by `(isFirst, j, i) : Bool × Fin P.ℓ × Fin P.n` (`true` for `e_{b'} ⋅ s`, `false` for
`-e_b ⋅ s'`). -/
def innerTermEquiv (P : XiphosParams) :
    Fin (kopisInnerTerms P) ≃ Bool × Fin P.ℓ × Fin P.n where
  toFun idx :=
    let rem := idx.val % (P.ℓ * P.n)
    (decide (idx.val < P.ℓ * P.n),
     ⟨rem / P.n, (Nat.div_lt_iff_lt_mul P.hn).mpr (Nat.mod_lt _ (Nat.mul_pos P.hℓ P.hn))⟩,
     ⟨rem % P.n, Nat.mod_lt _ P.hn⟩)
  invFun t :=
    let base := t.2.1.val * P.n + t.2.2.val
    have hbase : base < P.ℓ * P.n := by
      have hj := t.2.1.isLt; have hi := t.2.2.isLt
      calc t.2.1.val * P.n + t.2.2.val < (t.2.1.val + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hj
    have h2 : kopisInnerTerms P = P.ℓ * P.n + P.ℓ * P.n := by
      unfold kopisInnerTerms; ring
    if t.1 then ⟨base, by omega⟩ else ⟨P.ℓ * P.n + base, by omega⟩
  left_inv idx := by
    have hpos : 0 < P.ℓ * P.n := Nat.mul_pos P.hℓ P.hn
    have h2 : kopisInnerTerms P = P.ℓ * P.n + P.ℓ * P.n := by
      unfold kopisInnerTerms; ring
    have hdm : idx.val % (P.ℓ * P.n) / P.n * P.n + idx.val % (P.ℓ * P.n) % P.n =
        idx.val % (P.ℓ * P.n) := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ P.n
    apply Fin.ext; dsimp only
    by_cases h : idx.val < P.ℓ * P.n
    · simp only [h, decide_true, ↓reduceIte, Nat.mod_eq_of_lt h]
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val P.n
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hdm]
      have hsub : idx.val % (P.ℓ * P.n) = idx.val - P.ℓ * P.n := by
        conv_lhs => rw [show idx.val = (idx.val - P.ℓ * P.n) + P.ℓ * P.n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv t := by
    rcases t with ⟨b, j, i⟩
    have hbase : j.val * P.n + i.val < P.ℓ * P.n := by
      have hj := j.isLt; have hi := i.isLt
      calc j.val * P.n + i.val < (j.val + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hj
    have hdiv : (j.val * P.n + i.val) / P.n = j.val := by
      rw [Nat.mul_comm j.val P.n, Nat.mul_add_div P.hn, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hmod : (j.val * P.n + i.val) % P.n = i.val := by
      rw [Nat.mul_comm j.val P.n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    cases b
    · dsimp only
      have hge : ¬ P.ℓ * P.n + (j.val * P.n + i.val) < P.ℓ * P.n := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hge, decide_false,
        Nat.add_mod_left, Nat.mod_eq_of_lt hbase, hdiv, hmod]
    · dsimp only
      simp only [↓reduceIte, hbase, decide_true, Nat.mod_eq_of_lt hbase, hdiv, hmod]

/-- Exact `CompressToR10` rounding-residue index `((x + h₁).val % 2^shiftQP)` for each inner term
of `(pkeInnerNoiseQ P A s s').coeff k`. -/
def pkeNoiseRpIndices (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ)
    (idx : Fin (kopisInnerTerms P)) : Fin (2 ^ P.shiftQP) :=
  let (isFirst, j, i) := innerTermEquiv P idx
  let x := if isFirst then (matVecMul A s' j).coeff i else (matVecMul (matTranspose A) s j).coeff i
  ⟨(x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP, Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)⟩

/-- Exact signed secret coefficient (`± centeredVal ...`) pairing with each `CompressToR10`
rounding residual in `(pkeInnerNoiseQ P A s s').coeff k`. -/
def pkeNoiseSignSecret (P : XiphosParams)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (k : Fin P.n)
    (idx : Fin (kopisInnerTerms P)) : ℤ :=
  let (isFirst, j, i) := innerTermEquiv P idx
  if isFirst then
    if h : i.val ≤ k.val then centeredVal ((s j).coeff ⟨k.val - i.val, by omega⟩)
    else -centeredVal ((s j).coeff ⟨P.n + k.val - i.val, by omega⟩)
  else
    if h : i.val ≤ k.val then -centeredVal ((s' j).coeff ⟨k.val - i.val, by omega⟩)
    else centeredVal ((s' j).coeff ⟨P.n + k.val - i.val, by omega⟩)

/-- Exact `CompressToRt` rounding-residue index `((r + h₁).val % 2^shiftPT)` for the ciphertext
compression error `(pkeCiphertextNoiseP P A s s' m).coeff k`. -/
def pkeNoiseRtIndex (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (k : Fin P.n) : Fin (2 ^ P.shiftPT) :=
  let r := (vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s') -
    encodeMsgPoly P m).coeff k
  ⟨(r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT, Nat.mod_lt _ (Nat.two_pow_pos P.shiftPT)⟩

/-- **Exact deterministic algebraic identity (CF-12).** For every parameter set `P`, matrix `A`,
secrets `s, s'`, message `m`, and coordinate `k`, `(pkeNoiseQ P A s s' m).coeff k` equals
`dfrLinearForm P` evaluated on the exact `compressToR10` / `compressToRT` rounding residuals and
signed centered secret coefficients. No probabilistic or independence assumption is used. -/
theorem pkeNoiseQ_coeff_eq_dfrLinearForm (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (k : Fin P.n) :
    (pkeNoiseQ P A s s' m).coeff k =
      dfrLinearForm P
        (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P A s s' idx),
                     pkeNoiseSignSecret P s s' k idx))
        (roundErrRtVal P (pkeNoiseRtIndex P A s s' m k)) := by
  unfold pkeNoiseQ dfrLinearForm; dsimp only
  have hrt : (pkeCiphertextNoiseP P A s s' m).coeff k =
      roundErrRtVal P (pkeNoiseRtIndex P A s s' m k) :=
    compressToRTErr_eq_roundErrRtVal P _
  rw [hrt]; congr 1
  have hsum :
      ∑ idx : Fin (kopisInnerTerms P),
          roundErrRpVal P (pkeNoiseRpIndices P A s s' idx) * pkeNoiseSignSecret P s s' k idx =
        ∑ t : Bool × Fin P.ℓ × Fin P.n,
          roundErrRpVal P
            ⟨((if t.1 then (matVecMul A s' t.2.1).coeff t.2.2
               else (matVecMul (matTranspose A) s t.2.1).coeff t.2.2) + (P.h1 : ZMod P.q)).val %
              2 ^ P.shiftQP, Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)⟩ *
          (if t.1 then
            if h : t.2.2.val ≤ k.val then centeredVal ((s t.2.1).coeff ⟨k.val - t.2.2.val, by omega⟩)
            else -centeredVal ((s t.2.1).coeff ⟨P.n + k.val - t.2.2.val, by omega⟩)
           else
            if h : t.2.2.val ≤ k.val then -centeredVal ((s' t.2.1).coeff ⟨k.val - t.2.2.val, by omega⟩)
            else centeredVal ((s' t.2.1).coeff ⟨P.n + k.val - t.2.2.val, by omega⟩)) :=
    Fintype.sum_equiv (innerTermEquiv P) _ _ fun idx => by
      simp [pkeNoiseRpIndices, pkeNoiseSignSecret]
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Fintype.sum_prod_type]
  have hpos :
      (∑ j : Fin P.ℓ, ∑ i : Fin P.n,
          roundErrRpVal P ⟨((matVecMul A s' j).coeff i + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP,
            Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)⟩ *
          (if h : i.val ≤ k.val then centeredVal ((s j).coeff ⟨k.val - i.val, by omega⟩)
           else -centeredVal ((s j).coeff ⟨P.n + k.val - i.val, by omega⟩))) =
        (vecDot (compressToR10ErrVec P (matVecMul A s')) (vecMap centeredVal s)).coeff k := by
    simp only [vecDot, Poly.sum_coeff, Poly.mul_coeff, vecMap, compressToR10ErrVec, Poly.map_coeff]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← compressToRpErr_eq_roundErrRpVal P]
    split_ifs <;> ring
  have hneg :
      (∑ j : Fin P.ℓ, ∑ i : Fin P.n,
          roundErrRpVal P ⟨((matVecMul (matTranspose A) s j).coeff i + (P.h1 : ZMod P.q)).val %
            2 ^ P.shiftQP, Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)⟩ *
          (if h : i.val ≤ k.val then -centeredVal ((s' j).coeff ⟨k.val - i.val, by omega⟩)
           else centeredVal ((s' j).coeff ⟨P.n + k.val - i.val, by omega⟩))) =
        -(vecDot (compressToR10ErrVec P (matVecMul (matTranspose A) s)) (vecMap centeredVal s')).coeff k := by
    simp only [vecDot, Poly.sum_coeff, Poly.mul_coeff, vecMap, compressToR10ErrVec, Poly.map_coeff,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [← compressToRpErr_eq_roundErrRpVal P]
    split_ifs <;> ring
  rw [hpos, hneg]
  simp only [pkeInnerNoiseQ, sub_eq_add_neg, Poly.add_coeff, Poly.neg_coeff]

/-- **Assumption (DFR marginal independence).** Isolates ONLY the distributional independence
hypothesis comparing each coordinate's tail probability of `dfrLinearForm` on the exact
`compressToR10` / `compressToRT` rounding residuals of `pkeNoiseQ` against the
independent-uniform model `kopisCoeffNoiseQ`. The algebraic identity connecting
`(pkeNoiseQ P A s s' m).coeff k` to `dfrLinearForm` is proved unconditionally in
`pkeNoiseQ_coeff_eq_dfrLinearForm`. -/
structure KopisDfrIndependenceAssumption (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ)
    (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) : Prop where
  /-- Marginal tail domination of the exact rounding-residual linear form by `kopisCoeffNoiseQ`. -/
  hmarg : ∀ k : Fin P.n,
    pmfProb ν (fun ω => kopisNoiseQExceeds P
      (dfrLinearForm P
        (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P (matA ω) (secS ω) (secS' ω) idx),
                     pkeNoiseSignSecret P (secS ω) (secS' ω) k idx))
        (roundErrRtVal P (pkeNoiseRtIndex P (matA ω) (secS ω) (secS' ω) m k)))) ≤
    pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω))

/-- **Exact link to `Xiphos.Kopis.PKE`:** avoiding `kopisNoiseQExceeds` yields exact decryption. -/
theorem pkeDecrypt_eq_of_not_kopisNoiseQExceeds (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (h : ∀ k : Fin P.n, ¬ kopisNoiseQExceeds P ((pkeNoiseQ P A s s' m).coeff k)) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') = m :=
  pkeDecrypt_pkeEncrypt_eq_of_noiseQ_bounds P A s s' m fun k => by
    have := h k; unfold kopisNoiseQExceeds at this; push Not at this; exact this

/-! ## Exact rational MGF evaluation and geometric-series `e_cm` bound -/

/-- Computable exact rational single-term MGF `E[r ^ (E * S)]`. -/
def prodTermRatMGF (P : XiphosParams) (r : ℚ) : ℚ :=
  ∑ e : Fin (2 ^ P.shiftQP), ∑ s : Fin (P.μ + 1),
    (1 / (2 ^ P.shiftQP : ℚ)) * cbdWeight P.μ s * r ^ (roundErrRpVal P e * cbdVal P.μ s)

private theorem roundErrRtIndexPMF_toReal_eq (P : XiphosParams) (k : Fin (2 ^ P.shiftPT)) :
    (roundErrRtIndexPMF P k).toReal = ((2 ^ P.shiftPT : ℝ))⁻¹ := by
  simp [roundErrRtIndexPMF, Xiphos.Oracle.uniform, PMF.ofFintype_apply, ENNReal.toReal_inv]

/-- `E[(r : ℝ) ^ (E * S)] = prodTermRatMGF P r`. -/
theorem pmfExpect_prodTerm_zpow_eq (P : XiphosParams) (r : ℚ) :
    pmfExpect (prodTermSamplePMF P) (fun p => (r : ℝ) ^ (prodTermVal P p)) = (prodTermRatMGF P r : ℝ) := by
  unfold pmfExpect prodTermSamplePMF prodTermRatMGF prodTermVal
  rw [Fintype.sum_prod_type]; push_cast
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_
  rw [prodPMF_apply, ENNReal.toReal_mul]
  simp only [roundErrRpIndexPMF, Xiphos.Oracle.uniform, PMF.ofFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, cbdPMF_apply, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, cbdWeight]
  push_cast; simp [one_div]

private theorem uniform_shifted_geom_sum_le {a : ℝ} (ha : 1 < a) (L : ℕ) :
    ((2 * L : ℝ))⁻¹ * (∑ k : Fin (2 * L), a ^ ((k.val : ℤ) - (L : ℤ))) ≤
      a ^ L / ((2 * L : ℝ) * (a - 1)) := by
  have ha0 : a ≠ 0 := by linarith
  have hfac : ∑ k : Fin (2 * L), a ^ ((k.val : ℤ) - (L : ℤ)) =
      a ^ (-(L : ℤ)) * ∑ k ∈ Finset.range (2 * L), a ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => a ^ k) (2 * L), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [sub_eq_add_neg, add_comm, zpow_add₀ ha0, zpow_natCast]
  rw [hfac, eq_div_of_mul_eq (by linarith : a - 1 ≠ 0) (geom_sum_mul a (2 * L))]
  have hnum : a ^ (-(L : ℤ)) * (a ^ (2 * L) - 1) ≤ a ^ L := by
    have hmul : a ^ (-(L : ℤ)) * a ^ (2 * L) = a ^ L := by
      rw [← zpow_natCast a (2 * L), ← zpow_add₀ ha0,
        show -(L : ℤ) + ((2 * L : ℕ) : ℤ) = (L : ℤ) by push_cast; omega, zpow_natCast]
    linarith [zpow_nonneg (by linarith : 0 ≤ a) (-(L : ℤ))]
  calc ((2 * L : ℝ))⁻¹ * (a ^ (-(L : ℤ)) * ((a ^ (2 * L) - 1) / (a - 1)))
      = (a ^ (-(L : ℤ)) * (a ^ (2 * L) - 1)) / ((2 * L : ℝ) * (a - 1)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv (2 * L : ℝ) (a - 1)]; ring
    _ ≤ a ^ L / ((2 * L : ℝ) * (a - 1)) := div_le_div_of_nonneg_right hnum (by positivity)

/-- **Geometric-series MGF upper bound for `2^shiftQP * e_cm` (upper tail).** -/
theorem pmfExpect_roundErrRt_zpow_le (P : XiphosParams) {r : ℚ} (hr : 1 < r) :
    pmfExpect (roundErrRtIndexPMF P)
        (fun k => (r : ℝ) ^ (((2 ^ P.shiftQP : ℕ) : ℤ) * roundErrRtVal P k)) ≤
      ((r ^ (2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1)) /
        ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1)) : ℚ) : ℝ) := by
  set S : ℕ := 2 ^ P.shiftQP; set L : ℕ := 2 ^ (P.shiftPT - 1)
  have h2L : 2 ^ P.shiftPT = 2 * L := two_pow_shiftPT_eq_two_mul P
  have h2LR : (2 ^ P.shiftPT : ℝ) = 2 * (L : ℝ) := by exact_mod_cast h2L
  have ha : (1 : ℝ) < (r : ℝ) ^ S := one_lt_pow₀ (by exact_mod_cast hr) (Nat.two_pow_pos _).ne'
  unfold pmfExpect; simp_rw [roundErrRtIndexPMF_toReal_eq, ← Finset.mul_sum]
  rw [show ∑ k : Fin (2 ^ P.shiftPT), (r : ℝ) ^ ((S : ℤ) * roundErrRtVal P k) =
      ∑ k : Fin (2 * L), ((r : ℝ) ^ S) ^ ((k.val : ℤ) - (L : ℤ)) from
    Fintype.sum_equiv (finCongr h2L) _ _ fun _ => by
      simp only [roundErrRtVal, ← zpow_natCast (r : ℝ) S, ← zpow_mul]; rfl, h2LR]
  refine (uniform_shifted_geom_sum_le ha L).trans_eq ?_; push_cast; rw [h2LR, ← pow_mul]

/-- **Geometric-series MGF upper bound for `-(2^shiftQP * e_cm)` (lower tail).** -/
theorem pmfExpect_roundErrRt_neg_zpow_le (P : XiphosParams) {r : ℚ} (hr : 1 < r) :
    pmfExpect (roundErrRtIndexPMF P)
        (fun k => (r : ℝ) ^ (-(((2 ^ P.shiftQP : ℕ) : ℤ) * roundErrRtVal P k))) ≤
      ((r ^ (2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1) + 2 ^ P.shiftQP) /
        ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1)) : ℚ) : ℝ) := by
  set S : ℕ := 2 ^ P.shiftQP
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℚ) < r).ne'
  have hshift : pmfExpect (roundErrRtIndexPMF P) (fun k => (r : ℝ) ^ (-((S : ℤ) * roundErrRtVal P k))) =
      (r : ℝ) ^ S * pmfExpect (roundErrRtIndexPMF P) (fun k => (r : ℝ) ^ ((S : ℤ) * roundErrRtVal P k)) := by
    unfold pmfExpect; rw [Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    change (roundErrRtIndexPMF P k).toReal * (r : ℝ) ^ (-((S : ℤ) * roundErrRtVal P k)) =
      (r : ℝ) ^ S * ((roundErrRtIndexPMF P (Fin.rev k)).toReal * (r : ℝ) ^ ((S : ℤ) * roundErrRtVal P (Fin.rev k)))
    rw [roundErrRtIndexPMF_toReal_eq, roundErrRtIndexPMF_toReal_eq]
    have hrev_val : -(roundErrRtVal P k) = roundErrRtVal P (Fin.rev k) + 1 := by
      unfold roundErrRtVal
      have hk := k.isLt
      have h2Lcast : ((2 ^ P.shiftPT : ℕ) : ℤ) = 2 * (2 ^ (P.shiftPT - 1) : ℤ) := by
        exact_mod_cast two_pow_shiftPT_eq_two_mul P
      rw [show (Fin.rev k).val = 2 ^ P.shiftPT - (k.val + 1) by simp [Fin.rev]]; omega
    rw [show -((S : ℤ) * roundErrRtVal P k) = (S : ℤ) + (S : ℤ) * roundErrRtVal P (Fin.rev k) by
        rw [← mul_neg, hrev_val]; ring, zpow_add₀ hr0, zpow_natCast]; ring
  rw [hshift]
  exact (mul_le_mul_of_nonneg_left (pmfExpect_roundErrRt_zpow_le P hr) (by positivity)).trans_eq
    (by push_cast; rw [pow_add]; ring)

/-- **Master rational Chernoff bound for a single Kopis noise coefficient.** -/
theorem kopis_single_coeff_chernoff_prob_le (P : XiphosParams) {r M : ℚ}
    (hr : 1 < r) (hM : prodTermRatMGF P r ≤ M)
    (hmargin : 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1) ≤ P.q / 4) :
    pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤
      (((M ^ kopisInnerTerms P / r ^ (P.q / 4 - 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1))) *
        ((1 + r ^ (2 ^ P.shiftQP - 1)) / ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1))) : ℚ) : ℝ) := by
  set N : ℕ := kopisInnerTerms P; set S : ℕ := 2 ^ P.shiftQP
  set L : ℕ := 2 ^ (P.shiftPT - 1); set Q : ℕ := P.q / 4
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hMnn : (0 : ℝ) ≤ (prodTermRatMGF P r : ℝ) := by
    rw [← pmfExpect_prodTerm_zpow_eq P r]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  have hMR : (prodTermRatMGF P r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpow := pow_le_pow_left₀ hMnn hMR N
  have hch := chernoff_zpow_sum_add_asymm_prob_le
    (fun _ : Fin N => prodTermSamplePMF P) (roundErrRtIndexPMF P)
    (fun _ p => prodTermVal P p) (fun k => ((S : ℕ) : ℤ) * roundErrRtVal P k) hrR (Q : ℤ)
  simp_rw [prodTerm_mgf_neg P (r : ℝ), pmfExpect_prodTerm_zpow_eq P r,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hch
  have hcm_nn : ∀ f : Fin (2 ^ P.shiftPT) → ℤ,
      0 ≤ pmfExpect (roundErrRtIndexPMF P) (fun k => (r : ℝ) ^ (f k)) := fun _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  have hup := mul_le_mul (mul_le_mul_of_nonneg_left hMpow (zpow_nonneg hrpos.le (-(Q : ℤ))))
    (pmfExpect_roundErrRt_zpow_le P hr) (hcm_nn _)
    (mul_nonneg (zpow_nonneg hrpos.le (-(Q : ℤ))) (pow_nonneg (hMnn.trans hMR) N))
  have hlo := mul_le_mul (mul_le_mul_of_nonneg_left hMpow (zpow_nonneg hrpos.le (-((Q : ℤ) + 1))))
    (pmfExpect_roundErrRt_neg_zpow_le P hr) (hcm_nn _)
    (mul_nonneg (zpow_nonneg hrpos.le (-((Q : ℤ) + 1))) (pow_nonneg (hMnn.trans hMR) N))
  refine hch.trans ((add_le_add hup hlo).trans_eq ?_)
  have hSpos : 1 ≤ S := Nat.two_pow_pos P.shiftQP
  have hc1 : (r : ℝ) ^ (-(Q : ℤ)) * (r : ℝ) ^ (S * L) = ((r : ℝ) ^ (Q - S * L))⁻¹ := by
    rw [← zpow_natCast (r : ℝ) (S * L), ← zpow_add₀ hrpos.ne', ← zpow_natCast (r : ℝ) (Q - S * L), ← zpow_neg]
    congr 1; omega
  have hc2 : (r : ℝ) ^ (-((Q : ℤ) + 1)) * (r : ℝ) ^ (S * L + S) =
      ((r : ℝ) ^ (Q - S * L))⁻¹ * (r : ℝ) ^ (S - 1) := by
    rw [← zpow_natCast (r : ℝ) (S * L + S), ← zpow_add₀ hrpos.ne', ← zpow_natCast (r : ℝ) (Q - S * L),
      ← zpow_neg, ← zpow_natCast (r : ℝ) (S - 1), ← zpow_add₀ hrpos.ne']
    congr 1; omega
  push_cast
  calc (r : ℝ) ^ (-(Q : ℤ)) * (M : ℝ) ^ N * ((r : ℝ) ^ (S * L) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) +
        (r : ℝ) ^ (-((Q : ℤ) + 1)) * (M : ℝ) ^ N * ((r : ℝ) ^ (S * L + S) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1)))
      = ((M : ℝ) ^ N / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) *
          ((r : ℝ) ^ (-(Q : ℤ)) * (r : ℝ) ^ (S * L) + (r : ℝ) ^ (-((Q : ℤ) + 1)) * (r : ℝ) ^ (S * L + S)) := by ring
    _ = (M : ℝ) ^ N / (r : ℝ) ^ (Q - S * L) *
          ((1 + (r : ℝ) ^ (S - 1)) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) := by rw [hc1, hc2]; ring

/-! ## Dyadic squaring helper and exact rational MGF evaluations -/

private theorem dyadic_sq_le {x a b : ℚ} {k k' : ℕ} (δ : ℕ)
    (hx0 : 0 ≤ x) (hx : x ≤ a / (2 ^ k : ℚ)) (hab : a ^ 2 * (2 ^ δ : ℚ) ≤ b) (hk : 2 * k + δ = k') :
    x ^ 2 ≤ b / (2 ^ k' : ℚ) := by
  subst hk; refine (pow_le_pow_left₀ hx0 hx 2).trans ?_
  rw [show (a / (2 ^ k : ℚ)) ^ 2 = (a ^ 2 * (2 ^ δ : ℚ)) / (2 ^ (2 * k + δ) : ℚ) by
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_add, mul_div_mul_right _ _ (by positivity)]]
  exact div_le_div_of_nonneg_right hab (by positivity)

private theorem dyadic_mul_le_inv_two_pow {x p a p_hi : ℚ} {k m : ℕ} (δ : ℕ)
    (hx0 : 0 ≤ x) (hp0 : 0 ≤ p) (hx : x ≤ a / (2 ^ k : ℚ)) (hp : p ≤ p_hi)
    (hprod : a * p_hi * (2 ^ δ : ℚ) ≤ 1) (hm : k + δ = m) : x * p ≤ (2 ^ m : ℚ)⁻¹ := by
  subst hm
  have ha0 : 0 ≤ a := (div_nonneg_iff.mp (hx0.trans hx)).resolve_right
    (fun h => by linarith [h.2, show (0 : ℚ) < 2 ^ k by positivity]) |>.1
  refine (mul_le_mul hx hp hp0 (div_nonneg ha0 (by positivity))).trans ?_
  rw [show (a / (2 ^ k : ℚ)) * p_hi = (a * p_hi * (2 ^ δ : ℚ)) / (2 ^ (k + δ) : ℚ) by rw [pow_add]; field_simp, ← one_div]
  exact div_le_div_of_nonneg_right hprod (by positivity)

private theorem div_pow_mul_eq (a b : ℚ) (p q k : ℕ) : a ^ (p * k) / b ^ (q * k) = (a ^ p / b ^ q) ^ k := by
  rw [div_pow, ← pow_mul, ← pow_mul]

private theorem prodTermRatMGF_kopis768_le : prodTermRatMGF xiphos768Params (31 / 28) ≤ 105987 / 100000 := by
  have hinner : ∀ (r : ℚ) (e : ℤ),
      (∑ s : Fin 9, (1 / 8 : ℚ) * cbdWeight 8 s * r ^ (e * cbdVal 8 s)) =
        (70 + 56 * (r ^ e + r ^ (-e)) + 28 * (r ^ (2 * e) + r ^ (-(2 * e))) +
          8 * (r ^ (3 * e) + r ^ (-(3 * e))) + (r ^ (4 * e) + r ^ (-(4 * e)))) / 2048 := fun r e => by
    rw [show (∑ s : Fin 9, (1 / 8 : ℚ) * cbdWeight 8 s * r ^ (e * cbdVal 8 s)) =
      ∑ k ∈ Finset.range 9, (1 / 8 : ℚ) * ((Nat.choose 8 k : ℚ) / (2 ^ 8 : ℚ)) * r ^ (e * ((k : ℤ) - 4)) by
        rw [← Fin.sum_univ_eq_sum_range]; rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [Nat.choose]
    simp_rw [mul_comm e (2 : ℤ), mul_comm e (3 : ℤ), mul_comm e (4 : ℤ)]; ring
  have hval : ∀ r : ℚ, prodTermRatMGF xiphos768Params r =
      (746 + 112 * (r ^ 1 + (r ^ 1)⁻¹) + 168 * (r ^ 2 + (r ^ 2)⁻¹) +
        128 * (r ^ 3 + (r ^ 3)⁻¹) + 114 * (r ^ 4 + (r ^ 4)⁻¹) +
        72 * (r ^ 6 + (r ^ 6)⁻¹) + 30 * (r ^ 8 + (r ^ 8)⁻¹) +
        16 * (r ^ 9 + (r ^ 9)⁻¹) + 10 * (r ^ 12 + (r ^ 12)⁻¹) +
        (r ^ 16 + (r ^ 16)⁻¹)) / 2048 := fun r => by
    unfold prodTermRatMGF
    rw [show (∑ e : Fin (2 ^ xiphos768Params.shiftQP), ∑ s : Fin (xiphos768Params.μ + 1),
          (1 / (2 ^ xiphos768Params.shiftQP : ℚ)) * cbdWeight xiphos768Params.μ s *
            r ^ (roundErrRpVal xiphos768Params e * cbdVal xiphos768Params.μ s)) =
        ∑ k ∈ Finset.range 8, ∑ s : Fin 9, (1 / 8 : ℚ) * cbdWeight 8 s * r ^ (((4 : ℤ) - (k : ℤ)) * cbdVal 8 s) by
      rw [← Fin.sum_univ_eq_sum_range]; change ∑ e : Fin 8, ∑ s : Fin 9, _ = _
      simp_rw [show (2 ^ xiphos768Params.shiftQP : ℚ) = 8 by norm_num [xiphos768Params, XiphosParams.shiftQP],
        roundErrRpVal, xiphos768Params_h1]; rfl]
    simp_rw [hinner, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, Int.reduceMul,
      zpow_neg, zpow_ofNat, inv_inv]; ring
  rw [hval (31 / 28)]; norm_num

private theorem prodTermRatMGF_kopis1024_le : prodTermRatMGF xiphos1024Params (9 / 8) ≤ 10601 / 10000 := by
  have hinner : ∀ (r : ℚ) (e : ℤ),
      (∑ s : Fin 7, (1 / 8 : ℚ) * cbdWeight 6 s * r ^ (e * cbdVal 6 s)) =
        (20 + 15 * (r ^ e + r ^ (-e)) + 6 * (r ^ (2 * e) + r ^ (-(2 * e))) +
          (r ^ (3 * e) + r ^ (-(3 * e)))) / 512 := fun r e => by
    rw [show (∑ s : Fin 7, (1 / 8 : ℚ) * cbdWeight 6 s * r ^ (e * cbdVal 6 s)) =
      ∑ k ∈ Finset.range 7, (1 / 8 : ℚ) * ((Nat.choose 6 k : ℚ) / (2 ^ 6 : ℚ)) * r ^ (e * ((k : ℤ) - 3)) by
        rw [← Fin.sum_univ_eq_sum_range]; rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num [Nat.choose]
    simp_rw [mul_comm e (2 : ℤ), mul_comm e (3 : ℤ)]; ring
  have hval : ∀ r : ℚ, prodTermRatMGF xiphos1024Params r =
      (204 + 30 * (r ^ 1 + (r ^ 1)⁻¹) + 42 * (r ^ 2 + (r ^ 2)⁻¹) +
        32 * (r ^ 3 + (r ^ 3)⁻¹) + 27 * (r ^ 4 + (r ^ 4)⁻¹) +
        14 * (r ^ 6 + (r ^ 6)⁻¹) + 6 * (r ^ 8 + (r ^ 8)⁻¹) +
        2 * (r ^ 9 + (r ^ 9)⁻¹) + (r ^ 12 + (r ^ 12)⁻¹)) / 512 := fun r => by
    unfold prodTermRatMGF
    rw [show (∑ e : Fin (2 ^ xiphos1024Params.shiftQP), ∑ s : Fin (xiphos1024Params.μ + 1),
          (1 / (2 ^ xiphos1024Params.shiftQP : ℚ)) * cbdWeight xiphos1024Params.μ s *
            r ^ (roundErrRpVal xiphos1024Params e * cbdVal xiphos1024Params.μ s)) =
        ∑ k ∈ Finset.range 8, ∑ s : Fin 7, (1 / 8 : ℚ) * cbdWeight 6 s * r ^ (((4 : ℤ) - (k : ℤ)) * cbdVal 6 s) by
      rw [← Fin.sum_univ_eq_sum_range]; change ∑ e : Fin 8, ∑ s : Fin 7, _ = _
      simp_rw [show (2 ^ xiphos1024Params.shiftQP : ℚ) = 8 by norm_num [xiphos1024Params, XiphosParams.shiftQP],
        roundErrRpVal, xiphos1024Params_h1]; rfl]
    simp_rw [hinner, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, Int.reduceMul,
      zpow_neg, zpow_ofNat, inv_inv]; ring
  rw [hval (9 / 8)]; norm_num

/-! ## Concrete Kopis-768 and Kopis-1024 DFR bounds -/

private theorem kopis_cbd_dfr_of_single (P : XiphosParams) {k : ℕ}
    (hsingle : pmfProb (kopisCoeffSamplePMF P)
      (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤ (2 ^ (k + 8) : ℝ)⁻¹) :
    (256 : ℝ) * pmfProb (kopisCoeffSamplePMF P)
        (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤ (2 ^ k : ℝ)⁻¹ ∧
    (∀ {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (noise : Ω → Fin 256 → ℤ),
      (∀ i : Fin 256, pmfProb ν (fun ω => kopisNoiseQExceeds P (noise ω i)) ≤
        pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω))) →
      pmfProb ν (fun ω => ∃ i : Fin 256, kopisNoiseQExceeds P (noise ω i)) ≤ (2 ^ k : ℝ)⁻¹ ∧
        ν.toOuterMeasure {ω | ∃ i : Fin 256, kopisNoiseQExceeds P (noise ω i)} ≤ ((2 : ℝ≥0∞) ^ k)⁻¹) := by
  have h256 : (256 : ℝ) * pmfProb (kopisCoeffSamplePMF P)
      (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤ (2 ^ k : ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans_eq (by rw [pow_add, mul_inv]; norm_num; ring)
  refine ⟨h256, fun ν noise hmarg => ?_⟩
  have hunion := ((pmfProb_exists_le_sum ν _).trans (Finset.sum_le_sum fun i _ => hmarg i)).trans
    (by simpa [Finset.sum_const, nsmul_eq_mul] using h256)
  exact ⟨hunion, ofReal_inv_two_pow k ▸ toOuterMeasure_le_of_pmfProb_le ν _ hunion⟩

private theorem kopis_single_coeff_dfr_of_rat (P : XiphosParams) {r M : ℚ} {k : ℕ}
    (hr : 1 < r) (hM : prodTermRatMGF P r ≤ M) (hmargin : 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1) ≤ P.q / 4)
    (hrat : (((M ^ kopisInnerTerms P / r ^ (P.q / 4 - 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1))) *
      ((1 + r ^ (2 ^ P.shiftQP - 1)) / ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1))) : ℚ)) ≤ (2 ^ k : ℚ)⁻¹) :
    pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤ (2 ^ k : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF P).toOuterMeasure {ω | kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)} ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have hreal := (kopis_single_coeff_chernoff_prob_le P hr hM hmargin).trans
    (by simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat)
  exact ⟨hreal, ofReal_inv_two_pow k ▸ toOuterMeasure_le_of_pmfProb_le _ _ hreal⟩

/-- **Kopis-768 single-coefficient DFR bound (`≤ 2 ^ (-139)`).** -/
theorem kopis768_single_coeff_dfr_error_bound :
    pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤ (2 ^ 139 : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF xiphos768Params).toOuterMeasure
        {ω | kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)} ≤ ((2 : ℝ≥0∞) ^ 139)⁻¹ := by
  refine kopis_single_coeff_dfr_of_rat xiphos768Params (r := 31 / 28) (M := 105987 / 100000)
    (by norm_num) prodTermRatMGF_kopis768_le (by decide) ?_
  rw [kopis768_innerTerms_eq,
    show xiphos768Params.q / 4 - 2 ^ xiphos768Params.shiftQP * 2 ^ (xiphos768Params.shiftPT - 1) = 1792 from rfl,
    show 2 ^ xiphos768Params.shiftQP - 1 = 7 from rfl,
    show (2 ^ xiphos768Params.shiftPT : ℚ) = 64 by norm_num [xiphos768Params, XiphosParams.shiftPT],
    show 2 ^ xiphos768Params.shiftQP = 8 from rfl,
    show (1536 : ℕ) = 6 * 256 from rfl, show (1792 : ℕ) = 7 * 256 from rfl, div_pow_mul_eq]
  generalize hxdef : (105987 / 100000 : ℚ) ^ 6 / (31 / 28 : ℚ) ^ 7 = x
  have hx0 : 0 ≤ x := by rw [← hxdef]; positivity
  have h1 := dyadic_sq_le 1 hx0 (by rw [← hxdef]; norm_num : x ≤ (695169 / 1000000 : ℚ) / (2 ^ 0 : ℚ))
    (b := 966520 / 1000000) (by norm_num) (k' := 1) rfl
  have h2 := dyadic_sq_le 0 (sq_nonneg _) h1 (b := 934161 / 1000000) (by norm_num) (k' := 2) rfl
  have h3 := dyadic_sq_le 0 (sq_nonneg _) h2 (b := 872657 / 1000000) (by norm_num) (k' := 4) rfl
  have h4 := dyadic_sq_le 0 (sq_nonneg _) h3 (b := 761531 / 1000000) (by norm_num) (k' := 8) rfl
  have h5 := dyadic_sq_le 0 (sq_nonneg _) h4 (b := 579930 / 1000000) (by norm_num) (k' := 16) rfl
  have h6 := dyadic_sq_le 1 (sq_nonneg _) h5 (b := 672638 / 1000000) (by norm_num) (k' := 33) rfl
  have h7 := dyadic_sq_le 1 (sq_nonneg _) h6 (b := 904884 / 1000000) (by norm_num) (k' := 67) rfl
  have h8 := dyadic_sq_le 0 (sq_nonneg _) h7 (b := 818816 / 1000000) (by norm_num) (k' := 134) rfl
  exact dyadic_mul_le_inv_two_pow 5 (pow_nonneg hx0 256) (by norm_num)
    ((by ring : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 256) ▸ h8)
    (p_hi := 189 / 5000) (by norm_num) (by norm_num) rfl

/-- **Kopis-768 full-polynomial CBD DFR bound (`≤ 2 ^ (-131)`).** -/
theorem kopis768_cbd_dfr_error_bound :
    (256 : ℝ) * pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤ (2 ^ 131 : ℝ)⁻¹ ∧
    (∀ {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (noise : Ω → Fin 256 → ℤ),
      (∀ k : Fin 256, pmfProb ν (fun ω => kopisNoiseQExceeds xiphos768Params (noise ω k)) ≤
        pmfProb (kopisCoeffSamplePMF xiphos768Params)
          (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω))) →
      pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k)) ≤ (2 ^ 131 : ℝ)⁻¹ ∧
        ν.toOuterMeasure {ω | ∃ k : Fin 256, kopisNoiseQExceeds xiphos768Params (noise ω k)} ≤ ((2 : ℝ≥0∞) ^ 131)⁻¹) :=
  kopis_cbd_dfr_of_single xiphos768Params kopis768_single_coeff_dfr_error_bound.1

/-- **Kopis-1024 single-coefficient DFR bound (`≤ 2 ^ (-167)`).** -/
theorem kopis1024_single_coeff_dfr_error_bound :
    pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤ (2 ^ 167 : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF xiphos1024Params).toOuterMeasure
        {ω | kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)} ≤ ((2 : ℝ≥0∞) ^ 167)⁻¹ := by
  refine kopis_single_coeff_dfr_of_rat xiphos1024Params (r := 9 / 8) (M := 10601 / 10000)
    (by norm_num) prodTermRatMGF_kopis1024_le (by decide) ?_
  rw [kopis1024_innerTerms_eq,
    show xiphos1024Params.q / 4 - 2 ^ xiphos1024Params.shiftQP * 2 ^ (xiphos1024Params.shiftPT - 1) = 1984 from rfl,
    show 2 ^ xiphos1024Params.shiftQP - 1 = 7 from rfl,
    show (2 ^ xiphos1024Params.shiftPT : ℚ) = 16 by norm_num [xiphos1024Params, XiphosParams.shiftPT],
    show 2 ^ xiphos1024Params.shiftQP = 8 from rfl,
    show (2048 : ℕ) = 32 * 64 from rfl, show (1984 : ℕ) = 31 * 64 from rfl, div_pow_mul_eq]
  generalize hxdef : (10601 / 10000 : ℚ) ^ 32 / (9 / 8 : ℚ) ^ 31 = x
  have hx0 : 0 ≤ x := by rw [← hxdef]; positivity
  have h0 : x ≤ (6722 / 10000 : ℚ) / (2 ^ 2 : ℚ) := by
    rw [← hxdef, show ∀ a b : ℚ, a ^ 32 / b ^ 31 = (a ^ 8 / b ^ 8) ^ 3 * (a ^ 8 / b ^ 7) from fun _ _ => by ring]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity)
        (by norm_num : (10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 8 ≤ 62167 / 100000) 3)
      (by norm_num : (10601 / 10000 : ℚ) ^ 8 / (9 / 8 : ℚ) ^ 7 ≤ 34969 / 50000)
      (by positivity) (by positivity)).trans (by norm_num)
  have h1 := dyadic_sq_le 1 hx0 h0 (b := 9038 / 10000) (by norm_num) (k' := 5) rfl
  have h2 := dyadic_sq_le 0 (sq_nonneg _) h1 (b := 8169 / 10000) (by norm_num) (k' := 10) rfl
  have h3 := dyadic_sq_le 0 (sq_nonneg _) h2 (b := 6674 / 10000) (by norm_num) (k' := 20) rfl
  have h4 := dyadic_sq_le 1 (sq_nonneg _) h3 (b := 8909 / 10000) (by norm_num) (k' := 41) rfl
  have h5 := dyadic_sq_le 0 (sq_nonneg _) h4 (b := 7938 / 10000) (by norm_num) (k' := 82) rfl
  have h6 := dyadic_sq_le 0 (sq_nonneg _) h5 (b := 6302 / 10000) (by norm_num) (k' := 164) rfl
  exact dyadic_mul_le_inv_two_pow 3 (pow_nonneg hx0 64) (by norm_num)
    ((by ring : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 64) ▸ h6)
    (p_hi := 131 / 1000) (by norm_num) (by norm_num) rfl

/-- **Kopis-1024 full-polynomial CBD DFR bound (`≤ 2 ^ (-159)`).** -/
theorem kopis1024_cbd_dfr_error_bound :
    (256 : ℝ) * pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤ (2 ^ 159 : ℝ)⁻¹ ∧
    (∀ {Ω : Type*} [Fintype Ω] (ν : PMF Ω) (noise : Ω → Fin 256 → ℤ),
      (∀ k : Fin 256, pmfProb ν (fun ω => kopisNoiseQExceeds xiphos1024Params (noise ω k)) ≤
        pmfProb (kopisCoeffSamplePMF xiphos1024Params)
          (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω))) →
      pmfProb ν (fun ω => ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k)) ≤ (2 ^ 159 : ℝ)⁻¹ ∧
        ν.toOuterMeasure {ω | ∃ k : Fin 256, kopisNoiseQExceeds xiphos1024Params (noise ω k)} ≤ ((2 : ℝ≥0∞) ^ 159)⁻¹) :=
  kopis_cbd_dfr_of_single xiphos1024Params kopis1024_single_coeff_dfr_error_bound.1

/-! ## PKE decryption-failure and capstone bridges -/

/-- **Generic PKE-to-DFR bridge.** -/
theorem kopis_pke_decrypt_fail_prob_le_of_noise_model (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) {ε_coeff : ℝ}
    (hmarg : ∀ k : Fin P.n, pmfProb ν (fun ω =>
      kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤ ε_coeff) :
    ν.toOuterMeasure
        {ω | pkeDecrypt P (secS ω)
          (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ENNReal.ofReal ((P.n : ℝ) * ε_coeff) := by
  have hsub : {ω : Ω | pkeDecrypt P (secS ω)
      (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ⊆
    {ω : Ω | ∃ k : Fin P.n, kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)} :=
    fun ω hfail => by_contra fun hno => hfail (pkeDecrypt_eq_of_not_kopisNoiseQExceeds P _ _ _ m fun k hk => hno ⟨k, hk⟩)
  exact (ν.toOuterMeasure.mono hsub).trans (toOuterMeasure_le_of_pmfProb_le ν _ <|
    (pmfProb_exists_le_sum ν _).trans <|
      (Finset.sum_le_sum fun k _ => hmarg k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))

private theorem kopis_pke_fail_of_single (P : XiphosParams) {k : ℕ} (hn : P.n = 256)
    (hsingle : pmfProb (kopisCoeffSamplePMF P)
      (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤ (2 ^ (k + 8) : ℝ)⁻¹)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (hmarg : ∀ j : Fin 256,
      pmfProb ν (fun ω => kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff (finCongr hn.symm j))) ≤
      pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω))) :
    ν.toOuterMeasure
        {ω | pkeDecrypt P (secS ω)
          (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  have h := kopis_pke_decrypt_fail_prob_le_of_noise_model P ν matA secS secS' m
    (ε_coeff := (2 ^ (k + 8) : ℝ)⁻¹) fun j =>
      (show pmfProb ν (fun ω => kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff j)) ≤
        pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) by
        simpa only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using hmarg (finCongr hn j)).trans hsingle
  rwa [hn, show ((256 : ℕ) : ℝ) * (2 ^ (k + 8) : ℝ)⁻¹ = (2 ^ k : ℝ)⁻¹ by
    rw [pow_add, mul_inv]; norm_num; ring, ofReal_inv_two_pow] at h

/-- **Kopis-768 PKE decryption-failure bridge (`≤ 2 ^ (-131)`).** -/
theorem kopis768_pke_decrypt_fail_prob_le_of_noise_model {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hmarg : ∀ k : Fin 256,
      pmfProb ν (fun ω => kopisNoiseQExceeds xiphos768Params ((pkeNoiseQ xiphos768Params (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤
      pmfProb (kopisCoeffSamplePMF xiphos768Params) (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω))) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos768Params (secS ω)
          (pkeEncryptFromNonce xiphos768Params (pkeKeyGenFromSamples xiphos768Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 131)⁻¹ :=
  kopis_pke_fail_of_single xiphos768Params rfl kopis768_single_coeff_dfr_error_bound.1 ν matA secS secS' m hmarg

/-- **Kopis-1024 PKE decryption-failure bridge (`≤ 2 ^ (-159)`).** -/
theorem kopis1024_pke_decrypt_fail_prob_le_of_noise_model {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hmarg : ∀ k : Fin 256,
      pmfProb ν (fun ω => kopisNoiseQExceeds xiphos1024Params ((pkeNoiseQ xiphos1024Params (matA ω) (secS ω) (secS' ω) m).coeff k)) ≤
      pmfProb (kopisCoeffSamplePMF xiphos1024Params) (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω))) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos1024Params (secS ω)
          (pkeEncryptFromNonce xiphos1024Params (pkeKeyGenFromSamples xiphos1024Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 159)⁻¹ :=
  kopis_pke_fail_of_single xiphos1024Params rfl kopis1024_single_coeff_dfr_error_bound.1 ν matA secS secS' m hmarg

/-- **Generic PKE-to-DFR bridge via `pkeNoiseQ_coeff_eq_dfrLinearForm` and
`KopisDfrIndependenceAssumption` (CF-12).** Rewrites each coefficient of `pkeNoiseQ` to the exact
rounding-residual linear form `dfrLinearForm` before invoking `hInd.hmarg`. -/
theorem kopis_pke_decrypt_fail_prob_le_of_independence (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P)
    (hInd : KopisDfrIndependenceAssumption P ν matA secS secS' m) :
    ν.toOuterMeasure
        {ω | pkeDecrypt P (secS ω)
          (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ENNReal.ofReal ((P.n : ℝ) *
        pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω))) :=
  kopis_pke_decrypt_fail_prob_le_of_noise_model P ν matA secS secS' m fun k => by
    have h := hInd.hmarg k
    have heq : (fun ω => kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)) =
      (fun ω => kopisNoiseQExceeds P
        (dfrLinearForm P
          (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P (matA ω) (secS ω) (secS' ω) idx),
                       pkeNoiseSignSecret P (secS ω) (secS' ω) k idx))
          (roundErrRtVal P (pkeNoiseRtIndex P (matA ω) (secS ω) (secS' ω) m k)))) :=
      funext fun ω => congrArg (kopisNoiseQExceeds P) (pkeNoiseQ_coeff_eq_dfrLinearForm P (matA ω) (secS ω) (secS' ω) m k)
    simpa only [heq] using h

/-- **Kopis-768 PKE decryption-failure bridge (`≤ 2 ^ (-131)`, fixed-message single-key,
conditional on `KopisDfrIndependenceAssumption`).** Does **not** bound `pkeMaxKeyDfr` or the
external `2 ^ (-136)` key-averaged multi-key target used in `Xiphos.Capstones`. -/
theorem kopis768_pke_decrypt_fail_prob_le_of_independence {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hInd : KopisDfrIndependenceAssumption xiphos768Params ν matA secS secS' m) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos768Params (secS ω)
          (pkeEncryptFromNonce xiphos768Params (pkeKeyGenFromSamples xiphos768Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 131)⁻¹ :=
  (kopis_pke_decrypt_fail_prob_le_of_independence xiphos768Params ν matA secS secS' m hInd).trans <|
    (ENNReal.ofReal_le_ofReal (show (xiphos768Params.n : ℝ) *
        pmfProb (kopisCoeffSamplePMF xiphos768Params)
          (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
        (2 ^ 131 : ℝ)⁻¹ from kopis768_cbd_dfr_error_bound.{0}.1)).trans_eq (ofReal_inv_two_pow 131)

/-- **Kopis-1024 PKE decryption-failure bridge (`≤ 2 ^ (-159)`, fixed-message single-key,
conditional on `KopisDfrIndependenceAssumption`).** Does **not** bound `pkeMaxKeyDfr` or the
external `2 ^ (-165)` key-averaged multi-key target used in `Xiphos.Capstones`. -/
theorem kopis1024_pke_decrypt_fail_prob_le_of_independence {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hInd : KopisDfrIndependenceAssumption xiphos1024Params ν matA secS secS' m) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos1024Params (secS ω)
          (pkeEncryptFromNonce xiphos1024Params (pkeKeyGenFromSamples xiphos1024Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 159)⁻¹ :=
  (kopis_pke_decrypt_fail_prob_le_of_independence xiphos1024Params ν matA secS secS' m hInd).trans <|
    (ENNReal.ofReal_le_ofReal (show (xiphos1024Params.n : ℝ) *
        pmfProb (kopisCoeffSamplePMF xiphos1024Params)
          (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
        (2 ^ 159 : ℝ)⁻¹ from kopis1024_cbd_dfr_error_bound.{0}.1)).trans_eq (ofReal_inv_two_pow 159)

/-- **Finite union bound over `M` keys for a fixed message `m`.**
If each diversified key `j : Fin M` satisfies the single-key fixed-message bound `≤ δ_single`
under `ν`, then the probability that **at least one** of the `M` keys fails on `m` is at most
`M * δ_single`.

**Scope note:** This does **not** bound `pkeMaxKeyDfr` (which puts `⨆ j : Fin M, ⨆ m : Msg`
inside the expectation over `(s, rho)`). -/
theorem kopis_pke_union_bound_over_keys_fixed_msg (P : XiphosParams) (M : ℕ)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Fin M → Ω → MatR (ZMod P.q) P.n P.ℓ)
    (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) {δ_single : ℝ≥0∞}
    (hsingle : ∀ j : Fin M,
      ν.toOuterMeasure {ω | pkeDecrypt P (secS ω)
        (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA j ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      δ_single) :
    ν.toOuterMeasure {ω | ∃ j : Fin M, pkeDecrypt P (secS ω)
      (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA j ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      (M : ℝ≥0∞) * δ_single := by
  have hset : {ω | ∃ j : Fin M, pkeDecrypt P (secS ω)
      (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA j ω) (secS ω)) m (secS' ω)) ≠ m} =
      ⋃ j : Fin M, {ω | pkeDecrypt P (secS ω)
        (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA j ω) (secS ω)) m (secS' ω)) ≠ m} := by
    ext ω; simp
  rw [hset]
  exact (MeasureTheory.measure_iUnion_le _).trans <| by
    rw [tsum_fintype]
    exact (Finset.sum_le_sum fun j _ => hsingle j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

/-- **Kopis-768 fixed-message union bound over `M = 10 ^ 6` keys (`≤ 2 ^ (-111)`).**
Loses `log₂(10 ^ 6) ≈ 20` bits compared to single-key `2 ^ (-131)` and requires
`KopisDfrIndependenceAssumption` on each key `j`. Does **not** bound `pkeMaxKeyDfr` or `2 ^ (-136)`. -/
theorem kopis768_pke_multi_key_fixed_msg_union_bound {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Fin (10 ^ 6) → Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hInd : ∀ j : Fin (10 ^ 6), KopisDfrIndependenceAssumption xiphos768Params ν (matA j) secS secS' m) :
    ν.toOuterMeasure {ω | ∃ j : Fin (10 ^ 6), pkeDecrypt xiphos768Params (secS ω)
      (pkeEncryptFromNonce xiphos768Params
        (pkeKeyGenFromSamples xiphos768Params (matA j ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 111)⁻¹ := by
  refine (kopis_pke_union_bound_over_keys_fixed_msg xiphos768Params (10 ^ 6) ν matA secS secS' m
    fun j => kopis768_pke_decrypt_fail_prob_le_of_independence ν (matA j) secS secS' m (hInd j)).trans ?_
  have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ 20) := by exact_mod_cast (by norm_num : 10 ^ 6 ≤ 2 ^ 20)
  calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 131)⁻¹
      ≤ ((2 : ℝ≥0∞) ^ 20) * ((2 : ℝ≥0∞) ^ 131)⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 111)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 131 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 111 by rw [← pow_add],
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]

/-- **Kopis-1024 fixed-message union bound over `M = 10 ^ 6` keys (`≤ 2 ^ (-139)`).**
Loses `log₂(10 ^ 6) ≈ 20` bits compared to single-key `2 ^ (-159)` and requires
`KopisDfrIndependenceAssumption` on each key `j`. Does **not** bound `pkeMaxKeyDfr` or `2 ^ (-165)`. -/
theorem kopis1024_pke_multi_key_fixed_msg_union_bound {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Fin (10 ^ 6) → Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hInd : ∀ j : Fin (10 ^ 6), KopisDfrIndependenceAssumption xiphos1024Params ν (matA j) secS secS' m) :
    ν.toOuterMeasure {ω | ∃ j : Fin (10 ^ 6), pkeDecrypt xiphos1024Params (secS ω)
      (pkeEncryptFromNonce xiphos1024Params
        (pkeKeyGenFromSamples xiphos1024Params (matA j ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 139)⁻¹ := by
  refine (kopis_pke_union_bound_over_keys_fixed_msg xiphos1024Params (10 ^ 6) ν matA secS secS' m
    fun j => kopis1024_pke_decrypt_fail_prob_le_of_independence ν (matA j) secS secS' m (hInd j)).trans ?_
  have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ 20) := by exact_mod_cast (by norm_num : 10 ^ 6 ≤ 2 ^ 20)
  calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹
      ≤ ((2 : ℝ≥0∞) ^ 20) * ((2 : ℝ≥0∞) ^ 159)⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 139)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 159 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 139 by rw [← pow_add],
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]

/-- Exact numerator matching `Xiphos.Security.unifiedRomTailNum` (kept local to avoid importing
`UnifiedROM.lean`). -/
def unifiedRomTailNumLocal (qH qD M : ℕ) : ℕ :=
  76 * qH + 56 * qD + 16 * qD * (3 * qH + qD + M) + 18 * qD * (qH + qD) +
    20 * ((1 + qH + qD) * (qH + qD) / 2) + 44 * (M * (M - 1) / 2)

private theorem ennreal_chernoff_unified_rom_sum_le {qH num dfrExp outExp : ℕ}
    (hdfr : 2 * (1 + 8 * qH) * 2 ^ (outExp + 1) ≤ 2 ^ dfrExp)
    (hrom : num * 2 ^ (outExp + 1) ≤ 2 ^ 256) :
    2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
        (num : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤ ((2 : ℝ≥0∞) ^ outExp)⁻¹ := by
  have hdiv : ∀ {a m k : ℕ}, a * 2 ^ k ≤ 2 ^ m → (a : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ m) ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ :=
    fun {a m k} h => by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
      calc (a : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ k)⁻¹ * ((a : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k) := by
            rw [mul_comm (a : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
        _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ * ((2 : ℝ≥0∞) ^ m) := by gcongr; exact_mod_cast h
  have ht1 : 2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (outExp + 1))⁻¹ := by
    simpa only [div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat] using hdiv hdfr
  exact (add_le_add ht1 (hdiv hrom)).trans_eq <| by
    rw [pow_succ, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
      ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- **Kopis-768 unified classical-ROM arithmetic check at single-key Chernoff DFR `2 ^ (-131)`**
(`2 ^ (-77)` at `(2^48, 2^32, 10^6)`, `2 ^ (-61)` at `(2^64, 2^40, 10^6)`).
Uses the current Wave 9 unified classical-ROM formula (`2 * (1 + 8 * qH) * δ + unifiedRomTailNum / 2^256`),
replacing the stale Wave 1 `2 * qH * δ` expression.

**Honesty note:** Pure arithmetic evaluation assuming a hypothetical `δ = 2 ^ (-131)`. Lean does
**not** prove `𝔼[pkeMaxKeyDfr] ≤ 2 ^ (-131)` (nor `2 ^ (-136)`). -/
theorem kopis768_chernoff_dfr_rom_bridge_error_bound :
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 131)⁻¹ +
        (unifiedRomTailNumLocal (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 77)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 131)⁻¹ +
        (unifiedRomTailNumLocal (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 61)⁻¹) :=
  ⟨ennreal_chernoff_unified_rom_sum_le (by norm_num) (by norm_num [unifiedRomTailNumLocal]),
   ennreal_chernoff_unified_rom_sum_le (by norm_num) (by norm_num [unifiedRomTailNumLocal])⟩

/-- **Kopis-1024 unified classical-ROM arithmetic check at single-key Chernoff DFR `2 ^ (-159)`**
(`2 ^ (-105)` at `(2^48, 2^32, 10^6)`, `2 ^ (-89)` at `(2^64, 2^40, 10^6)`).
Uses the current Wave 9 unified classical-ROM formula (`2 * (1 + 8 * qH) * δ + unifiedRomTailNum / 2^256`),
replacing the stale Wave 1 `2 * qH * δ` expression.

**Honesty note:** Pure arithmetic evaluation assuming a hypothetical `δ = 2 ^ (-159)`. Lean does
**not** prove `𝔼[pkeMaxKeyDfr] ≤ 2 ^ (-159)` (nor `2 ^ (-165)`). -/
theorem kopis1024_chernoff_dfr_rom_bridge_error_bound :
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ +
        (unifiedRomTailNumLocal (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 105)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 159)⁻¹ +
        (unifiedRomTailNumLocal (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 89)⁻¹) :=
  ⟨ennreal_chernoff_unified_rom_sum_le (by norm_num) (by norm_num [unifiedRomTailNumLocal]),
   ennreal_chernoff_unified_rom_sum_le (by norm_num) (by norm_num [unifiedRomTailNumLocal])⟩

/-- **Kopis-768 naive-QROM HHK17 formula evaluation at single-key Chernoff DFR `2 ^ (-131)`**
(`2 ^ (-32)` / `1`). Pure arithmetic identity; does not prove multi-key `pkeMaxKeyDfr`. -/
theorem kopis768_chernoff_dfr_qrom_cliff_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 131 : ℝ)⁻¹ = (2 ^ 32 : ℝ)⁻¹ ∧ 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 131 : ℝ)⁻¹ = 1 :=
  ⟨by norm_num, by norm_num⟩

/-- **Kopis-1024 naive-QROM HHK17 formula evaluation at single-key Chernoff DFR `2 ^ (-159)`**
(`2 ^ (-60)` / `2 ^ (-28)`). Pure arithmetic identity; does not prove multi-key `pkeMaxKeyDfr`. -/
theorem kopis1024_chernoff_dfr_qrom_cliff_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 159 : ℝ)⁻¹ = (2 ^ 60 : ℝ)⁻¹ ∧ 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 159 : ℝ)⁻¹ = (2 ^ 28 : ℝ)⁻¹ :=
  ⟨by norm_num, by norm_num⟩

end Xiphos.Kopis
