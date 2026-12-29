module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Xiphos.Oracle.Random

@[expose] public section

/-!
# Subset-masked resampling triangle inequalities

Provides `ℝ≥0∞` and `ℝ` triangle inequalities that split a sum, series, or `PMF` expectation on a
good predicate `p`: differences are retained only where `p` holds, and the complement `¬ p` is
charged `max` (or `1` on `[0, 1]`-bounded integrands). Uses the symmetric truncated difference
`ennAbsDiff a b := max (a - b) (b - a)` on `ℝ≥0∞`.

## Main results

* `absDiff_sum_ite_triangle_le`, `absDiff_tsum_ite_triangle_le`, and `absDiff_sum_ite_mask_le`
  for `ℝ≥0∞` sums and series under `ennAbsDiff`.
* `pmf_absDiff_ite_triangle_le` and `pmf_absDiff_ite_mask_le` for `[0, 1]`-bounded `PMF`
  expectations, plus `pmf_bind_absDiff_ite_triangle_le` for `PMF Bool` outputs.
* `abs_pmf_tsum_sub_le`, `abs_pmf_tsum_sub_ite_triangle_le`, and `abs_pmf_tsum_sub_ite_mask_le`
  for real-valued `[0, 1]`-bounded `PMF` expectations, with good-coin wrappers
  `abs_pmf_tsum_sub_of_good_le`, `abs_pmf_tsum_sub_mask_of_good_le`, and
  `abs_pmf_tsum_sub_of_goodCoins_le`.
* `abs_pmf_resample_coord_le` and `absDiff_resample_coord_le` for resampling one coordinate of a
  product table distribution while masking on a good subset.
* `resampling_fin2_tight_example`: non-vacuity sanity check showing equality on `Fin 2`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle
open scoped BigOperators ENNReal

/-! ## `ℝ≥0∞` symmetric difference and subset-masked triangle inequalities -/

/-- Symmetric truncated difference `max (a - b) (b - a)` on `ℝ≥0∞`. For finite `a, b` it equals
`ENNReal.ofReal |a.toReal - b.toReal|`. -/
noncomputable def ennAbsDiff (a b : ℝ≥0∞) : ℝ≥0∞ :=
  max (a - b) (b - a)

/-- `ennAbsDiff` of an element with itself is `0`. -/
@[simp] theorem ennAbsDiff_self (a : ℝ≥0∞) : ennAbsDiff a a = 0 := by
  simp [ennAbsDiff]

/-- `ennAbsDiff` is symmetric. -/
theorem ennAbsDiff_symm (a b : ℝ≥0∞) : ennAbsDiff a b = ennAbsDiff b a := by
  simp [ennAbsDiff, max_comm]

/-- `ennAbsDiff a b` is bounded above by `max a b`. -/
theorem ennAbsDiff_le_max (a b : ℝ≥0∞) : ennAbsDiff a b ≤ max a b :=
  max_le (tsub_le_self.trans (le_max_left a b)) (tsub_le_self.trans (le_max_right a b))

/-- `ennAbsDiff a 0` equals `a`. -/
@[simp] theorem ennAbsDiff_zero_right (a : ℝ≥0∞) : ennAbsDiff a 0 = a := by
  simp [ennAbsDiff]

/-- `ennAbsDiff 0 b` equals `b`. -/
@[simp] theorem ennAbsDiff_zero_left (b : ℝ≥0∞) : ennAbsDiff 0 b = b := by
  simp [ennAbsDiff]

/-- `ennAbsDiff` is bounded by `1` when both arguments are at most `1`. -/
theorem ennAbsDiff_le_one {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) : ennAbsDiff a b ≤ 1 :=
  (ennAbsDiff_le_max a b).trans (max_le ha hb)

/-- On finite `ℝ≥0∞` values, `ennAbsDiff` agrees with `ENNReal.ofReal |a.toReal - b.toReal|`. -/
theorem ennAbsDiff_eq_ofReal_abs {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ennAbsDiff a b = ENNReal.ofReal |a.toReal - b.toReal| := by
  rcases le_total a b with h | h
  · rw [ennAbsDiff, tsub_eq_zero_of_le h, max_eq_right (zero_le (α := ℝ≥0∞)),
      ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hb tsub_le_self),
      ENNReal.toReal_sub_of_le h hb, abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono hb h)),
      neg_sub]
  · rw [ennAbsDiff, tsub_eq_zero_of_le h, max_eq_left (zero_le (α := ℝ≥0∞)),
      ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ha tsub_le_self),
      ENNReal.toReal_sub_of_le h ha, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono ha h))]

/-- Scalar multiplication by a finite scalar pulls out of `ennAbsDiff`. -/
theorem ennAbsDiff_mul_left {c : ℝ≥0∞} (hc : c ≠ ∞) (a b : ℝ≥0∞) :
    ennAbsDiff (c * a) (c * b) = c * ennAbsDiff a b := by
  unfold ennAbsDiff
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le h, max_eq_right (zero_le (α := ℝ≥0∞)),
      tsub_eq_zero_of_le (mul_le_mul_right h c), max_eq_right (zero_le (α := ℝ≥0∞)),
      ENNReal.mul_sub (fun _ _ => hc)]
  · rw [tsub_eq_zero_of_le h, max_eq_left (zero_le (α := ℝ≥0∞)),
      tsub_eq_zero_of_le (mul_le_mul_right h c), max_eq_left (zero_le (α := ℝ≥0∞)),
      ENNReal.mul_sub (fun _ _ => hc)]

/-- Truncated subtraction is subadditive over finite sums in `ℝ≥0∞`. -/
theorem sum_tsub_sum_le {α : Type*} (s : Finset α) (f g : α → ℝ≥0∞) :
    (∑ x ∈ s, f x) - (∑ x ∈ s, g x) ≤ ∑ x ∈ s, (f x - g x) := by
  rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => le_tsub_add

/-- Truncated subtraction is subadditive over arbitrary `tsum`s in `ℝ≥0∞`. -/
theorem tsum_tsub_tsum_le {α : Type*} (f g : α → ℝ≥0∞) :
    (∑' x, f x) - (∑' x, g x) ≤ ∑' x, (f x - g x) := by
  rw [tsub_le_iff_right, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => le_tsub_add

/-- Subadditivity of `ennAbsDiff` over finite sums. -/
theorem absDiff_sum_le {α : Type*} (s : Finset α) (f g : α → ℝ≥0∞) :
    ennAbsDiff (∑ x ∈ s, f x) (∑ x ∈ s, g x) ≤ ∑ x ∈ s, ennAbsDiff (f x) (g x) :=
  max_le
    ((sum_tsub_sum_le s f g).trans (Finset.sum_le_sum fun _ _ => le_max_left _ _))
    ((sum_tsub_sum_le s g f).trans (Finset.sum_le_sum fun _ _ => le_max_right _ _))

/-- Subadditivity of `ennAbsDiff` over arbitrary `tsum`s. -/
theorem absDiff_tsum_le {α : Type*} (f g : α → ℝ≥0∞) :
    ennAbsDiff (∑' x, f x) (∑' x, g x) ≤ ∑' x, ennAbsDiff (f x) (g x) :=
  max_le
    ((tsum_tsub_tsum_le f g).trans (ENNReal.tsum_le_tsum fun _ => le_max_left _ _))
    ((tsum_tsub_tsum_le g f).trans (ENNReal.tsum_le_tsum fun _ => le_max_right _ _))

/-- **Subset-masked `ℝ≥0∞` resampling triangle inequality (finite sums).** Splitting `s` on a
predicate `p` keeps `ennAbsDiff (f x) (g x)` on `p x` and charges `max (f x) (g x)` on `¬ p x`. -/
theorem absDiff_sum_ite_triangle_le {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f g : α → ℝ≥0∞) :
    ennAbsDiff (∑ x ∈ s, f x) (∑ x ∈ s, g x) ≤
      (∑ x ∈ s, if p x then ennAbsDiff (f x) (g x) else 0) +
        (∑ x ∈ s, if ¬ p x then max (f x) (g x) else 0) := by
  refine (absDiff_sum_le s f g).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : p x
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_left hx, zero_add]; exact ennAbsDiff_le_max (f x) (g x)

/-- **Subset-masked `ℝ≥0∞` resampling triangle inequality (series).** Splitting on `p` keeps
`ennAbsDiff (f x) (g x)` on `p x` and charges `max (f x) (g x)` on `¬ p x`, with no summability
side-conditions. -/
theorem absDiff_tsum_ite_triangle_le {α : Type*} (p : α → Prop) [DecidablePred p]
    (f g : α → ℝ≥0∞) :
    ennAbsDiff (∑' x, f x) (∑' x, g x) ≤
      (∑' x, if p x then ennAbsDiff (f x) (g x) else 0) +
        (∑' x, if ¬ p x then max (f x) (g x) else 0) := by
  refine (absDiff_tsum_le f g).trans ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : p x
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_left hx, zero_add]; exact ennAbsDiff_le_max (f x) (g x)

/-- Masked-target `ℝ≥0∞` triangle inequality (finite sums). Comparing `∑ f` against
`∑ if p then g else 0` keeps `ennAbsDiff (f x) (g x)` on `p x` and charges `f x` on `¬ p x`. -/
theorem absDiff_sum_ite_mask_le {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f g : α → ℝ≥0∞) :
    ennAbsDiff (∑ x ∈ s, f x) (∑ x ∈ s, if p x then g x else 0) ≤
      (∑ x ∈ s, if p x then ennAbsDiff (f x) (g x) else 0) +
        (∑ x ∈ s, if ¬ p x then f x else 0) := by
  refine (absDiff_sum_le s f (fun x => if p x then g x else 0)).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : p x <;> simp [hx]

/-- Masked-target `ℝ≥0∞` triangle inequality (series). Comparing `∑' f` against
`∑' if p then g else 0` keeps `ennAbsDiff (f x) (g x)` on `p x` and charges `f x` on `¬ p x`. -/
theorem absDiff_tsum_ite_mask_le {α : Type*} (p : α → Prop) [DecidablePred p]
    (f g : α → ℝ≥0∞) :
    ennAbsDiff (∑' x, f x) (∑' x, if p x then g x else 0) ≤
      (∑' x, if p x then ennAbsDiff (f x) (g x) else 0) +
        (∑' x, if ¬ p x then f x else 0) := by
  refine (absDiff_tsum_le f (fun x => if p x then g x else 0)).trans ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : p x <;> simp [hx]

/-! ## `PMF` subset-masked resampling inequalities (`ℝ≥0∞`) -/

/-- **Subset-masked `PMF` expectation bound (`ℝ≥0∞`).** For `[0, 1]`-valued `F` and `G`, the gap
between their expectations under `μ` is bounded by the `p`-masked difference expectation plus
`μ.toOuterMeasure {x | ¬ p x}`. -/
theorem pmf_absDiff_ite_triangle_le {α : Type*} (μ : PMF α) (p : α → Prop) [DecidablePred p]
    (F G : α → ℝ≥0∞) (hF : ∀ x, F x ≤ 1) (hG : ∀ x, G x ≤ 1) :
    ennAbsDiff (∑' x, μ x * F x) (∑' x, μ x * G x) ≤
      (∑' x, μ x * if p x then ennAbsDiff (F x) (G x) else 0) +
        μ.toOuterMeasure {x | ¬ p x} := by
  refine (absDiff_tsum_ite_triangle_le p (fun x => μ x * F x) (fun x => μ x * G x)).trans ?_
  refine add_le_add ?_ ?_
  · refine le_of_eq (tsum_congr fun x => ?_)
    by_cases hx : p x <;> simp [hx, ennAbsDiff_mul_left (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ x))]
  · rw [PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : p x
    · simp [hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Set.indicator_of_mem]
      exact max_le (mul_le_of_le_one_right' (hF x)) (mul_le_of_le_one_right' (hG x))

/-- Masked-target `PMF` expectation bound (`ℝ≥0∞`). Compares `𝔼[F]` with
`𝔼[if p then G else 0]`, charging `1` only where `¬ p x`. -/
theorem pmf_absDiff_ite_mask_le {α : Type*} (μ : PMF α) (p : α → Prop) [DecidablePred p]
    (F G : α → ℝ≥0∞) (hF : ∀ x, F x ≤ 1) :
    ennAbsDiff (∑' x, μ x * F x) (∑' x, μ x * if p x then G x else 0) ≤
      (∑' x, μ x * if p x then ennAbsDiff (F x) (G x) else 0) +
        μ.toOuterMeasure {x | ¬ p x} := by
  have hrew : (∑' x, μ x * if p x then G x else 0) = ∑' x, if p x then μ x * G x else 0 :=
    tsum_congr fun x => by by_cases hx : p x <;> simp [hx]
  rw [hrew]
  refine (absDiff_tsum_ite_mask_le p (fun x => μ x * F x) (fun x => μ x * G x)).trans ?_
  refine add_le_add ?_ ?_
  · refine le_of_eq (tsum_congr fun x => ?_)
    by_cases hx : p x <;> simp [hx, ennAbsDiff_mul_left (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ x))]
  · rw [PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : p x
    · simp [hx]
    · simp only [hx, not_false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Set.indicator_of_mem]
      exact mul_le_of_le_one_right' (hF x)

/-- `PMF Bool` subset-masked bind bound. Applies `pmf_absDiff_ite_triangle_le` to the `true`
mass of `μ.bind f` and `μ.bind g`. -/
theorem pmf_bind_absDiff_ite_triangle_le {α : Type*} (μ : PMF α) (p : α → Prop) [DecidablePred p]
    (f g : α → PMF Bool) :
    ennAbsDiff ((μ.bind f) true) ((μ.bind g) true) ≤
      (∑' x, μ x * if p x then ennAbsDiff (f x true) (g x true) else 0) +
        μ.toOuterMeasure {x | ¬ p x} := by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact pmf_absDiff_ite_triangle_le μ p (fun x => f x true) (fun x => g x true)
    (fun x => PMF.coe_le_one (f x) true) (fun x => PMF.coe_le_one (g x) true)

/-! ## Real-valued subset-masked resampling inequalities -/

/-- Absolute difference of expectations under `μ` is bounded by the expectation of `|F - G|`
when `F` and `G` take values in `[0, 1]`. -/
theorem abs_pmf_tsum_sub_le {α : Type*} (μ : PMF α) (F G : α → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) :
    |(∑' x, (μ x).toReal * F x) - (∑' x, (μ x).toReal * G x)| ≤
      ∑' x, (μ x).toReal * |F x - G x| := by
  have hμ_sum : Summable (fun x => (μ x).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hsF : Summable (fun x => (μ x).toReal * F x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hF x).1)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF x).2) hμ_sum
  have hsG : Summable (fun x => (μ x).toReal * G x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hG x).1)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hG x).2) hμ_sum
  have hsD : Summable (fun x => (μ x).toReal * |F x - G x|) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (abs_le.mpr ⟨by linarith [(hF x).1, (hG x).2], by linarith [(hF x).2, (hG x).1]⟩)) hμ_sum
  rw [← hsF.tsum_sub hsG]
  have hrew : (fun x => (μ x).toReal * F x - (μ x).toReal * G x) =
      fun x => (μ x).toReal * (F x - G x) := funext fun x => (mul_sub ..).symm
  rw [hrew]
  refine (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hsD

/-- **Real-valued subset-masked resampling triangle inequality.** For `[0, 1]`-valued `F` and `G`,
the expectation gap under `μ` splits into the `p`-masked difference expectation plus the
probability of `¬ p`. -/
theorem abs_pmf_tsum_sub_ite_triangle_le {α : Type*} (μ : PMF α) (p : α → Prop) [DecidablePred p]
    (F G : α → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) :
    |(∑' x, (μ x).toReal * F x) - (∑' x, (μ x).toReal * G x)| ≤
      (∑' x, (μ x).toReal * if p x then |F x - G x| else 0) +
        (μ.toOuterMeasure {x | ¬ p x}).toReal := by
  have hμ_sum : Summable (fun x => (μ x).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hdiff_le : ∀ x, |F x - G x| ≤ 1 := fun x =>
    abs_le.mpr ⟨by linarith [(hF x).1, (hG x).2], by linarith [(hF x).2, (hG x).1]⟩
  have hsD : Summable (fun x => (μ x).toReal * |F x - G x|) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hdiff_le x)) hμ_sum
  have hsP : Summable (fun x => (μ x).toReal * if p x then |F x - G x| else 0) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by split_ifs <;> [exact hdiff_le x; exact zero_le_one])) hμ_sum
  have hsBad : Summable (fun x => (μ x).toReal * if ¬ p x then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hμ_sum
  have hbad_eq : (∑' x, (μ x).toReal * if ¬ p x then (1 : ℝ) else 0) =
      (μ.toOuterMeasure {x | ¬ p x}).toReal := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun x => by
      by_cases hx : p x <;> simp [hx, ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ x)]]
    exact tsum_congr fun x => by by_cases hx : p x <;> simp [hx]
  refine (abs_pmf_tsum_sub_le μ F G hF hG).trans ?_
  rw [← hbad_eq, ← hsP.tsum_add hsBad]
  refine hsD.tsum_le_tsum (fun x => ?_) (hsP.add hsBad)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hx : p x
  · simp [hx]
  · simp [hx, hdiff_le x]

/-- Real-valued masked-target triangle inequality. Compares `𝔼[F]` with `𝔼[if p then G else 0]`,
suited to collision-free or good-coin truncations such as `pkHashNoColl` in `LiveCapstone.lean`. -/
theorem abs_pmf_tsum_sub_ite_mask_le {α : Type*} (μ : PMF α) (p : α → Prop) [DecidablePred p]
    (F G : α → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) :
    |(∑' x, (μ x).toReal * F x) - (∑' x, (μ x).toReal * if p x then G x else 0)| ≤
      (∑' x, (μ x).toReal * if p x then |F x - G x| else 0) +
        (μ.toOuterMeasure {x | ¬ p x}).toReal := by
  have hG' : ∀ x, 0 ≤ (if p x then G x else 0) ∧ (if p x then G x else 0) ≤ 1 :=
    fun x => by split_ifs <;> [exact hG x; exact ⟨le_rfl, zero_le_one⟩]
  refine (abs_pmf_tsum_sub_ite_triangle_le μ p F (fun x => if p x then G x else 0) hF hG').trans_eq ?_
  congr 1; exact tsum_congr fun x => by by_cases hx : p x <;> simp [hx]

/-- Uniform-good-subset specialization. If `|F x - G x| ≤ δ` whenever `good x` holds, then the
expectation gap under `μ` is at most `δ + Pr_{μ}[¬ good]`. -/
theorem abs_pmf_tsum_sub_of_good_le {α : Type*} (μ : PMF α) (good : α → Prop) [DecidablePred good]
    (F G : α → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hgood : ∀ x, good x → |F x - G x| ≤ δ) :
    |(∑' x, (μ x).toReal * F x) - (∑' x, (μ x).toReal * G x)| ≤
      δ + (μ.toOuterMeasure {x | ¬ good x}).toReal := by
  have hμ_sum : Summable (fun x => (μ x).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hμ_one : ∑' x, (μ x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun x =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ x), μ.tsum_coe, ENNReal.toReal_one]
  have hsP : Summable (fun x => (μ x).toReal * if good x then |F x - G x| else 0) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by split_ifs with hx <;> [exact abs_le.mpr ⟨by linarith [(hF x).1, (hG x).2],
          by linarith [(hF x).2, (hG x).1]⟩; exact zero_le_one])) hμ_sum
  refine (abs_pmf_tsum_sub_ite_triangle_le μ good F G hF hG).trans (add_le_add_left ?_ _)
  calc ∑' x, (μ x).toReal * (if good x then |F x - G x| else 0)
      ≤ ∑' x, (μ x).toReal * δ := hsP.tsum_le_tsum (fun x =>
          mul_le_mul_of_nonneg_left (by split_ifs with hx <;> [exact hgood x hx; exact hδ])
            ENNReal.toReal_nonneg) (hμ_sum.mul_right δ)
    _ = (∑' x, (μ x).toReal) * δ := tsum_mul_right
    _ = δ := by rw [hμ_one, one_mul]

/-- Masked-target uniform-good-subset specialization. Compares `𝔼[F]` with
`𝔼[if good then G else 0]`, charging `δ` on `good` and `Pr_{μ}[¬ good]` on the complement. -/
theorem abs_pmf_tsum_sub_mask_of_good_le {α : Type*} (μ : PMF α) (good : α → Prop)
    [DecidablePred good] (F G : α → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hgood : ∀ x, good x → |F x - G x| ≤ δ) :
    |(∑' x, (μ x).toReal * F x) - (∑' x, (μ x).toReal * if good x then G x else 0)| ≤
      δ + (μ.toOuterMeasure {x | ¬ good x}).toReal := by
  have hG' : ∀ x, 0 ≤ (if good x then G x else 0) ∧ (if good x then G x else 0) ≤ 1 :=
    fun x => by split_ifs <;> [exact hG x; exact ⟨le_rfl, zero_le_one⟩]
  exact abs_pmf_tsum_sub_of_good_le μ good F (fun x => if good x then G x else 0) hδ hF hG'
    fun x hx => by simpa [hx] using hgood x hx

/-- **`CoinGood` product-distribution specialization.** Splits a joint expectation over
`(ω, r) ← μΩ.bind (fun ω => (μR ω).map (ω, ·))` on `coinGood ω r`, charging `δ` on good coins and
the `μΩ`-averaged probability of bad coins. -/
theorem abs_pmf_tsum_sub_of_goodCoins_le {Ω R : Type*} (μΩ : PMF Ω) (μR : Ω → PMF R)
    (coinGood : Ω → R → Prop) [∀ ω, DecidablePred (coinGood ω)]
    (F G : Ω → R → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hF : ∀ ω r, 0 ≤ F ω r ∧ F ω r ≤ 1) (hG : ∀ ω r, 0 ≤ G ω r ∧ G ω r ≤ 1)
    (hgood : ∀ ω r, coinGood ω r → |F ω r - G ω r| ≤ δ) :
    |(∑' ω, (μΩ ω).toReal * ∑' r, (μR ω r).toReal * F ω r) -
      (∑' ω, (μΩ ω).toReal * ∑' r, (μR ω r).toReal * G ω r)| ≤
      δ + ∑' ω, (μΩ ω).toReal * ((μR ω).toOuterMeasure {r | ¬ coinGood ω r}).toReal := by
  have hμΩ_sum : Summable (fun ω => (μΩ ω).toReal) :=
    ENNReal.summable_toReal (by rw [μΩ.tsum_coe]; exact ENNReal.one_ne_top)
  have hμΩ_one : ∑' ω, (μΩ ω).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun ω =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μΩ ω), μΩ.tsum_coe, ENNReal.toReal_one]
  have havg_bounds : ∀ (H : Ω → R → ℝ), (∀ ω r, 0 ≤ H ω r ∧ H ω r ≤ 1) →
      ∀ ω, 0 ≤ (∑' r, (μR ω r).toReal * H ω r) ∧ (∑' r, (μR ω r).toReal * H ω r) ≤ 1 := by
    intro H hH ω
    have hμR_sum : Summable (fun r => (μR ω r).toReal) :=
      ENNReal.summable_toReal (by rw [(μR ω).tsum_coe]; exact ENNReal.one_ne_top)
    have hμR_one : ∑' r, (μR ω r).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun r =>
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (μR ω) r),
        (μR ω).tsum_coe, ENNReal.toReal_one]
    have hsH : Summable (fun r => (μR ω r).toReal * H ω r) :=
      Summable.of_nonneg_of_le (fun r => mul_nonneg ENNReal.toReal_nonneg (hH ω r).1)
        (fun r => mul_le_of_le_one_right ENNReal.toReal_nonneg (hH ω r).2) hμR_sum
    exact ⟨tsum_nonneg fun r => mul_nonneg ENNReal.toReal_nonneg (hH ω r).1,
      (hsH.tsum_le_tsum (fun r => mul_le_of_le_one_right ENNReal.toReal_nonneg (hH ω r).2)
        hμR_sum).trans_eq hμR_one⟩
  have hs_bad : Summable (fun ω =>
      (μΩ ω).toReal * ((μR ω).toOuterMeasure {r | ¬ coinGood ω r}).toReal) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun ω => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        have hle1 : (μR ω).toOuterMeasure {r | ¬ coinGood ω r} ≤ 1 :=
          (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1)) hμΩ_sum
  have hs_diff : Summable (fun ω =>
      (μΩ ω).toReal * |(∑' r, (μR ω r).toReal * F ω r) - (∑' r, (μR ω r).toReal * G ω r)|) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
      (fun ω => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        have ⟨h0F, h1F⟩ := havg_bounds F hF ω
        have ⟨h0G, h1G⟩ := havg_bounds G hG ω
        exact abs_le.mpr ⟨by linarith, by linarith⟩)) hμΩ_sum
  have hs_rhs : Summable (fun ω =>
      (μΩ ω).toReal * (δ + ((μR ω).toOuterMeasure {r | ¬ coinGood ω r}).toReal)) := by
    simpa only [mul_add] using (hμΩ_sum.mul_right δ).add hs_bad
  refine (abs_pmf_tsum_sub_le μΩ
    (fun ω => ∑' r, (μR ω r).toReal * F ω r) (fun ω => ∑' r, (μR ω r).toReal * G ω r)
    (havg_bounds F hF) (havg_bounds G hG)).trans ?_
  calc ∑' ω, (μΩ ω).toReal *
          |(∑' r, (μR ω r).toReal * F ω r) - (∑' r, (μR ω r).toReal * G ω r)|
      ≤ ∑' ω, (μΩ ω).toReal * (δ + ((μR ω).toOuterMeasure {r | ¬ coinGood ω r}).toReal) :=
        hs_diff.tsum_le_tsum (fun ω => mul_le_mul_of_nonneg_left
          (abs_pmf_tsum_sub_of_good_le (μR ω) (coinGood ω) (F ω) (G ω) hδ (hF ω) (hG ω) (hgood ω))
          ENNReal.toReal_nonneg) hs_rhs
    _ = (∑' ω, (μΩ ω).toReal * δ) +
          ∑' ω, (μΩ ω).toReal * ((μR ω).toOuterMeasure {r | ¬ coinGood ω r}).toReal := by
        simp_rw [mul_add]; exact (hμΩ_sum.mul_right δ).tsum_add hs_bad
    _ = δ + ∑' ω, (μΩ ω).toReal * ((μR ω).toOuterMeasure {r | ¬ coinGood ω r}).toReal := by
        rw [tsum_mul_right, hμΩ_one, one_mul]

/-! ## Single-coordinate product-table resampling -/

/-- **Subset-masked single-coordinate resampling (`ℝ≥0∞`).** Given a base distribution `base` over
tables `ι → β`, resampling coordinate `k` from `draw₁` instead of `draw₂` changes the expectation
of a `[0, 1]`-valued `F` by at most the `p`-masked resampling gap plus
`base.toOuterMeasure {t | ¬ p t}`, the probability that `p` fails on the pre-update table drawn from
`base`. -/
theorem absDiff_resample_coord_le {ι β : Type*} [DecidableEq ι]
    (base : PMF (ι → β)) (k : ι) (draw₁ draw₂ : PMF β)
    (p : (ι → β) → Prop) [DecidablePred p] (F : (ι → β) → ℝ≥0∞) (hF : ∀ t, F t ≤ 1) :
    let ν₁ := base.bind fun t => draw₁.map fun y => Function.update t k y
    let ν₂ := base.bind fun t => draw₂.map fun y => Function.update t k y
    ennAbsDiff (∑' t, ν₁ t * F t) (∑' t, ν₂ t * F t) ≤
      (∑' t, base t * if p t then
        ennAbsDiff (∑' y, draw₁ y * F (Function.update t k y))
          (∑' y, draw₂ y * F (Function.update t k y))
      else 0) +
        base.toOuterMeasure {t | ¬ p t} := by
  intro ν₁ ν₂
  have hexpand (draw : PMF β) :
      (∑' t, (base.bind fun s => draw.map fun y => Function.update s k y) t * F t) =
        ∑' s, base s * ∑' y, draw y * F (Function.update s k y) := by
    simp_rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun s => ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    refine congrArg (base s * ·) ?_
    simp_rw [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [tsum_eq_single (Function.update s k y)]
    · simp
    · intro t ht; simp [ht]
  rw [hexpand draw₁, hexpand draw₂]
  refine pmf_absDiff_ite_triangle_le base p
    (fun s => ∑' y, draw₁ y * F (Function.update s k y))
    (fun s => ∑' y, draw₂ y * F (Function.update s k y)) ?_ ?_
  · intro s
    exact (ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right' (hF _)).trans_eq draw₁.tsum_coe
  · intro s
    exact (ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right' (hF _)).trans_eq draw₂.tsum_coe

/-- Subset-masked single-coordinate resampling (`ℝ`). Real-valued counterpart of
`absDiff_resample_coord_le` for `[0, 1]`-valued `F`. -/
theorem abs_pmf_resample_coord_le {ι β : Type*} [DecidableEq ι]
    (base : PMF (ι → β)) (k : ι) (draw₁ draw₂ : PMF β)
    (p : (ι → β) → Prop) [DecidablePred p] (F : (ι → β) → ℝ)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) :
    let ν₁ := base.bind fun t => draw₁.map fun y => Function.update t k y
    let ν₂ := base.bind fun t => draw₂.map fun y => Function.update t k y
    |(∑' t, (ν₁ t).toReal * F t) - (∑' t, (ν₂ t).toReal * F t)| ≤
      (∑' s, (base s).toReal * if p s then
        |(∑' y, (draw₁ y).toReal * F (Function.update s k y)) -
          (∑' y, (draw₂ y).toReal * F (Function.update s k y))|
      else 0) +
        (base.toOuterMeasure {s | ¬ p s}).toReal := by
  intro ν₁ ν₂
  have hinner_bounds (draw : PMF β) (s : ι → β) :
      0 ≤ (∑' y, (draw y).toReal * F (Function.update s k y)) ∧
      (∑' y, (draw y).toReal * F (Function.update s k y)) ≤ 1 := by
    have hsD : Summable (fun y => (draw y).toReal) :=
      ENNReal.summable_toReal (by rw [draw.tsum_coe]; exact ENNReal.one_ne_top)
    have hD1 : ∑' y, (draw y).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun y =>
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one draw y),
        draw.tsum_coe, ENNReal.toReal_one]
    have hsF : Summable (fun y => (draw y).toReal * F (Function.update s k y)) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg (hF _).1)
        (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF _).2) hsD
    exact ⟨tsum_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (hF _).1,
      (hsF.tsum_le_tsum (fun y => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF _).2) hsD).trans_eq
        hD1⟩
  classical
  have hexpand (draw : PMF β) :
      (∑' t, ((base.bind fun s => draw.map fun y => Function.update s k y) t).toReal * F t) =
        ∑' s, (base s).toReal * ∑' y, (draw y).toReal * F (Function.update s k y) := by
    have hpair : Summable (Function.uncurry fun s t : ι → β =>
        (base s * (draw.map fun y => Function.update s k y) t).toReal * F t) := by
      have htsum_eq : ∑' p : (ι → β) × (ι → β),
          base p.1 * (draw.map fun y => Function.update p.1 k y) p.2 = 1 := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, (draw.map _).tsum_coe, mul_one]
        exact base.tsum_coe
      have hsum_pair : Summable (fun p : (ι → β) × (ι → β) =>
          (base p.1 * (draw.map fun y => Function.update p.1 k y) p.2).toReal) :=
        ENNReal.summable_toReal (by rw [htsum_eq]; exact ENNReal.one_ne_top)
      exact Summable.of_nonneg_of_le
        (fun p => mul_nonneg ENNReal.toReal_nonneg (hF p.2).1)
        (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF p.2).2) hsum_pair
    calc ∑' t, ((base.bind fun s => draw.map fun y => Function.update s k y) t).toReal * F t
        = ∑' t, ∑' s, (base s * (draw.map fun y => Function.update s k y) t).toReal * F t := by
            refine tsum_congr fun t => ?_
            rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun s => ENNReal.mul_ne_top
              (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one base s))
              (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ t)), tsum_mul_right]
      _ = ∑' s, ∑' t, (base s * (draw.map fun y => Function.update s k y) t).toReal * F t :=
            hpair.tsum_comm
      _ = ∑' s, (base s).toReal * ∑' y, (draw y).toReal * F (Function.update s k y) := by
            refine tsum_congr fun s => ?_
            simp_rw [ENNReal.toReal_mul, mul_assoc, tsum_mul_left]
            refine congrArg ((base s).toReal * ·) ?_
            have hinner_pair : Summable (Function.uncurry fun y t =>
                (draw y * (if t = Function.update s k y then (1 : ℝ≥0∞) else 0)).toReal * F t) := by
              have hsum_y : Summable (fun p : β × (ι → β) =>
                  (draw p.1 * (if p.2 = Function.update s k p.1 then (1 : ℝ≥0∞) else 0)).toReal) :=
                ENNReal.summable_toReal (by
                  rw [ENNReal.tsum_prod']
                  have h1 : ∀ y : β, ∑' t : ι → β,
                      draw y * (if t = Function.update s k y then (1 : ℝ≥0∞) else 0) = draw y := by
                    intro y; rw [tsum_eq_single (Function.update s k y)]
                    · simp
                    · intro t ht; simp [ht]
                  simp_rw [h1]; rw [draw.tsum_coe]; exact ENNReal.one_ne_top)
              exact Summable.of_nonneg_of_le
                (fun p => mul_nonneg ENNReal.toReal_nonneg (hF p.2).1)
                (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF p.2).2) hsum_y
            calc ∑' t, ((draw.map fun y => Function.update s k y) t).toReal * F t
                = ∑' t, ∑' y,
                    (draw y * (if t = Function.update s k y then (1 : ℝ≥0∞) else 0)).toReal *
                      F t := by
                    refine tsum_congr fun t => ?_
                    rw [PMF.map_apply, ENNReal.tsum_toReal_eq fun y => by
                      by_cases hy : t = Function.update s k y <;>
                        simp [hy, ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one draw y)],
                      ← tsum_mul_right]
                    refine tsum_congr fun y => ?_
                    by_cases hy : t = Function.update s k y <;> simp [hy]
              _ = ∑' y, ∑' t,
                    (draw y * (if t = Function.update s k y then (1 : ℝ≥0∞) else 0)).toReal *
                      F t := hinner_pair.tsum_comm
              _ = ∑' y, (draw y).toReal * F (Function.update s k y) := by
                    refine tsum_congr fun y => ?_
                    rw [tsum_eq_single (Function.update s k y)]
                    · simp
                    · intro t ht; simp [ht]
  rw [hexpand draw₁, hexpand draw₂]
  exact abs_pmf_tsum_sub_ite_triangle_le base p
    (fun s => ∑' y, (draw₁ y).toReal * F (Function.update s k y))
    (fun s => ∑' y, (draw₂ y).toReal * F (Function.update s k y))
    (hinner_bounds draw₁) (hinner_bounds draw₂)

/-! ## Non-vacuity sanity check -/

/-- Tightness witness on `Fin 2`: masking on `fun i => i = 0` achieves exact equality in
`absDiff_sum_ite_triangle_le` for `f = ![3, 5]` and `g = ![1, 0]`. -/
theorem resampling_fin2_tight_example :
    let f : Fin 2 → ℝ≥0∞ := ![3, 5]
    let g : Fin 2 → ℝ≥0∞ := ![1, 0]
    let p : Fin 2 → Prop := fun i => i = 0
    ennAbsDiff (∑ i : Fin 2, f i) (∑ i : Fin 2, g i) =
      (∑ i : Fin 2, if p i then ennAbsDiff (f i) (g i) else 0) +
        (∑ i : Fin 2, if ¬ p i then max (f i) (g i) else 0) ∧
    ennAbsDiff (∑ i : Fin 2, f i) (∑ i : Fin 2, g i) = 7 := by
  intro f g p
  have hL : ennAbsDiff (∑ i : Fin 2, f i) (∑ i : Fin 2, g i) = 7 := by
    simp [f, g, ennAbsDiff, Fin.sum_univ_two]
    rw [show (3 : ℝ≥0∞) + 5 = 8 by norm_num, show (8 : ℝ≥0∞) - 1 = 7 by
      exact_mod_cast (by norm_num : (8 : ℕ) - 1 = 7),
      show (1 : ℝ≥0∞) - 8 = 0 by exact tsub_eq_zero_of_le (by norm_num)]
    simp
  have hR : (∑ i : Fin 2, if p i then ennAbsDiff (f i) (g i) else 0) +
      (∑ i : Fin 2, if ¬ p i then max (f i) (g i) else 0) = 7 := by
    simp [f, g, p, ennAbsDiff, Fin.sum_univ_two]
    rw [show (3 : ℝ≥0∞) - 1 = 2 by exact_mod_cast (by norm_num : (3 : ℕ) - 1 = 2),
      show (1 : ℝ≥0∞) - 3 = 0 by exact tsub_eq_zero_of_le (by norm_num)]
    norm_num
  exact ⟨hL.trans hR.symm, hL⟩

end Xiphos.QROM
