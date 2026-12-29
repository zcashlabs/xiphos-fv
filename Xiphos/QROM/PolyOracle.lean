module

public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.Oracle
public import Xiphos.QROM.MultiOracle
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.Oracle.Random
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# `2q`-Wise Independent Polynomial Oracles and Zhandry Simulation

Implements Zhandry's `k`-wise uniformity simulation theorem (Theorem 6.1 of Zhandry 2012, "How to
Construct Quantum Random Functions") for single-oracle `QAlg`, multi-oracle `InteractiveQAlg`, and
the concrete finite-field polynomial family over any finite field `F` (with a `GaloisField 2 d`
projection to `BitVec m`). Also provides the Zhandry polynomial-method bound comparing a uniform
oracle against one resampled onto good outputs (`goodCoinsPMF`) via Riesz trigonometric
interpolation.

## What is here

* `KWiseUniform` defines `k`-wise uniformity via all subsets `s : Finset X` with `s.card ≤ k`
  (covering `|X| < k` without vacuity), with `kWiseUniform_iff_inj` relating it to injective
  `Fin k → X` tuples when `k ≤ Fintype.card X`, plus `precomp_injective_kWiseUniform` and
  `truncate_kWiseUniform` for injective domain encodings and regular output projections.
* `polyOraclePMF` evaluates uniform degree-`< k` polynomials over any finite field `F`;
  `polyOraclePMF_kWiseUniform` proves `KWiseUniform k` for all `k : ℕ`, and
  `bitVecPolyOraclePMF` instantiates `BitVec m` via a `ZMod 2`-linear projection of
  `GaloisField 2 d`.
* `IsIndPoly` models linear combinations of at most `k` point-evaluation indicators.
  `simPerfect_of_kWiseUniform` (for `bitVecXorOracle`), `simPerfect_xorOracle_of_kWiseUniform`,
  `simPerfect_single_in_multi_of_kWiseUniform`, `simPerfect_multi_of_kWiseUniform`, and
  `simPerfect_with_classical_service_of_kWiseUniform` prove exact expectation preservation.
* `poly_step_bound_of_bounded`, `goodCoins_distinguish_prob_le`, and `goodCoins_poly_bound_prob_le`
  bound the effect of replacing bad outputs (each occurring with probability at most `δ`) by
  `6 * q ^ 2 * δ` or `6 * (q + 1) ^ 2 * δ`, hence at most `8 * (q + 1) ^ 2 * δ`.

All proofs are written from scratch using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Xiphos.QROM

open Finset Polynomial Xiphos.Oracle
open scoped ENNReal InnerProductSpace

/-! ## Regular maps, finite expectations, and `k`-wise uniformity -/

section UniformHelpers

/-- Real point mass of `uniform α` equals `(Fintype.card α : ℝ)⁻¹`. -/
theorem uniform_apply_toReal {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniform α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  simp [uniform, ENNReal.toReal_inv]

/-- Pushforward expectation identity for finite `PMF`s over `ℝ`. -/
theorem pmf_map_sum_toReal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : PMF α) (π : α → β) (g : β → ℝ) :
    ∑ a : α, (μ a).toReal * g (π a) = ∑ b : β, ((μ.map π) b).toReal * g b := by
  have hmass : ∀ b : β, ((μ.map π) b).toReal = ∑ a ∈ univ.filter (fun a => π a = b), (μ a).toReal := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => by
      split_ifs
      · exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a)
      · exact ENNReal.zero_ne_top]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : b = π a
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hmass, Finset.sum_mul]
  calc ∑ a : α, (μ a).toReal * g (π a)
      = ∑ a : α, ∑ b : β, if π a = b then (μ a).toReal * g b else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (π a)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ (π a)) h
    _ = ∑ b : β, ∑ a : α, if π a = b then (μ a).toReal * g b else 0 := Finset.sum_comm
    _ = ∑ b : β, ∑ a ∈ univ.filter (fun a => π a = b), (μ a).toReal * g b :=
          Finset.sum_congr rfl fun b _ => (Finset.sum_filter _ _).symm

/-- Pushforward expectation identity for finite `PMF`s over `ℂ`. -/
theorem pmf_map_sum_toReal_complex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : PMF α) (π : α → β) (g : β → ℂ) :
    ∑ a : α, ((μ a).toReal : ℂ) * g (π a) = ∑ b : β, (((μ.map π) b).toReal : ℂ) * g b := by
  apply Complex.ext
  · simpa [Complex.re_sum, Complex.mul_re] using pmf_map_sum_toReal μ π (fun b => (g b).re)
  · simpa [Complex.im_sum, Complex.mul_im] using pmf_map_sum_toReal μ π (fun b => (g b).im)

/-- A map `φ : α → β` between finite types is regular when all fibers have the same cardinality. -/
def IsConstFiberMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β) : Prop :=
  ∃ r : ℕ, ∀ b : β, (univ.filter fun a => φ a = b).card = r

/-- A regular map pushes the uniform `PMF` forward to the uniform `PMF`. -/
theorem uniform_map_regular {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [DecidableEq β] {φ : α → β} (hreg : IsConstFiberMap φ) :
    (uniform α).map φ = uniform β := by
  classical
  obtain ⟨r, hr⟩ := hreg
  have hcard : Fintype.card α = Fintype.card β * r := by
    have hsum : ∑ b : β, (univ.filter fun a => φ a = b).card = Fintype.card α := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
          hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    simp_rw [hr, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum.symm
  have hr_ne : r ≠ 0 := by
    intro h0; subst h0; simp at hcard
  ext b
  rw [PMF.map_apply, tsum_fintype]
  have hsum :
      (∑ a : α, if b = φ a then uniform α a else 0) =
        ((univ.filter fun a => φ a = b).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    calc (∑ a : α, if b = φ a then uniform α a else 0)
        = ∑ a : α, if φ a = b then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 :=
            Finset.sum_congr rfl fun a _ => by simp [uniform, eq_comm]
      _ = ∑ _a ∈ univ.filter (fun a => φ a = b), (Fintype.card α : ℝ≥0∞)⁻¹ :=
            (Finset.sum_filter _ _).symm
      _ = ((univ.filter fun a => φ a = b).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
  convert hsum.trans _ using 1
  · congr 1
    ext a
    split_ifs <;> rfl
  · rw [hr b, hcard, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm ((Fintype.card β : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hr_ne) (ENNReal.natCast_ne_top _), one_mul]
    rfl

/-- Every bijection between finite types is regular with fiber size `1`. -/
theorem equiv_isRegularMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) :
    IsConstFiberMap e := by
  refine ⟨1, fun b => ?_⟩
  rw [show (univ.filter fun a => e a = b) = {e.symm b} by
    ext a; simp [← Equiv.eq_symm_apply]]
  simp

/-- A bijection pushes `uniform α` forward to `uniform β`. -/
theorem uniform_map_bijective {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [DecidableEq β] (e : α ≃ β) : (uniform α).map e = uniform β :=
  uniform_map_regular (equiv_isRegularMap e)

/-- Every surjective linear map between finite vector spaces is regular (cosets of the kernel). -/
theorem linearMap_isRegularMap_of_surjective {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
    {L : V →ₗ[K] W} (hL : Function.Surjective L) : IsConstFiberMap L := by
  classical
  refine ⟨Fintype.card (LinearMap.ker L), fun w => ?_⟩
  obtain ⟨v₀, hv₀⟩ := hL w
  have e : (LinearMap.ker L) ≃ {v : V // L v = w} :=
    { toFun := fun u => ⟨v₀ + u.1, by simp [map_add, hv₀]⟩
      invFun := fun v => ⟨v.1 - v₀, by simp [map_sub, v.2, hv₀]⟩
      left_inv := fun u => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp) }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e.symm

/-- A surjective linear map pushes the uniform distribution forward to the uniform distribution. -/
theorem uniform_map_surjective_linear {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
    {L : V →ₗ[K] W} (hL : Function.Surjective L) :
    (uniform V).map L = uniform W :=
  uniform_map_regular (linearMap_isRegularMap_of_surjective hL)

/-- Restricting a function `X → Y` to a subset `s : Finset X` is regular. -/
theorem restrict_finset_isRegularMap {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (s : Finset X) :
    IsConstFiberMap (fun (f : X → Y) (x : s) => f x.1) := by
  refine ⟨Fintype.card ({x : X // x ∉ s} → Y), fun g => ?_⟩
  let e : ({x : X // x ∉ s} → Y) ≃ {f : X → Y // (fun x : s => f x.1) = g} :=
    { toFun := fun h =>
        ⟨fun x => if hx : x ∈ s then g ⟨x, hx⟩ else h ⟨x, hx⟩,
         funext fun ⟨x, hx⟩ => by simp [hx]⟩
      invFun := fun f x => f.1 x.1
      left_inv := fun h => funext fun ⟨x, hx⟩ => by simp [hx]
      right_inv := fun ⟨f, hf⟩ => Subtype.ext <| funext fun x => by
        by_cases hx : x ∈ s
        · simp [hx, ← congrFun hf ⟨x, hx⟩]
        · simp [hx] }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e.symm

/-- Restricting `uniform (X → Y)` to `s : Finset X` yields `uniform (s → Y)`. -/
theorem uniform_restrict_finset_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (s : Finset X) :
    (uniform (X → Y)).map (fun f (x : s) => f x.1) = uniform (s → Y) := by
  classical
  exact uniform_map_regular (restrict_finset_isRegularMap s)

/-- Restricting `uniform (t → Y)` to a subset `s ⊆ t` yields `uniform (s → Y)`. -/
theorem uniform_restrict_subset_eq {X Y : Type*} [DecidableEq X] [Fintype Y] [Nonempty Y]
    {s t : Finset X} (hst : s ⊆ t) :
    (uniform (t → Y)).map (fun f (x : s) => f ⟨x.1, hst x.2⟩) = uniform (s → Y) := by
  classical
  refine uniform_map_regular ⟨Fintype.card ({x : t // x.1 ∉ s} → Y), fun g => ?_⟩
  let e : ({x : t // x.1 ∉ s} → Y) ≃
      {f : t → Y // (fun x : s => f ⟨x.1, hst x.2⟩) = g} :=
    { toFun := fun h =>
        ⟨fun x => if hx : x.1 ∈ s then g ⟨x.1, hx⟩ else h ⟨x, hx⟩,
         funext fun ⟨x, hx⟩ => by simp [hx]⟩
      invFun := fun f x => f.1 x.1
      left_inv := fun h => funext fun ⟨x, hx⟩ => by simp [hx]
      right_inv := fun ⟨f, hf⟩ => Subtype.ext <| funext fun x => by
        by_cases hx : x.1 ∈ s
        · simp [hx, ← congrFun hf ⟨x.1, hx⟩]
        · simp [hx] }
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr e.symm

end UniformHelpers

/-! ## Zhandry `k`-wise uniformity -/

/-- A distribution `μ` over functions `X → Y` is `k`-wise uniform when its marginal on every
subset `s : Finset X` with `s.card ≤ k` equals `uniform (s → Y)`. Using `Finset` avoids vacuity
when `Fintype.card X < k`. -/
def KWiseUniform {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (k : ℕ) (μ : PMF (X → Y)) : Prop :=
  ∀ s : Finset X, s.card ≤ k → μ.map (fun f (x : s) => f x.1) = uniform (s → Y)

/-- Tuple form of `k`-wise uniformity: every injective `xs : Fin k → X` receives uniform outputs. -/
def KWiseUniformInj {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (k : ℕ) (μ : PMF (X → Y)) : Prop :=
  ∀ xs : Fin k → X, Function.Injective xs → μ.map (fun f i => f (xs i)) = uniform (Fin k → Y)

/-- **Equivalence of subset and tuple `k`-wise uniformity.** When `k ≤ Fintype.card X`,
`KWiseUniform k μ` holds iff every injective `xs : Fin k → X` yields `uniform (Fin k → Y)`. -/
theorem kWiseUniform_iff_inj {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    {k : ℕ} (hk : k ≤ Fintype.card X) (μ : PMF (X → Y)) :
    KWiseUniform k μ ↔ KWiseUniformInj k μ := by
  classical
  constructor
  · intro hμ xs hxs
    let s : Finset X := univ.image xs
    have hcard : s.card = k := by
      rw [Finset.card_image_of_injective _ hxs, Finset.card_univ, Fintype.card_fin]
    let e : Fin k ≃ s :=
      { toFun := fun i => ⟨xs i, Finset.mem_image_of_mem xs (Finset.mem_univ i)⟩
        invFun := fun x => (Finset.mem_image.mp x.2).choose
        left_inv := fun i => hxs (Finset.mem_image.mp (Finset.mem_image_of_mem xs (Finset.mem_univ i))).choose_spec.2
        right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
    let pe : (s → Y) ≃ (Fin k → Y) := Equiv.arrowCongr e.symm (Equiv.refl Y)
    have hcomp : (fun (f : X → Y) (i : Fin k) => f (xs i)) =
        (fun g => pe g) ∘ (fun f (x : s) => f x.1) := rfl
    rw [hcomp, ← PMF.map_comp, hμ s (by omega), uniform_map_bijective pe]
  · intro hμ s hs
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    let e : Fin k ≃ t := (Fintype.equivFinOfCardEq (by simp [ht])).symm
    let xs : Fin k → X := fun i => (e i).1
    have hxs : Function.Injective xs := fun i j hij => e.injective (Subtype.ext hij)
    let pe : (Fin k → Y) ≃ (t → Y) := Equiv.arrowCongr e (Equiv.refl Y)
    have ht_unif : μ.map (fun f (x : t) => f x.1) = uniform (t → Y) := by
      have hcomp : (fun (f : X → Y) (x : t) => f x.1) =
          (fun g => pe g) ∘ (fun f i => f (xs i)) := by
        funext f x
        simp [pe, xs, Equiv.arrowCongr_apply]
      rw [hcomp, ← PMF.map_comp, hμ xs hxs, uniform_map_bijective pe]
    have hcomp2 : (fun (f : X → Y) (x : s) => f x.1) =
        (fun (g : t → Y) (x : s) => g ⟨x.1, hst x.2⟩) ∘ (fun f (x : t) => f x.1) := rfl
    rw [hcomp2, ← PMF.map_comp, ht_unif, uniform_restrict_subset_eq hst]

/-- `k`-wise uniformity is monotone downward in `k`. -/
theorem KWiseUniform.mono {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {μ : PMF (X → Y)} (hμ : KWiseUniform k₂ μ) :
    KWiseUniform k₁ μ :=
  fun s hs => hμ s (hs.trans h)

/-- The uniform distribution on `X → Y` is `k`-wise uniform for every `k`. -/
theorem uniform_kWiseUniform {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (k : ℕ) : KWiseUniform k (uniform (X → Y)) :=
  fun s _ => uniform_restrict_finset_eq s

/-- Expectation of any `ℝ`-valued function depending only on `s : Finset X` with `s.card ≤ k`
agrees under `μ` and `uniform (X → Y)`. -/
theorem kWiseUniform_expect_real_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] {k : ℕ} {μ : PMF (X → Y)} (hμ : KWiseUniform k μ)
    (s : Finset X) (hs : s.card ≤ k) (g : (s → Y) → ℝ) :
    ∑ f : X → Y, (μ f).toReal * g (fun x => f x.1) =
      ∑ f : X → Y, (uniform (X → Y) f).toReal * g (fun x => f x.1) := by
  classical
  rw [pmf_map_sum_toReal μ _ g, pmf_map_sum_toReal (uniform (X → Y)) _ g,
    hμ s hs, uniform_restrict_finset_eq s]

/-- Expectation of any `ℂ`-valued function depending only on `s : Finset X` with `s.card ≤ k`
agrees under `μ` and `uniform (X → Y)`. -/
theorem kWiseUniform_expect_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] {k : ℕ} {μ : PMF (X → Y)} (hμ : KWiseUniform k μ)
    (s : Finset X) (hs : s.card ≤ k) (g : (s → Y) → ℂ) :
    ∑ f : X → Y, ((μ f).toReal : ℂ) * g (fun x => f x.1) =
      ∑ f : X → Y, ((uniform (X → Y) f).toReal : ℂ) * g (fun x => f x.1) := by
  classical
  rw [pmf_map_sum_toReal_complex μ _ g, pmf_map_sum_toReal_complex (uniform (X → Y)) _ g,
    hμ s hs, uniform_restrict_finset_eq s]

/-- `tsum` form of `kWiseUniform_expect_real_eq`. -/
theorem kWiseUniform_expect_tsum_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] {k : ℕ} {μ : PMF (X → Y)} (hμ : KWiseUniform k μ)
    (s : Finset X) (hs : s.card ≤ k) (g : (s → Y) → ℝ) :
    ∑' f : X → Y, (μ f).toReal * g (fun x => f x.1) =
      ∑' f : X → Y, (uniform (X → Y) f).toReal * g (fun x => f x.1) := by
  simpa only [tsum_fintype] using kWiseUniform_expect_real_eq hμ s hs g

/-- Expectation of any `ℂ`-valued function of `n ≤ k` (possibly repeated) evaluations agrees under
`μ` and `uniform (X → Y)`. -/
theorem kWiseUniform_expect_fin_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] {k n : ℕ} {μ : PMF (X → Y)} (hμ : KWiseUniform k μ)
    (hn : n ≤ k) (xs : Fin n → X) (g : (Fin n → Y) → ℂ) :
    ∑ f : X → Y, ((μ f).toReal : ℂ) * g (fun i => f (xs i)) =
      ∑ f : X → Y, ((uniform (X → Y) f).toReal : ℂ) * g (fun i => f (xs i)) := by
  let s : Finset X := univ.image xs
  have hs : s.card ≤ k := (Finset.card_image_le.trans (by simp)).trans hn
  let g' : (s → Y) → ℂ := fun h => g (fun i => h ⟨xs i, Finset.mem_image_of_mem xs (Finset.mem_univ i)⟩)
  exact kWiseUniform_expect_eq hμ s hs g'

/-- Expectation of a product of `n ≤ k` point-evaluation indicators agrees under `μ` and
`uniform (X → Y)`. -/
theorem kWiseUniform_expect_indicator_eq {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] {k n : ℕ} {μ : PMF (X → Y)}
    (hμ : KWiseUniform k μ) (hn : n ≤ k) (h : Fin n → X × Y) :
    ∑ f : X → Y, ((μ f).toReal : ℂ) * (∏ i : Fin n, if f (h i).1 = (h i).2 then (1 : ℂ) else 0) =
      ∑ f : X → Y, ((uniform (X → Y) f).toReal : ℂ) *
        (∏ i : Fin n, if f (h i).1 = (h i).2 then (1 : ℂ) else 0) :=
  kWiseUniform_expect_fin_eq hμ hn (fun i => (h i).1)
    (fun v => ∏ i : Fin n, if v i = (h i).2 then (1 : ℂ) else 0)

/-- Precomposing a `k`-wise uniform function distribution with an injective domain map preserves
`KWiseUniform k`. -/
theorem precomp_injective_kWiseUniform {X X' Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [Nonempty Y]
    {k : ℕ} {μ : PMF (X' → Y)} (hμ : KWiseUniform k μ)
    {enc : X → X'} (henc : Function.Injective enc) :
    KWiseUniform k (μ.map fun f x => f (enc x)) := by
  classical
  intro s hs
  let s' : Finset X' := s.image enc
  have hs' : s'.card ≤ k := (Finset.card_image_of_injective s henc).le.trans hs
  let e : s ≃ s' :=
    { toFun := fun x => ⟨enc x.1, Finset.mem_image_of_mem enc x.2⟩
      invFun := fun x' => ⟨(Finset.mem_image.mp x'.2).choose, (Finset.mem_image.mp x'.2).choose_spec.1⟩
      left_inv := fun x => Subtype.ext (henc (Finset.mem_image.mp (Finset.mem_image_of_mem enc x.2)).choose_spec.2)
      right_inv := fun x' => Subtype.ext (Finset.mem_image.mp x'.2).choose_spec.2 }
  let pe : (s' → Y) ≃ (s → Y) := Equiv.arrowCongr e.symm (Equiv.refl Y)
  rw [PMF.map_comp]
  have hcomp : ((fun (f : X → Y) (x : s) => f x.1) ∘ fun (f : X' → Y) (x : X) => f (enc x)) =
      (fun g => pe g) ∘ (fun f (x' : s') => f x'.1) := rfl
  rw [hcomp, ← PMF.map_comp, hμ s' hs', uniform_map_bijective pe]

/-- Pointwise composition with a regular output map `toOut : Y → Z` preserves `KWiseUniform k`. -/
theorem truncate_kWiseUniform {X Y Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    [DecidableEq Z] {k : ℕ} {μ : PMF (X → Y)} (hμ : KWiseUniform k μ)
    {toOut : Y → Z} (hreg : IsConstFiberMap toOut) :
    KWiseUniform k (μ.map fun f x => toOut (f x)) := by
  classical
  obtain ⟨r, hr⟩ := hreg
  intro s hs
  rw [PMF.map_comp]
  have hcomp : ((fun (f : X → Z) (x : s) => f x.1) ∘ fun (f : X → Y) (x : X) => toOut (f x)) =
      (fun (g : s → Y) (x : s) => toOut (g x)) ∘ (fun f (x : s) => f x.1) := rfl
  rw [hcomp, ← PMF.map_comp, hμ s hs]
  refine uniform_map_regular ⟨r ^ s.card, fun h => ?_⟩
  have hfib : (univ.filter fun g : s → Y => (fun x => toOut (g x)) = h).card =
      ∏ x : s, (univ.filter fun y : Y => toOut y = h x).card := by
    have heq : (univ.filter fun g : s → Y => (fun x => toOut (g x)) = h) =
        Fintype.piFinset (fun x : s => univ.filter fun y : Y => toOut y = h x) := by
      ext g; simp [Fintype.mem_piFinset, funext_iff]
    rw [heq, Fintype.card_piFinset]
  rw [hfib]
  simp [hr]

/-! ## Finite-field polynomial `k`-wise uniform family -/

/-- Evaluate the degree-`< k` polynomial with coefficient vector `c : Fin k → F` at `x : F`. -/
def evalPoly {F : Type*} [Semiring F] {k : ℕ} (c : Fin k → F) (x : F) : F :=
  ∑ i : Fin k, c i * x ^ i.val

/-- Uniform distribution over functions `F → F` computed by polynomials of degree `< k`. -/
noncomputable def polyOraclePMF {F : Type*} [Field F] [Fintype F] (k : ℕ) : PMF (F → F) :=
  (uniform (Fin k → F)).map evalPoly

/-- **Polynomial `k`-wise uniformity.** Over any finite field `F` and for every `k : ℕ` (including
`k > Fintype.card F`), `polyOraclePMF (F := F) k` is `k`-wise uniform. -/
theorem polyOraclePMF_kWiseUniform {F : Type*} [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    KWiseUniform k (polyOraclePMF (F := F) k) := by
  intro s hs
  unfold polyOraclePMF
  rw [PMF.map_comp]
  let L : (Fin k → F) →ₗ[F] (s → F) :=
    { toFun := fun c x => evalPoly c x.1
      map_add' := fun c₁ c₂ => funext fun x => by
        simp [evalPoly, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => funext fun x => by
        simp [evalPoly, mul_assoc, Finset.mul_sum] }
  -- Show `L` is surjective by restricting coefficients to the first `s.card ≤ k` powers.
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  let embed : (Fin s.card → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun c i => if h : i.val < s.card then c ⟨i.val, h⟩ else 0
      map_add' := fun c₁ c₂ => funext fun i => by by_cases h : i.val < s.card <;> simp [h]
      map_smul' := fun a c => funext fun i => by by_cases h : i.val < s.card <;> simp [h] }
  let evalSub : (s → F) →ₗ[F] (Fin s.card → F) :=
    { toFun := fun g j => g (e j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : (Fin s.card → F) →ₗ[F] (Fin s.card → F) := evalSub.comp (L.comp embed)
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_cases h0 : s.card = 0
    · funext i; exact absurd i.isLt (by omega)
    let p : F[X] := ∑ i : Fin s.card, Polynomial.C (c i) * Polynomial.X ^ i.val
    have hp_eval : ∀ j : Fin s.card, p.eval (e j).1 = 0 := by
      intro j
      have hj := congrFun hc j
      change evalPoly (embed c) (e j).1 = 0 at hj
      have heval_eq : p.eval (e j).1 = evalPoly (embed c) (e j).1 := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, evalPoly, embed, LinearMap.coe_mk, AddHom.coe_mk]
        symm
        calc (∑ i : Fin k, (if h : i.val < s.card then c ⟨i.val, h⟩ else 0) * (e j).1 ^ i.val)
            = ∑ i ∈ univ.filter (fun i : Fin k => i.val < s.card),
                (if h : i.val < s.card then c ⟨i.val, h⟩ else 0) * (e j).1 ^ i.val := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun i _ => by by_cases h : i.val < s.card <;> simp [h]
          _ = ∑ i : Fin s.card, c i * (e j).1 ^ i.val := by
              symm
              refine Finset.sum_nbij
                (fun i : Fin s.card => (⟨i.val, lt_of_lt_of_le i.isLt hs⟩ : Fin k))
                (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                (fun i _ => by simp [i.isLt])
      rw [heval_eq, hj]
    have hp_deg : p.natDegree < s.card := by
      calc p.natDegree
          ≤ Finset.univ.sup (fun i : Fin s.card => (Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree) :=
            Polynomial.natDegree_sum_le _ _
        _ ≤ s.card - 1 := Finset.sup_le fun i _ => by
            calc (Polynomial.C (c i) * Polynomial.X ^ i.val).natDegree
                ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ i.val : F[X]).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = i.val := by simp [Polynomial.natDegree_C]
              _ ≤ s.card - 1 := Nat.le_sub_one_of_lt i.isLt
        _ < s.card := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
    have hinj : Function.Injective (fun j : Fin s.card => (e j).1) :=
      fun j₁ j₂ h => e.injective (Subtype.ext h)
    have hp_zero : p = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hinj hp_eval
        (by simpa [Fintype.card_fin] using hp_deg)
    funext i
    have hc0 := congrArg (fun q : F[X] => q.coeff i.val) hp_zero
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc0
    rw [Finset.sum_eq_single i] at hc0
    · simpa using hc0
    · intro j _ hji; simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hM_surj : Function.Surjective M := LinearMap.injective_iff_surjective.mp hM_inj
  have hL_surj : Function.Surjective L := fun g => by
    obtain ⟨c, hc⟩ := hM_surj (evalSub g)
    refine ⟨embed c, funext fun x => ?_⟩
    have hx := congrFun hc (e.symm x)
    simpa [M, evalSub, LinearMap.comp_apply, Equiv.apply_symm_apply] using hx
  exact uniform_map_surjective_linear hL_surj

/-! ### `GaloisField 2 d` projection to `BitVec m` -/

/-- Prime instance for `2` used with `GaloisField 2 d`. -/
private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `GaloisField 2 d` has `2 ^ d` elements for every `d ≠ 0`. -/
theorem galoisField_two_card {d : ℕ} [Fintype (GaloisField 2 d)] (hd : d ≠ 0) :
    Fintype.card (GaloisField 2 d) = 2 ^ d := by
  have h := GaloisField.card 2 d hd
  rwa [Nat.card_eq_fintype_card] at h

/-- Bijection between `Fin m → ZMod 2` and `BitVec m`. -/
def zmod2VecEquivBitVec : (m : ℕ) → (Fin m → ZMod 2) ≃ BitVec m
  | 0 =>
    { toFun := fun _ => 0#0
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => funext fun i => Fin.elim0 i
      right_inv := fun b => Subsingleton.elim _ b }
  | m + 1 =>
    (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod 2)).symm.trans <|
      (Equiv.prodCongr (Equiv.refl (ZMod 2)) (zmod2VecEquivBitVec m)).trans <|
        { toFun := fun p => BitVec.cons (decide (p.1 = 1)) p.2
          invFun := fun b => (if b.msb then 1 else 0, b.truncate m)
          left_inv := fun ⟨x, bs⟩ => by
            refine Prod.ext ?_ (by simp)
            dsimp only
            by_cases hx : x = 1
            · subst hx; simp
            · have hx0 : x = 0 := by fin_cases x <;> [rfl; exact absurd rfl hx]
              subst hx0; simp
          right_inv := fun b => by
            simp only
            have h : (if b.msb then (1 : ZMod 2) else 0) = 1 ↔ b.msb = true := by
              cases b.msb <;> decide
            simp [h] }

/-- Noncomputable `ZMod 2`-linear projection from `GaloisField 2 d` onto `BitVec m` for `m ≤ d`.
For `d = 0`, `m = 0` and `BitVec 0` is a singleton. -/
noncomputable def galoisFieldToBitVec {d m : ℕ} (hmd : m ≤ d) :
    GaloisField 2 d → BitVec m :=
  if hd : d = 0 then
    fun _ => (0 : BitVec m)
  else
    let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 d) (GaloisField.finrank 2 hd)
    fun y => zmod2VecEquivBitVec m (fun i => b.repr y (Fin.castLE hmd i))

/-- `galoisFieldToBitVec hmd` has constant fiber size (`2 ^ (d - m)` for `d ≠ 0` by cardinality). -/
theorem galoisFieldToBitVec_isRegularMap {d m : ℕ} [Fintype (GaloisField 2 d)] (hmd : m ≤ d) :
    IsConstFiberMap (galoisFieldToBitVec hmd) := by
  classical
  by_cases hd : d = 0
  · subst hd
    have hm : m = 0 := by omega
    subst hm
    refine ⟨Fintype.card (GaloisField 2 0), fun z => ?_⟩
    have hfilt : (univ.filter fun y : GaloisField 2 0 => galoisFieldToBitVec hmd y = z) = univ := by
      ext y; simp [galoisFieldToBitVec, Subsingleton.elim _ z]
    simp [hfilt]
  · let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 d) (GaloisField.finrank 2 hd)
    let proj : GaloisField 2 d →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := fun y i => b.repr y (Fin.castLE hmd i)
        map_add' := fun x y => funext fun i => by simp
        map_smul' := fun c y => funext fun i => by simp }
    have hsurj : Function.Surjective proj := fun v => by
      let w : Fin d → ZMod 2 := fun j => if h : j.val < m then v ⟨j.val, h⟩ else 0
      refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm w), funext fun i => ?_⟩
      simp [proj, w, i.isLt]
    obtain ⟨r, hr⟩ := linearMap_isRegularMap_of_surjective hsurj
    refine ⟨r, fun z => ?_⟩
    have heq : (univ.filter fun y => galoisFieldToBitVec hmd y = z) =
        univ.filter fun y => proj y = (zmod2VecEquivBitVec m).symm z := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, galoisFieldToBitVec, hd, ↓reduceDIte]
      rw [← Equiv.eq_symm_apply]
      rfl
    rw [heq, hr]

/-- Concrete `k`-wise uniform `PMF (X → BitVec m)` obtained from polynomials over `GaloisField 2 d`
with an injective domain encoding `enc : X → GaloisField 2 d` and `m ≤ d`. -/
noncomputable def bitVecPolyOraclePMF {X : Type*} {d m : ℕ} [Fintype (GaloisField 2 d)]
    (hmd : m ≤ d) (enc : X → GaloisField 2 d) (k : ℕ) : PMF (X → BitVec m) :=
  ((polyOraclePMF (F := GaloisField 2 d) k).map fun f x => f (enc x)).map
    fun g x => galoisFieldToBitVec hmd (g x)

/-- **`BitVec m` polynomial `k`-wise uniformity.** For any injective encoding into `GaloisField 2 d`
and `m ≤ d`, `bitVecPolyOraclePMF hmd enc k` is `k`-wise uniform. -/
theorem bitVecPolyOraclePMF_kWiseUniform {X : Type*} [Fintype X] [DecidableEq X]
    {d m : ℕ} [Fintype (GaloisField 2 d)] [DecidableEq (GaloisField 2 d)]
    (hmd : m ≤ d) {enc : X → GaloisField 2 d} (henc : Function.Injective enc) (k : ℕ) :
    KWiseUniform k (bitVecPolyOraclePMF hmd enc k) :=
  truncate_kWiseUniform
    (precomp_injective_kWiseUniform (polyOraclePMF_kWiseUniform k) henc)
    (galoisFieldToBitVec_isRegularMap hmd)

/-- Cardinality-only corollary constructing an embedding `enc : X ↪ GaloisField 2 d` for which
`bitVecPolyOraclePMF hmd enc k` is `k`-wise uniform whenever `d ≠ 0`, `m ≤ d`, and
`Fintype.card X ≤ 2 ^ d`. -/
theorem exists_bitVec_kWiseUniform_of_card_le {X : Type*} [Fintype X] [DecidableEq X]
    {d m : ℕ} [Fintype (GaloisField 2 d)] [DecidableEq (GaloisField 2 d)]
    (hd : d ≠ 0) (hmd : m ≤ d) (hcard : Fintype.card X ≤ 2 ^ d) (k : ℕ) :
    ∃ enc : X ↪ GaloisField 2 d, KWiseUniform k (bitVecPolyOraclePMF hmd enc k) := by
  have hle : Fintype.card X ≤ Fintype.card (GaloisField 2 d) := by
    rwa [galoisField_two_card hd]
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨enc, bitVecPolyOraclePMF_kWiseUniform hmd enc.injective k⟩

/-! ## Indicator-polynomial calculus and Zhandry Theorem 6.1 -/

/-- A function `F : (X → Y) → ℂ` is an indicator polynomial of degree at most `k` if it is a
finite `ℂ`-linear combination of products of at most `k` point-evaluation indicators
`1_{f(x_j) = y_j}`. -/
def IsIndPoly {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (F : (X → Y) → ℂ) : Prop :=
  ∃ c : (Σ n : Fin (k + 1), Fin n.val → X × Y) → ℂ,
    ∀ f : X → Y, F f =
      ∑ p, c p * ∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0

namespace IsIndPoly

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Every constant function is an indicator polynomial of degree `0`. -/
theorem const (a : ℂ) : IsIndPoly (X := X) (Y := Y) 0 (fun _ => a) := by
  refine ⟨fun _ => a, fun f => ?_⟩
  rw [Fintype.sum_eq_single ⟨⟨0, Nat.zero_lt_succ 0⟩, Fin.elim0⟩]
  · simp
  · rintro ⟨⟨n, hn⟩, h⟩ hne
    have hn0 : n = 0 := Nat.lt_one_iff.mp hn
    subst hn0
    exact absurd (Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i)) :
      (⟨⟨0, hn⟩, h⟩ : Σ n : Fin 1, Fin n.val → X × Y) = ⟨⟨0, Nat.zero_lt_succ 0⟩, Fin.elim0⟩) hne

/-- Monotonicity of indicator-polynomial degree. -/
theorem mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {F : (X → Y) → ℂ} (hF : IsIndPoly k₁ F) :
    IsIndPoly k₂ F := by
  classical
  obtain ⟨c, hc⟩ := hF
  let lift : (Σ n : Fin (k₁ + 1), Fin n.val → X × Y) →
      (Σ n : Fin (k₂ + 1), Fin n.val → X × Y) := fun p =>
    ⟨⟨p.1.val, lt_of_lt_of_le p.1.isLt (Nat.add_le_add_right hk 1)⟩, p.2⟩
  have hlift_inj : Function.Injective lift := by
    rintro ⟨⟨n₁, hn₁⟩, h₁⟩ ⟨⟨n₂, hn₂⟩, h₂⟩ heq
    simp only [lift, Sigma.mk.inj_iff] at heq
    obtain ⟨h1, h2⟩ := heq
    have hval : n₁ = n₂ := congrArg Fin.val h1
    subst hval
    have hh : h₁ = h₂ := eq_of_heq h2
    subst hh; rfl
  let c' : (Σ n : Fin (k₂ + 1), Fin n.val → X × Y) → ℂ := fun p =>
    if h : p.1.val ≤ k₁ then c ⟨⟨p.1.val, Nat.lt_succ_of_le h⟩, p.2⟩ else 0
  refine ⟨c', fun f => (hc f).trans ?_⟩
  symm
  have hsub : ∑ p : Σ n : Fin (k₂ + 1), Fin n.val → X × Y,
        c' p * ∏ i : Fin p.1.val, (if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0) =
      ∑ p ∈ univ.image lift,
        c' p * ∏ i : Fin p.1.val, (if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have hgt : ¬ p.1.val ≤ k₁ := fun hle =>
      hp (Finset.mem_image.mpr ⟨⟨⟨p.1.val, Nat.lt_succ_of_le hle⟩, p.2⟩, Finset.mem_univ _, by
        cases p; rfl⟩)
    simp [c', hgt]
  rw [hsub, Finset.sum_image (fun p₁ _ p₂ _ h => hlift_inj h)]
  exact Finset.sum_congr rfl fun p _ => by simp [c', lift, Nat.le_of_lt_succ p.1.isLt]

/-- Scalar multiplication preserves indicator-polynomial degree. -/
theorem smul {k : ℕ} (a : ℂ) {F : (X → Y) → ℂ} (hF : IsIndPoly k F) :
    IsIndPoly k (fun f => a * F f) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun p => a * c p, fun f => by dsimp only; rw [hc f, Finset.mul_sum]; simp [mul_assoc]⟩

/-- Addition preserves indicator-polynomial degree. -/
theorem add {k : ℕ} {F G : (X → Y) → ℂ} (hF : IsIndPoly k F) (hG : IsIndPoly k G) :
    IsIndPoly k (fun f => F f + G f) := by
  obtain ⟨c₁, hc₁⟩ := hF
  obtain ⟨c₂, hc₂⟩ := hG
  exact ⟨fun p => c₁ p + c₂ p, fun f => by
    dsimp only; rw [hc₁ f, hc₂ f, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => (add_mul _ _ _).symm⟩

/-- Finite sums preserve indicator-polynomial degree. -/
theorem sum {α : Type*} [Fintype α] {k : ℕ} {F : α → (X → Y) → ℂ}
    (hF : ∀ a, IsIndPoly k (F a)) : IsIndPoly k (fun f => ∑ a : α, F a f) := by
  choose c hc using hF
  refine ⟨fun p => ∑ a : α, c a p, fun f => ?_⟩
  simp_rw [hc, Finset.sum_mul]
  exact Finset.sum_comm

/-- Complex conjugation preserves indicator-polynomial degree. -/
theorem conj {k : ℕ} {F : (X → Y) → ℂ} (hF : IsIndPoly k F) :
    IsIndPoly k (fun f => starRingEnd ℂ (F f)) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun p => starRingEnd ℂ (c p), fun f => ?_⟩
  dsimp only; rw [hc f, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by by_cases h : f (p.2 i).1 = (p.2 i).2 <;> simp [h]

/-- Multiplying by a single point-evaluation indicator increases degree by at most `1`. -/
theorem indicator_mul {k : ℕ} (x : X) (y : Y) {F : (X → Y) → ℂ} (hF : IsIndPoly k F) :
    IsIndPoly (k + 1) (fun f => (if f x = y then (1 : ℂ) else 0) * F f) := by
  classical
  obtain ⟨c, hc⟩ := hF
  let lift : (Σ n : Fin (k + 1), Fin n.val → X × Y) →
      (Σ n : Fin (k + 2), Fin n.val → X × Y) := fun p =>
    ⟨p.1.succ, Fin.cons (x, y) p.2⟩
  have hlift_inj : Function.Injective lift := by
    rintro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ h
    simp only [lift, Sigma.mk.inj_iff] at h
    obtain ⟨hn, hh⟩ := h
    have hn' : n₁ = n₂ := Fin.succ_injective _ hn
    subst hn'
    have hh' : (Fin.cons (x, y) h₁ : Fin (n₁.val + 1) → X × Y) = Fin.cons (x, y) h₂ := eq_of_heq hh
    have hEq : h₁ = h₂ := funext fun i => by simpa using congrFun hh' i.succ
    subst hEq; rfl
  let c' : (Σ n : Fin (k + 2), Fin n.val → X × Y) → ℂ := fun q =>
    if h : ∃ p, lift p = q then c h.choose else 0
  refine ⟨c', fun f => ?_⟩
  dsimp only; rw [hc f, Finset.mul_sum]
  have hterm : ∀ p : Σ n : Fin (k + 1), Fin n.val → X × Y,
      (if f x = y then (1 : ℂ) else 0) *
        (c p * ∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0) =
      c' (lift p) * ∏ i : Fin (lift p).1.val, if f ((lift p).2 i).1 = ((lift p).2 i).2 then (1 : ℂ) else 0 := by
    intro p
    have hch : (∃ p', lift p' = lift p) := ⟨p, rfl⟩
    have hc' : c' (lift p) = c p := by
      simp only [c', hch, ↓reduceDIte]
      exact congrArg c (hlift_inj hch.choose_spec)
    rw [hc']
    have hprod : ∏ i : Fin (lift p).1.val,
          (if f ((lift p).2 i).1 = ((lift p).2 i).2 then (1 : ℂ) else 0) =
        (if f x = y then (1 : ℂ) else 0) *
          ∏ i : Fin p.1.val, (if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0) := by
      change ∏ i : Fin (p.1.val + 1),
          (if f ((Fin.cons (α := fun _ => X × Y) (x, y) p.2) i).1 =
              ((Fin.cons (α := fun _ => X × Y) (x, y) p.2) i).2 then (1 : ℂ) else 0) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hprod]
    ring
  simp_rw [hterm]
  calc (∑ p, c' (lift p) * ∏ i : Fin (lift p).1.val,
            if f ((lift p).2 i).1 = ((lift p).2 i).2 then (1 : ℂ) else 0)
      = ∑ q ∈ univ.image lift, c' q * ∏ i : Fin q.1.val,
            if f (q.2 i).1 = (q.2 i).2 then (1 : ℂ) else 0 := by
          exact (Finset.sum_image (f := fun q : Σ n : Fin (k + 2), Fin n.val → X × Y =>
            c' q * ∏ i : Fin q.1.val, if f (q.2 i).1 = (q.2 i).2 then (1 : ℂ) else 0)
            (fun p₁ _ p₂ _ h => hlift_inj h)).symm
    _ = ∑ q, c' q * ∏ i : Fin q.1.val,
            if f (q.2 i).1 = (q.2 i).2 then (1 : ℂ) else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
          have hno : ¬ ∃ p, lift p = q := fun ⟨p, hp⟩ =>
            hq (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
          have hc0 : c' q = 0 := dite_eq_right hno
          simp [hc0]

/-- Multiplying two indicator polynomials adds their degrees. -/
theorem mul {k₁ k₂ : ℕ} {F G : (X → Y) → ℂ} (hF : IsIndPoly k₁ F) (hG : IsIndPoly k₂ G) :
    IsIndPoly (k₁ + k₂) (fun f => F f * G f) := by
  classical
  obtain ⟨c₁, hc₁⟩ := hF
  obtain ⟨c₂, hc₂⟩ := hG
  let concat : (Σ n : Fin (k₁ + 1), Fin n.val → X × Y) ×
      (Σ n : Fin (k₂ + 1), Fin n.val → X × Y) →
      (Σ n : Fin (k₁ + k₂ + 1), Fin n.val → X × Y) := fun ⟨p₁, p₂⟩ =>
    ⟨⟨p₁.1.val + p₂.1.val, by omega⟩, Fin.append p₁.2 p₂.2⟩
  let c : (Σ n : Fin (k₁ + k₂ + 1), Fin n.val → X × Y) → ℂ := fun q =>
    ∑ ab ∈ univ.filter (fun ab => concat ab = q), c₁ ab.1 * c₂ ab.2
  refine ⟨c, fun f => ?_⟩
  dsimp only; rw [hc₁ f, hc₂ f, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  have hprod : ∀ ab : (Σ n : Fin (k₁ + 1), Fin n.val → X × Y) ×
      (Σ n : Fin (k₂ + 1), Fin n.val → X × Y),
      (c₁ ab.1 * ∏ i : Fin ab.1.1.val, if f (ab.1.2 i).1 = (ab.1.2 i).2 then (1 : ℂ) else 0) *
      (c₂ ab.2 * ∏ i : Fin ab.2.1.val, if f (ab.2.2 i).1 = (ab.2.2 i).2 then (1 : ℂ) else 0) =
      (c₁ ab.1 * c₂ ab.2) *
        ∏ i : Fin (concat ab).1.val, if f ((concat ab).2 i).1 = ((concat ab).2 i).2 then (1 : ℂ) else 0 := by
    rintro ⟨p₁, p₂⟩
    simp only [concat]
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  simp_rw [hprod, c, Finset.sum_mul]
  calc ∑ ab, (c₁ ab.1 * c₂ ab.2) * ∏ i : Fin (concat ab).1.val,
            (if f ((concat ab).2 i).1 = ((concat ab).2 i).2 then (1 : ℂ) else 0)
      = ∑ ab, ∑ q : Σ n : Fin (k₁ + k₂ + 1), Fin n.val → X × Y,
          if concat ab = q then (c₁ ab.1 * c₂ ab.2) * ∏ i : Fin q.1.val,
            (if f (q.2 i).1 = (q.2 i).2 then (1 : ℂ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [Finset.sum_eq_single (concat ab)]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ (concat ab)) h
    _ = ∑ q, ∑ ab, if concat ab = q then (c₁ ab.1 * c₂ ab.2) * ∏ i : Fin q.1.val,
            (if f (q.2 i).1 = (q.2 i).2 then (1 : ℂ) else 0) else 0 := Finset.sum_comm
    _ = ∑ q, ∑ ab ∈ univ.filter (fun ab => concat ab = q), (c₁ ab.1 * c₂ ab.2) * ∏ i : Fin q.1.val,
            (if f (q.2 i).1 = (q.2 i).2 then (1 : ℂ) else 0) :=
          Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm

/-- **Exact expectation agreement.** Any `k`-wise uniform `μ` matches `uniform (X → Y)` on every
indicator polynomial of degree at most `k`. -/
theorem expect_eq [DecidableEq X] [Nonempty Y] {k : ℕ} {μ : PMF (X → Y)}
    (hμ : KWiseUniform k μ) {F : (X → Y) → ℂ} (hF : IsIndPoly k F) :
    ∑ f : X → Y, ((μ f).toReal : ℂ) * F f =
      ∑ f : X → Y, ((uniform (X → Y) f).toReal : ℂ) * F f := by
  obtain ⟨c, hc⟩ := hF
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun p _ => ?_
  have hpull : ∀ ν : PMF (X → Y),
      ∑ f : X → Y, ((ν f).toReal : ℂ) * (c p * ∏ i : Fin p.1.val,
        if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0) =
      c p * ∑ f : X → Y, ((ν f).toReal : ℂ) *
        ∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0 := fun ν => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull μ, hpull (uniform (X → Y))]
  exact congrArg (c p * ·) (kWiseUniform_expect_indicator_eq hμ (Nat.le_of_lt_succ p.1.isLt) p.2)

/-- Real-valued corollary of `IsIndPoly.expect_eq`. -/
theorem expect_re_eq [DecidableEq X] [Nonempty Y] {k : ℕ} {μ : PMF (X → Y)}
    (hμ : KWiseUniform k μ) {F : (X → Y) → ℝ} (hF : IsIndPoly k (fun f => (F f : ℂ))) :
    ∑ f : X → Y, (μ f).toReal * F f =
      ∑ f : X → Y, (uniform (X → Y) f).toReal * F f := by
  have h := congrArg Complex.re (hF.expect_eq hμ)
  simpa [Complex.re_sum, Complex.mul_re] using h

end IsIndPoly

/-! ### Generic permutation-family oracle and Zhandry Theorem 6.1 -/

/-- Superposition oracle acting on the answer register by `y ↦ act y (H x)`. Both `xorOracle`
(`act = (· + ·)`) and `bitVecXorOracle` (`act = (· ^^^ ·)`) are definitional instances. -/
def permFamilyOracle {X Y Z : Type*} (act : Y → Y → Y) (H : X → Y) :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) where
  toFun ψ := WithLp.toLp 2 fun t => ψ (t.1, act t.2.1 (H t.1), t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `permFamilyOracle act H ψ`. -/
@[simp] theorem permFamilyOracle_apply {X Y Z : Type*} (act : Y → Y → Y) (H : X → Y)
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    permFamilyOracle act H ψ (x, y, z) = ψ (x, act y (H x), z) := rfl

/-- Linear-map coordinate expansion in the computational basis `QState.basis`. -/
private theorem linearMap_apply_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) (t : ι) :
    L ψ t = ∑ t' : ι, (L (QState.basis t') t) * ψ t' := by
  have hdecomp : ψ = ∑ t' : ι, ψ t' • QState.basis t' := by
    ext u
    simp only [QState.basis, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, EuclideanSpace.single]
    rw [Finset.sum_eq_single u]
    · simp
    · intro t' _ ht'
      exact mul_eq_zero_of_right _ (by change (Pi.single t' (1 : ℂ) : ι → ℂ) u = 0; exact Pi.single_eq_of_ne (Ne.symm ht') _)
    · intro h; exact absurd (Finset.mem_univ u) h
  conv_lhs => rw [hdecomp, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Every amplitude after `r` calls to `permFamilyOracle act f` is an indicator polynomial of
degree at most `r` in `f`. -/
theorem isIndPoly_stateBeforeQueryWith_permFamily {X Y Z : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    {q : ℕ} (A : QAlg X Y Z q) (act : Y → Y → Y) (r : Fin (q + 1)) (t : X × Y × Z) :
    IsIndPoly r.val (fun f => stateBeforeQueryWith A (permFamilyOracle act f) r t) := by
  revert t
  refine Fin.induction ?_ (fun k ih => ?_) r
  · intro t
    simpa [stateBeforeQueryWith_zero] using IsIndPoly.const (X := X) (Y := Y) (A.step 0 A.initState t)
  · intro t
    -- Expand `A.step k.succ` in the computational basis and split `f x'` over `v : Y`.
    have hexpand : ∀ f : X → Y,
        stateBeforeQueryWith A (permFamilyOracle act f) k.succ t =
          ∑ t' : X × Y × Z, (A.step k.succ (QState.basis t') t) *
            ∑ v : Y, (if f t'.1 = v then (1 : ℂ) else 0) *
              stateBeforeQueryWith A (permFamilyOracle act f) k.castSucc (t'.1, act t'.2.1 v, t'.2.2) := by
      intro f
      rw [stateBeforeQueryWith_succ, linearMap_apply_eq_sum_basis]
      refine Finset.sum_congr rfl fun ⟨x', y', z'⟩ _ => ?_
      congr 1
      change stateBeforeQueryWith A (permFamilyOracle act f) k.castSucc (x', act y' (f x'), z') = _
      rw [Finset.sum_eq_single (f x')]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpoly : IsIndPoly (k.val + 1) (fun f =>
        ∑ t' : X × Y × Z, (A.step k.succ (QState.basis t') t) *
          ∑ v : Y, (if f t'.1 = v then (1 : ℂ) else 0) *
            stateBeforeQueryWith A (permFamilyOracle act f) k.castSucc (t'.1, act t'.2.1 v, t'.2.2)) :=
      IsIndPoly.sum fun ⟨x', y', z'⟩ =>
        IsIndPoly.smul _ <| IsIndPoly.sum fun v =>
          IsIndPoly.indicator_mul x' v (ih (x', act y' v, z'))
    simpa only [show (k.succ).val = k.val + 1 from rfl, hexpand] using hpoly

/-- For any linear operator `P`, `measProb P (runQAlgWith A (permFamilyOracle act f))` is an
indicator polynomial of degree at most `2 * q` in `f`. -/
theorem isIndPoly_measProb_runQAlgWith_permFamily {X Y Z : Type*}
    [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    {q : ℕ} (A : QAlg X Y Z q) (act : Y → Y → Y)
    (P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    IsIndPoly (2 * q) (fun f => (measProb P (runQAlgWith A (permFamilyOracle act f)) : ℂ)) := by
  have hP_coord : ∀ t : X × Y × Z,
      IsIndPoly q (fun f => P (runQAlgWith A (permFamilyOracle act f)) t) := by
    intro t
    have hexpand : ∀ f : X → Y,
        P (runQAlgWith A (permFamilyOracle act f)) t =
          ∑ t' : X × Y × Z, (P (QState.basis t') t) *
            runQAlgWith A (permFamilyOracle act f) t' :=
      fun f => linearMap_apply_eq_sum_basis P (runQAlgWith A (permFamilyOracle act f)) t
    have hsum : IsIndPoly q (fun f =>
        ∑ t' : X × Y × Z, (P (QState.basis t') t) *
          runQAlgWith A (permFamilyOracle act f) t') :=
      IsIndPoly.sum fun t' => IsIndPoly.smul _ (by
        simpa [runQAlgWith] using isIndPoly_stateBeforeQueryWith_permFamily A act (Fin.last q) t')
    simpa only [hexpand] using hsum
  have hmeas_eq : ∀ f : X → Y,
      (measProb P (runQAlgWith A (permFamilyOracle act f)) : ℂ) =
        ∑ t : X × Y × Z, starRingEnd ℂ (P (runQAlgWith A (permFamilyOracle act f)) t) *
          P (runQAlgWith A (permFamilyOracle act f)) t := by
    intro f
    unfold measProb
    rw [QState.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun t _ => by
      simpa using (Complex.conj_mul' (P (runQAlgWith A (permFamilyOracle act f)) t)).symm
  have hdeg : q + q = 2 * q := by omega
  rw [← hdeg]
  simpa only [hmeas_eq] using IsIndPoly.sum fun t => (hP_coord t).conj.mul (hP_coord t)

/-- **Zhandry 2012 Theorem 6.1 (generic permutation oracle).** Replacing a uniform random oracle
with any `2 * q`-wise uniform `μ` leaves the expected measurement probability of any `q`-query
algorithm `A` and linear operator `P` identically unchanged. -/
theorem simPerfect_permFamily_of_kWiseUniform {X Y Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] {q : ℕ} (A : QAlg X Y Z q) (act : Y → Y → Y)
    (P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    {μ : PMF (X → Y)} (hμ : KWiseUniform (2 * q) μ) :
    ∑ f : X → Y, (μ f).toReal * measProb P (runQAlgWith A (permFamilyOracle act f)) =
      ∑ f : X → Y, (uniform (X → Y) f).toReal *
        measProb P (runQAlgWith A (permFamilyOracle act f)) :=
  (isIndPoly_measProb_runQAlgWith_permFamily A act P).expect_re_eq hμ

/-- **Zhandry 2012 Theorem 6.1 (`bitVecXorOracle`).** Exact expectation preservation under any
`2 * q`-wise uniform distribution `μ : PMF (X → BitVec m)`. -/
theorem simPerfect_of_kWiseUniform {X Z : Type*} {m q : ℕ}
    [Fintype X] [DecidableEq X] [Fintype (BitVec m)] [Fintype Z] [DecidableEq Z]
    (A : QAlg X (BitVec m) Z q) (P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {μ : PMF (X → BitVec m)} (hμ : KWiseUniform (2 * q) μ) :
    ∑' f : X → BitVec m, (μ f).toReal * measProb P (runQAlgBitVec A f) =
      ∑' f : X → BitVec m, (uniform (X → BitVec m) f).toReal * measProb P (runQAlgBitVec A f) := by
  simp_rw [tsum_fintype]
  exact simPerfect_permFamily_of_kWiseUniform A (· ^^^ ·) P hμ

/-- **Zhandry 2012 Theorem 6.1 (`xorOracle`).** Exact expectation preservation for additive
superposition oracles under any `2 * q`-wise uniform distribution `μ : PMF (X → Y)`. -/
theorem simPerfect_xorOracle_of_kWiseUniform {X Y Z : Type*} [AddCommGroup Y]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {q : ℕ} (A : QAlg X Y Z q) (P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    {μ : PMF (X → Y)} (hμ : KWiseUniform (2 * q) μ) :
    ∑' f : X → Y, (μ f).toReal * measProb P (runQAlg A f) =
      ∑' f : X → Y, (uniform (X → Y) f).toReal * measProb P (runQAlg A f) := by
  simp_rw [tsum_fintype]
  exact simPerfect_permFamily_of_kWiseUniform A (· + ·) P hμ

/-! ## Multi-oracle lifts and classical service simulation -/

/-- Independent product `PMF` over a finite family of finite types. -/
noncomputable def pmfPi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  PMF.ofFintype (fun f => ∏ i : ι, μ i (f i)) <| by
    have h := (Fintype.prod_sum (fun (i : ι) (x : α i) => μ i x)).symm
    rw [h]
    refine Finset.prod_eq_one fun i _ => ?_
    have ht : (∑ x : α i, μ i x) = ∑' x : α i, μ i x := (tsum_fintype (fun x => μ i x)).symm
    rw [ht]
    exact (μ i).tsum_coe

/-- Point-mass formula for `pmfPi μ`. -/
@[simp] theorem pmfPi_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (f : ∀ i, α i) :
    pmfPi μ f = ∏ i : ι, μ i (f i) :=
  PMF.ofFintype_apply _ _

/-- Real point mass of `pmfPi μ` factors as the product of real point masses. -/
theorem pmfPi_apply_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (f : ∀ i, α i) :
    (pmfPi μ f).toReal = ∏ i : ι, (μ i (f i)).toReal := by
  rw [pmfPi_apply]
  exact ENNReal.toReal_prod univ (fun i => μ i (f i))

/-- The product of uniform `PMF`s is the uniform `PMF` on the product type. -/
theorem pmfPi_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    pmfPi (fun i => uniform (α i)) = uniform (∀ i, α i) := by
  ext f
  rw [pmfPi_apply]
  simp only [uniform, PMF.ofFintype_apply, Fintype.card_pi, Nat.cast_prod]
  rw [ENNReal.prod_inv_distrib fun _ _ _ _ _ =>
    Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Replacing coordinate `i` of a product `PMF` leaves expectations unchanged whenever every fixed
`H_rest` gives equal expectation under `μ₁` and `μ₂`. -/
private theorem pmfPi_update_expect_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ}
    (μ : ∀ j, PMF (dom j → BitVec (outBits j))) (i : ι)
    (ν₁ ν₂ : PMF (dom i → BitVec (outBits i)))
    (g : MultiTables ι dom outBits → ℝ)
    (hg : ∀ H_rest : OtherTables ι dom outBits i,
      ∑ H_i, (ν₁ H_i).toReal * g (mergeTables i H_rest H_i) =
        ∑ H_i, (ν₂ H_i).toReal * g (mergeTables i H_rest H_i)) :
    ∑ H : MultiTables ι dom outBits, (pmfPi (Function.update μ i ν₁) H).toReal * g H =
      ∑ H : MultiTables ι dom outBits, (pmfPi (Function.update μ i ν₂) H).toReal * g H := by
  have hsplit : ∀ ν : PMF (dom i → BitVec (outBits i)),
      ∑ H : MultiTables ι dom outBits, (pmfPi (Function.update μ i ν) H).toReal * g H =
        ∑ H_rest : OtherTables ι dom outBits i,
          (∏ j : {j : ι // j ≠ i}, (μ j.1 (H_rest j)).toReal) *
            ∑ H_i, (ν H_i).toReal * g (mergeTables i H_rest H_i) := by
    intro ν
    rw [← Fintype.sum_equiv (tablesSplitEquiv dom outBits i).symm
      (fun p => (pmfPi (Function.update μ i ν) (mergeTables i p.1 p.2)).toReal *
        g (mergeTables i p.1 p.2))
      (fun H => (pmfPi (Function.update μ i ν) H).toReal * g H)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H_rest _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H_i _ => ?_
    rw [pmfPi_apply_toReal, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, mergeTables_self, mul_comm (ν H_i).toReal]
    congr 1
    have hprod_eq : ∏ j ∈ univ.erase i, (Function.update μ i ν j (mergeTables i H_rest H_i j)).toReal =
        ∏ j : {j : ι // j ≠ i}, (μ j.1 (H_rest j)).toReal := by
      symm
      rw [← Finset.prod_coe_sort (univ.erase i)]
      refine Fintype.prod_equiv
        { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
          invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun j => ?_
      change (μ j.1 (H_rest j)).toReal =
        (Function.update μ i ν j.1 (mergeTables i H_rest H_i j.1)).toReal
      rw [Function.update_of_ne j.2, mergeTables_ne j.2]
    exact hprod_eq
  rw [hsplit ν₁, hsplit ν₂]
  exact Finset.sum_congr rfl fun H_rest _ => congrArg (_ * ·) (hg H_rest)

/-- **Single-oracle Zhandry lift inside `InteractiveQAlg`.** Replacing oracle `i`'s uniform table
by any `2 * totalQueryCount A.sched i`-wise uniform distribution leaves `𝔼[interactiveProb]` exact
for any fixed `H_rest` and independent classical oracle `O_dec`. -/
theorem simPerfect_single_in_multi_of_kWiseUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    {μ_i : PMF (dom i → BitVec (outBits i))}
    (hμ : KWiseUniform (2 * totalQueryCount A.sched i) μ_i) :
    ∑ H_i : dom i → BitVec (outBits i),
        (μ_i H_i).toReal * interactiveProb A (mergeTables i H_rest H_i) O_dec =
      ∑ H_i : dom i → BitVec (outBits i),
        (uniform (dom i → BitVec (outBits i)) H_i).toReal *
          interactiveProb A (mergeTables i H_rest H_i) O_dec := by
  simp_rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest O_dec]
  exact simPerfect_permFamily_of_kWiseUniform (projectToSingleOracle A i H_rest O_dec)
    (· ^^^ ·) (projectOutProj A i O_dec) hμ

/-- **Multi-oracle Zhandry lift over a subset `S`.** Replacing each oracle `i ∈ S` simultaneously
by an independent `2 * totalQueryCount A.sched i`-wise uniform distribution leaves
`𝔼[interactiveProb]` identically unchanged. -/
theorem simPerfect_multi_subset_of_kWiseUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (O_dec : Fin qD → Q → Resp)
    (μ : ∀ i, PMF (dom i → BitVec (outBits i)))
    (S : Finset ι)
    (hμ : ∀ i ∈ S, KWiseUniform (2 * totalQueryCount A.sched i) (μ i)) :
    ∑ H : MultiTables ι dom outBits,
        (pmfPi (fun i => if i ∈ S then μ i else uniform (dom i → BitVec (outBits i))) H).toReal *
          interactiveProb A H O_dec =
      ∑ H : MultiTables ι dom outBits,
        (uniform (MultiTables ι dom outBits) H).toReal * interactiveProb A H O_dec := by
  induction S using Finset.induction_on with
  | empty => simp [pmfPi_uniform]
  | @insert a S ha ih =>
    let ν : ∀ i, PMF (dom i → BitVec (outBits i)) :=
      fun i => if i ∈ S then μ i else uniform (dom i → BitVec (outBits i))
    have hupd1 : (fun i => if i ∈ insert a S then μ i else uniform (dom i → BitVec (outBits i))) =
        Function.update ν a (μ a) := funext fun i => by
      by_cases hi : i = a
      · subst hi; simp [ν]
      · simp [ν, hi]
    have hupd2 : ν = Function.update ν a (uniform (dom a → BitVec (outBits a))) := funext fun i => by
      by_cases hi : i = a
      · subst hi; simp [ν, ha]
      · simp [ν, hi]
    rw [hupd1]
    have hstep := pmfPi_update_expect_eq ν a (μ a) (uniform (dom a → BitVec (outBits a)))
      (fun H => interactiveProb A H O_dec)
      (fun H_rest => simPerfect_single_in_multi_of_kWiseUniform A a H_rest O_dec
        (hμ a (Finset.mem_insert_self a S)))
    rw [hstep, ← hupd2]
    exact ih (fun i hi => hμ i (Finset.mem_insert_of_mem hi))

/-- **Full multi-oracle Zhandry lift.** Replacing every oracle `i : ι` simultaneously by an
independent `2 * totalQueryCount A.sched i`-wise uniform distribution leaves `𝔼[interactiveProb]`
identically unchanged. -/
theorem simPerfect_multi_of_kWiseUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (O_dec : Fin qD → Q → Resp)
    (μ : ∀ i, PMF (dom i → BitVec (outBits i)))
    (hμ : ∀ i, KWiseUniform (2 * totalQueryCount A.sched i) (μ i)) :
    ∑ H : MultiTables ι dom outBits, (pmfPi μ H).toReal * interactiveProb A H O_dec =
      ∑ H : MultiTables ι dom outBits,
        (uniform (MultiTables ι dom outBits) H).toReal * interactiveProb A H O_dec := by
  simpa using simPerfect_multi_subset_of_kWiseUniform A O_dec μ univ (fun i _ => hμ i)

/-- Local `Fintype` instance for `DecapQuery T` matching `InteractiveQROM`. -/
local instance instFintypeDecapQueryPoly (T : Xiphos.Security.XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (Xiphos.Security.DecapQuery T) :=
  Xiphos.QROM.instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α` matching `InteractiveQROM`. -/
local instance instFintypeU12OutcomePoly (α : Type) [Fintype α] :
    Fintype (Xiphos.Security.U12Outcome α) :=
  Xiphos.QROM.instFintypeU12Outcome α

/-- Single-oracle Zhandry lift specialized to `InteractiveXiphosQAdv`. -/
theorem simPerfect_xiphos_single_of_kWiseUniform {T : Xiphos.Security.XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : Xiphos.Security.PublicView T M)
    (i : Xiphos.Security.XiphosOracleId)
    (H_rest : OtherTables Xiphos.Security.XiphosOracleId (xiphosQDom T) (fun _ => m) i)
    (O_dec : Fin qD → Xiphos.Security.DecapQuery T → Xiphos.Security.U12Outcome T.Note)
    {μ_i : PMF (xiphosQDom T i → BitVec m)}
    (hμ : KWiseUniform (2 * A.qRO i) μ_i) :
    ∑ H_i, (μ_i H_i).toReal *
        interactiveProb (A.toInteractiveQAlg pv) (mergeTables i H_rest H_i) O_dec =
      ∑ H_i, (uniform (xiphosQDom T i → BitVec m) H_i).toReal *
        interactiveProb (A.toInteractiveQAlg pv) (mergeTables i H_rest H_i) O_dec :=
  simPerfect_single_in_multi_of_kWiseUniform (A.toInteractiveQAlg pv) i H_rest O_dec hμ

/-- Full 7-oracle Zhandry lift specialized to `InteractiveXiphosQAdv`. -/
theorem simPerfect_xiphos_multi_of_kWiseUniform {T : Xiphos.Security.XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : Xiphos.Security.PublicView T M)
    (O_dec : Fin qD → Xiphos.Security.DecapQuery T → Xiphos.Security.U12Outcome T.Note)
    (μ : ∀ i : Xiphos.Security.XiphosOracleId, PMF (xiphosQDom T i → BitVec m))
    (hμ : ∀ i, KWiseUniform (2 * A.qRO i) (μ i)) :
    ∑ H, (pmfPi μ H).toReal * interactiveProb (A.toInteractiveQAlg pv) H O_dec =
      ∑ H, (uniform (MultiTables Xiphos.Security.XiphosOracleId (xiphosQDom T) (fun _ => m)) H).toReal *
        interactiveProb (A.toInteractiveQAlg pv) H O_dec :=
  simPerfect_multi_of_kWiseUniform (A.toInteractiveQAlg pv) O_dec μ hμ

/-! ### Classical service sharing oracle `f` (for `goodCoins` and `O_dec` lifts) -/

/-- Adaptive single-oracle classical decision tree querying `f : X → Y` and returning `α`. -/
inductive EvalTree (X Y α : Type*) where
  /-- Return a constant value without querying the oracle. -/
  | pure (a : α)
  /-- Query the oracle at `x` and branch on the answer via `k`. -/
  | query (x : X) (k : Y → EvalTree X Y α)

/-- Evaluate an `EvalTree` against a fixed table `f : X → Y`. -/
def EvalTree.eval {X Y α : Type*} : EvalTree X Y α → (X → Y) → α
  | .pure a, _ => a
  | .query x k, f => (k (f x)).eval f

/-- Query-depth bound on an `EvalTree` (counting every evaluation along every path). -/
inductive EvalTree.QueryBound {X Y α : Type*} : EvalTree X Y α → ℕ → Prop where
  /-- A constant tree fits in any query budget `n`. -/
  | pure (a : α) (n : ℕ) : QueryBound (.pure a) n
  /-- A query node uses `1` query plus the budget `n` of every continuation `k y`. -/
  | query (x : X) (k : Y → EvalTree X Y α) (n : ℕ) :
      (∀ y, QueryBound (k y) n) → QueryBound (.query x k) (n + 1)

/-- Equality indicator of an `EvalTree` with query bound `r` is an indicator polynomial of degree
at most `r`. -/
theorem isIndPoly_evalTree_eq {X Y α : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [DecidableEq α] {T : EvalTree X Y α} {r : ℕ} (hT : T.QueryBound r) (a : α) :
    IsIndPoly r (fun f => if T.eval f = a then (1 : ℂ) else 0) := by
  induction hT with
  | pure b n =>
    exact (IsIndPoly.const (if b = a then (1 : ℂ) else 0)).mono (Nat.zero_le n)
  | query x k n _ ih =>
    have hexp : ∀ f : X → Y,
        (if (EvalTree.query x k).eval f = a then (1 : ℂ) else 0) =
          ∑ v : Y, (if f x = v then (1 : ℂ) else 0) * (if (k v).eval f = a then (1 : ℂ) else 0) := by
      intro f
      rw [Finset.sum_eq_single (f x)]
      · simp only [↓reduceIte, one_mul]; rfl
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa only [hexp] using IsIndPoly.sum fun v => IsIndPoly.indicator_mul x v (ih v)

/-- Coordinatewise indicator-polynomial bound for `runBlockOpAux` with respect to oracle `i`. -/
private theorem isIndPoly_runBlockOpAux_single {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (i : ι) (H_rest : OtherTables ι dom outBits i) (L : List ι)
    (U : Fin (L.length + 1) → (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    {k₀ : ℕ} (ψ : (dom i → BitVec (outBits i)) → QState (MultiReg dom outBits W))
    (hψ : ∀ s, IsIndPoly k₀ (fun f => ψ f s)) :
    ∀ (n : ℕ) (hn : n ≤ L.length) (s : MultiReg dom outBits W),
      IsIndPoly (k₀ + (L.take n).count i)
        (fun f => runBlockOpAux (mergeTables i H_rest f) L U n hn (ψ f) s) := by
  intro n hn
  induction n with
  | zero =>
    intro s
    have hexp : ∀ f, runBlockOpAux (mergeTables i H_rest f) L U 0 hn (ψ f) s =
        ∑ s' : MultiReg dom outBits W, (U ⟨0, Nat.zero_lt_succ _⟩ (QState.basis s') s) * ψ f s' :=
      fun f => linearMap_apply_eq_sum_basis (U ⟨0, Nat.zero_lt_succ _⟩) (ψ f) s
    simpa [hexp] using IsIndPoly.sum fun s' => IsIndPoly.smul _ (hψ s')
  | succ n ih =>
    intro s
    have hn' : n ≤ L.length := Nat.le_of_succ_le hn
    have hprev := ih hn'
    have htake : L.take (n + 1) = L.take n ++ [L[n]] := by
      rw [List.take_succ_eq_append_getElem hn]
    have hcount : (L.take (n + 1)).count i =
        (L.take n).count i + if L[n] = i then 1 else 0 := by
      rw [htake, List.count_append, List.count_singleton]
      by_cases h : L[n] = i <;> simp [h]
    let φ : (dom i → BitVec (outBits i)) → QState (MultiReg dom outBits W) :=
      fun f => multiXorOracle L[n] (mergeTables i H_rest f L[n])
        (runBlockOpAux (mergeTables i H_rest f) L U n hn' (ψ f))
    have hφ : ∀ s', IsIndPoly (k₀ + (L.take (n + 1)).count i) (fun f => φ f s') := by
      rintro ⟨reg, w⟩
      by_cases hLn : L[n] = i
      · have hdeg : k₀ + (L.take (n + 1)).count i = (k₀ + (L.take n).count i) + 1 := by
          rw [hcount, ite_eq_left hLn]; omega
        rw [hdeg]
        have hexp : ∀ f, φ f (reg, w) =
            ∑ v : BitVec (outBits i), (if f (reg i).1 = v then (1 : ℂ) else 0) *
              runBlockOpAux (mergeTables i H_rest f) L U n hn' (ψ f)
                (Function.update reg i ((reg i).1, (reg i).2 ^^^ v), w) := by
          intro f
          change runBlockOpAux (mergeTables i H_rest f) L U n hn' (ψ f)
            (Function.update reg L[n] ((reg L[n]).1, (reg L[n]).2 ^^^ mergeTables i H_rest f L[n] (reg L[n]).1), w) = _
          rw [Finset.sum_eq_single (f (reg i).1)]
          · simp only [↓reduceIte, one_mul]
            have hupd : ∀ (j : ι) (hj : j = i),
                Function.update reg j ((reg j).1, (reg j).2 ^^^ mergeTables i H_rest f j (reg j).1) =
                  Function.update reg i ((reg i).1, (reg i).2 ^^^ f (reg i).1) := by
              intro j hj; subst hj; simp
            exact congrArg (fun r =>
              runBlockOpAux (mergeTables i H_rest f) L U n hn' (ψ f) (r, w)) (hupd L[n] hLn)
          · intro v _ hv; simp [Ne.symm hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hpoly := IsIndPoly.sum fun v => IsIndPoly.indicator_mul (reg i).1 v
          (hprev (Function.update reg i ((reg i).1, (reg i).2 ^^^ v), w))
        simpa only [hexp] using hpoly
      · have hdeg : k₀ + (L.take (n + 1)).count i = k₀ + (L.take n).count i := by
          rw [hcount, ite_eq_right hLn]; omega
        rw [hdeg]
        have hφ_eq : (fun f => φ f (reg, w)) =
            (fun f => runBlockOpAux (mergeTables i H_rest f) L U n hn' (ψ f)
              (Function.update reg L[n] ((reg L[n]).1, (reg L[n]).2 ^^^ H_rest ⟨L[n], hLn⟩ (reg L[n]).1), w)) := by
          funext f
          change runBlockOpAux (mergeTables i H_rest f) L U n hn' (ψ f)
            (Function.update reg L[n] ((reg L[n]).1, (reg L[n]).2 ^^^ mergeTables i H_rest f L[n] (reg L[n]).1), w) = _
          rw [mergeTables_ne hLn]
        rw [hφ_eq]
        exact hprev _
    have hexp : ∀ f, runBlockOpAux (mergeTables i H_rest f) L U (n + 1) hn (ψ f) s =
        ∑ s' : MultiReg dom outBits W,
          (U ⟨n + 1, Nat.lt_succ_of_le hn⟩ (QState.basis s') s) * φ f s' :=
      fun f => linearMap_apply_eq_sum_basis (U ⟨n + 1, Nat.lt_succ_of_le hn⟩) (φ f) s
    simpa only [hexp] using IsIndPoly.sum fun s' => IsIndPoly.smul _ (hφ s')

/-- Coordinatewise indicator-polynomial bound for `branchStateAux` against a fixed classical
oracle. -/
private theorem isIndPoly_branchStateAux_single {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_fixed : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → Q) (s : MultiReg dom outBits W),
      IsIndPoly (∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r), (A.sched b).count i)
        (fun f => branchStateAux A (mergeTables i H_rest f) O_fixed r hr qs s)
  | 0, _, _, s => by
    have hsum : (∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ 0), (A.sched b).count i) =
        (A.sched ⟨0, Nat.zero_lt_succ qD⟩).count i := by
      have hf : (univ.filter fun b : Fin (qD + 1) => b.val ≤ 0) = {⟨0, Nat.zero_lt_succ qD⟩} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_singleton]
    rw [hsum]
    have h0 := isIndPoly_runBlockOpAux_single i H_rest (A.sched ⟨0, Nat.zero_lt_succ qD⟩)
      (A.blockUnitaries ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) (k₀ := 0) (fun _ => A.initState)
      (fun s' => IsIndPoly.const (A.initState s')) _ (le_refl _) s
    simpa [branchStateAux, runBlockOp] using h0
  | r + 1, hr, qs, s => by
    have hr' : r ≤ qD := Nat.le_of_succ_le hr
    have ih := isIndPoly_branchStateAux_single A i H_rest O_fixed r hr' (fun k => qs k.castSucc)
    have hproj : ∀ s', IsIndPoly
        (∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r), (A.sched b).count i)
        (fun f => coordProj {u | A.queryExtract ⟨r, hr⟩ u = qs (Fin.last r)}
          (branchStateAux A (mergeTables i H_rest f) O_fixed r hr' (fun k => qs k.castSucc)) s') := by
      intro s'
      by_cases hp : A.queryExtract ⟨r, hr⟩ s' = qs (Fin.last r)
      · simpa [coordProj_apply, hp] using ih s'
      · simpa [coordProj_apply, hp] using
          (IsIndPoly.const (X := dom i) (Y := BitVec (outBits i)) 0).mono (Nat.zero_le _)
    have hstep := isIndPoly_runBlockOpAux_single i H_rest
      (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
      (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_fixed qs))
      _ hproj _ (le_refl _) s
    have hsum :
        (∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r + 1), (A.sched b).count i) =
        (∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r), (A.sched b).count i) +
          (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count i := by
      have hset : (univ.filter fun b : Fin (qD + 1) => b.val ≤ r + 1) =
          insert ⟨r + 1, Nat.lt_succ_of_le hr⟩ (univ.filter fun b : Fin (qD + 1) => b.val ≤ r) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp)]
      ring
    rw [hsum]
    simpa [branchStateAux, runBlockOp] using hstep

/-- `branchStateAux` depends on `O_dec` only through the transcript `fun k => O_dec k (qs k)`. -/
private theorem branchStateAux_congr_resp {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O₁ O₂ : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → Q),
      (∀ k : Fin r, O₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ (qs k) =
        O₂ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ (qs k)) →
      branchStateAux A H O₁ r hr qs = branchStateAux A H O₂ r hr qs
  | 0, _, _, _ => rfl
  | r + 1, hr, qs, h => by
    have htr : realizeTranscript hr O₁ qs = realizeTranscript hr O₂ qs :=
      funext fun k => Prod.ext rfl (h k)
    have hprev := branchStateAux_congr_resp A H O₁ O₂ r (Nat.le_of_succ_le hr)
      (fun k => qs k.castSucc) (fun k => h k.castSucc)
    simp only [branchStateAux, htr, hprev]

/-- **Classical-service Zhandry lift.** When `O_dec` depends on oracle `i`'s table `f` and for
every query vector `qs : Fin qD → Q` and response vector `resp : Fin qD → Resp`, the indicator
`fun f => if (fun k => O_dec f k (qs k)) = resp then 1 else 0` is an indicator polynomial of degree
at most `r`, any `2 * (totalQueryCount A.sched i + r)`-wise uniform distribution preserves
`𝔼[interactiveProb]` identically. -/
theorem simPerfect_with_classical_service_of_kWiseUniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD r : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i)
    (O_dec : (dom i → BitVec (outBits i)) → Fin qD → Q → Resp)
    (hO : ∀ (qs : Fin qD → Q) (resp : Fin qD → Resp),
      IsIndPoly r (fun f => if (fun k => O_dec f k (qs k)) = resp then (1 : ℂ) else 0))
    {μ_i : PMF (dom i → BitVec (outBits i))}
    (hμ : KWiseUniform (2 * (totalQueryCount A.sched i + r)) μ_i) :
    ∑ f : dom i → BitVec (outBits i),
        (μ_i f).toReal * interactiveProb A (mergeTables i H_rest f) (O_dec f) =
      ∑ f : dom i → BitVec (outBits i),
        (uniform (dom i → BitVec (outBits i)) f).toReal *
          interactiveProb A (mergeTables i H_rest f) (O_dec f) := by
  set q := totalQueryCount A.sched i
  have hpoly : IsIndPoly (2 * q + r) (fun f =>
      (interactiveProb A (mergeTables i H_rest f) (O_dec f) : ℂ)) := by
    have hexp : ∀ f, (interactiveProb A (mergeTables i H_rest f) (O_dec f) : ℂ) =
        ∑ qs : Fin qD → Q, ∑ resp : Fin qD → Resp,
          (if (fun k => O_dec f k (qs k)) = resp then (1 : ℂ) else 0) *
            (measProb (A.outProj (fun k => (qs k, resp k)))
              (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) : ℂ) := by
      intro f
      unfold interactiveProb runInteractiveQAlg
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun qs _ => ?_
      rw [Finset.sum_eq_single (fun k => O_dec f k (qs k))]
      · simp only [↓reduceIte, one_mul]
        have htr : realizeTranscript (le_refl qD) (O_dec f) qs =
            fun k => (qs k, O_dec f k (qs k)) := rfl
        have hbr := branchStateAux_congr_resp A (mergeTables i H_rest f) (O_dec f)
          (fun k _ => O_dec f k (qs k)) qD (le_refl qD) qs (fun _ => rfl)
        rw [htr, hbr]
      · intro resp _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdeg_meas : ∀ (qs : Fin qD → Q) (resp : Fin qD → Resp),
        IsIndPoly (2 * q) (fun f =>
          (measProb (A.outProj (fun k => (qs k, resp k)))
            (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) : ℂ)) := by
      intro qs resp
      have hbr : ∀ s, IsIndPoly q (fun f =>
          branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs s) := by
        intro s
        have h := isIndPoly_branchStateAux_single A i H_rest (fun k _ => resp k) qD (le_refl qD) qs s
        have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
          ext b; simp [Nat.le_of_lt_succ b.isLt]
        rw [hfilt] at h
        exact h
      set P := A.outProj (fun k => (qs k, resp k))
      have hP : ∀ s, IsIndPoly q (fun f =>
          P (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) s) := by
        intro s
        have he : ∀ f,
            P (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) s =
              ∑ s', (P (QState.basis s') s) *
                branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs s' :=
          fun f => linearMap_apply_eq_sum_basis P _ s
        simpa only [he] using IsIndPoly.sum fun s' => IsIndPoly.smul _ (hbr s')
      have hme : ∀ f,
          (measProb P (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) : ℂ) =
            ∑ s, starRingEnd ℂ (P (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) s) *
              P (branchStateAux A (mergeTables i H_rest f) (fun k _ => resp k) qD (le_refl qD) qs) s := by
        intro f
        unfold measProb
        rw [QState.norm_sq_eq, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun s _ => by
          simpa using (Complex.conj_mul' _).symm
      have hd : q + q = 2 * q := by omega
      rw [← hd]
      simpa only [hme] using IsIndPoly.sum fun s => (hP s).conj.mul (hP s)
    rw [show 2 * q + r = r + 2 * q by omega]
    simpa only [hexp] using IsIndPoly.sum fun qs => IsIndPoly.sum fun resp =>
      (hO qs resp).mul (hdeg_meas qs resp)
  exact hpoly.expect_re_eq (hμ.mono (by omega))

/-- Per-round `EvalTree` corollary: if each classical round `k` evaluates oracle `i` at most `d`
times across `qD` rounds, any `2 * (totalQueryCount A.sched i + qD * d)`-wise uniform distribution
preserves `𝔼[interactiveProb]` identically. -/
theorem simPerfect_with_classical_service_rounds_of_kWiseUniform
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD d : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i)
    (T_dec : Fin qD → Q → EvalTree (dom i) (BitVec (outBits i)) Resp)
    (hT : ∀ k q, (T_dec k q).QueryBound d)
    {μ_i : PMF (dom i → BitVec (outBits i))}
    (hμ : KWiseUniform (2 * (totalQueryCount A.sched i + qD * d)) μ_i) :
    ∑ f : dom i → BitVec (outBits i),
        (μ_i f).toReal * interactiveProb A (mergeTables i H_rest f) (fun k q => (T_dec k q).eval f) =
      ∑ f : dom i → BitVec (outBits i),
        (uniform (dom i → BitVec (outBits i)) f).toReal *
          interactiveProb A (mergeTables i H_rest f) (fun k q => (T_dec k q).eval f) := by
  refine simPerfect_with_classical_service_of_kWiseUniform A i H_rest
    (fun f k q => (T_dec k q).eval f) (fun qs resp => ?_) hμ
  have hprod : ∀ f,
      (if (fun k => (T_dec k (qs k)).eval f) = resp then (1 : ℂ) else 0) =
        ∏ k : Fin qD, if (T_dec k (qs k)).eval f = resp k then (1 : ℂ) else 0 := by
    intro f
    by_cases h : (fun k => (T_dec k (qs k)).eval f) = resp
    · rw [ite_eq_left h]
      symm
      exact Finset.prod_eq_one fun k _ => by simp [congrFun h k]
    · rw [ite_eq_right h]
      have ⟨k, hk⟩ : ∃ k, (T_dec k (qs k)).eval f ≠ resp k := by
        by_contra hall; push Not at hall; exact h (funext hall)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hfin : ∀ (S : Finset (Fin qD)),
      IsIndPoly (S.card * d) (fun f =>
        ∏ k ∈ S, if (T_dec k (qs k)).eval f = resp k then (1 : ℂ) else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using IsIndPoly.const (X := dom i) (Y := BitVec (outBits i)) 1
    | @insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
      simpa only [Finset.prod_insert ha] using
        (isIndPoly_evalTree_eq (hT a (qs a)) (resp a)).mul ih
  simpa only [hprod, Finset.card_univ, Fintype.card_fin] using hfin univ

/-! ## Zhandry polynomial method, Riesz–Bernstein bound, and `goodCoins` bounds -/

section PolyMethod

/-- Discrete Riesz trigonometric identity: for `d ≥ 1` and `m : ℤ` with `|m| ≤ d`,
`∑_{j=0}^{2d-1} (-1)^j * exp (I * m * α_j) / sin^2 (α_j / 2) = 4 * d * m * I` where
`α_j = (2 * j + 1) * π / (2 * d)`. -/
private theorem riesz_trig_sum {d : ℕ} (hd : 0 < d) (m : ℤ) (hm : |m| ≤ (d : ℤ)) :
    let α : Fin (2 * d) → ℝ := fun j => ((2 * j.val + 1 : ℝ) * Real.pi) / (2 * (d : ℝ))
    (∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
        Complex.exp (Complex.I * (m : ℂ) * (α j : ℂ)) /
        ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)) =
      (4 : ℂ) * (d : ℂ) * (m : ℂ) * Complex.I := by
  intro α
  let f : ℤ → ℂ := fun k =>
    ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
      Complex.exp (Complex.I * (k : ℂ) * (α j : ℂ)) /
      ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)
  have hsin_pos : ∀ j : Fin (2 * d), 0 < Real.sin (α j / 2) := fun j => by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (2 * j.val + 1 : ℝ) := by positivity
      have hd' : (0 : ℝ) < (d : ℝ) := by positivity
      dsimp only [α]; positivity
    · have hj : (2 * j.val + 1 : ℝ) < 4 * (d : ℝ) := by
        have := j.isLt; exact_mod_cast (by omega : 2 * j.val + 1 < 4 * d)
      have hd' : (0 : ℝ) < (d : ℝ) := by positivity
      dsimp only [α]
      have hdiv : ((2 * j.val + 1 : ℝ) * Real.pi) / (2 * (d : ℝ)) / 2 < Real.pi := by
        rw [div_div, div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      exact hdiv
  have hsin_ne : ∀ j : Fin (2 * d), ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := fun j => by
    exact_mod_cast (pow_pos (hsin_pos j) 2).ne'
  -- Reflection symmetry `j ↦ 2 * d - 1 - j` flips sign of `f`.
  have hrev_α : ∀ j : Fin (2 * d),
      α ⟨2 * d - 1 - j.val, by omega⟩ = 2 * Real.pi - α j := fun j => by
    have hlt : j.val ≤ 2 * d - 1 := by omega
    have hcast : ((2 * d - 1 - j.val : ℕ) : ℝ) = 2 * (d : ℝ) - 1 - (j.val : ℝ) := by
      rw [Nat.cast_sub hlt, Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
    have hd' : (d : ℝ) ≠ 0 := by positivity
    dsimp only [α]; rw [hcast]; field_simp; ring
  have hrev_sign : ∀ j : Fin (2 * d), (-1 : ℂ) ^ (2 * d - 1 - j.val) = -(-1 : ℂ) ^ j.val := by
    intro j
    have hsum : (2 * d - 1 - j.val) + j.val = 2 * d - 1 := by omega
    have hodd : (-1 : ℂ) ^ (2 * d - 1) = -1 := by
      rw [show 2 * d - 1 = 2 * (d - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hmul : (-1 : ℂ) ^ (2 * d - 1 - j.val) * (-1 : ℂ) ^ j.val = -1 := by
      rw [← pow_add, hsum, hodd]
    have hsq : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℂ) ^ (2 * d - 1 - j.val)
        = (-1 : ℂ) ^ (2 * d - 1 - j.val) * ((-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val) := by rw [hsq, mul_one]
      _ = ((-1 : ℂ) ^ (2 * d - 1 - j.val) * (-1 : ℂ) ^ j.val) * (-1 : ℂ) ^ j.val := by ring
      _ = -(-1 : ℂ) ^ j.val := by rw [hmul]; ring
  have hneg : ∀ k : ℤ, f (-k) = -f k := fun k => by
    have hrev_eq : ∀ j : Fin (2 * d), 2 * d - 1 - (2 * d - 1 - j.val) = j.val :=
      fun j => by have := j.isLt; omega
    let rev : Fin (2 * d) ≃ Fin (2 * d) :=
      ⟨fun j => ⟨2 * d - 1 - j.val, by have := j.isLt; omega⟩,
       fun j => ⟨2 * d - 1 - j.val, by have := j.isLt; omega⟩,
       fun j => Fin.ext (hrev_eq j), fun j => Fin.ext (hrev_eq j)⟩
    show ∑ j, _ = -∑ j, _
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv rev _ _ fun j => by
      have hα : α (rev j) = 2 * Real.pi - α j := hrev_α j
      have hsin : Real.sin (α (rev j) / 2) ^ 2 = Real.sin (α j / 2) ^ 2 := by
        rw [show α (rev j) / 2 = Real.pi - α j / 2 by rw [hα]; ring, Real.sin_pi_sub]
      have hexp : Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (α j : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (α (rev j) : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-k, ?_⟩
        rw [hα]; push_cast; ring
      rw [hsin, hexp, show (-1 : ℂ) ^ (rev j).val = -(-1 : ℂ) ^ j.val from hrev_sign j]
      ring
  have hf0 : f 0 = 0 := by
    have h := hneg 0
    simp only [neg_zero] at h
    have h2 : (2 : ℂ) * f 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Second-difference identity: `f (k + 1) - 2 f k + f (k - 1) = -4 ∑ (-1)^j exp (I k α_j)`.
  have hdiff2 : ∀ k : ℤ,
      f (k + 1) - 2 * f k + f (k - 1) =
        -4 * ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
          Complex.exp (Complex.I * (k : ℂ) * (α j : ℂ)) := by
    intro k
    dsimp only [f]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htrig : Complex.exp (Complex.I * (α j : ℂ)) - 2 +
        Complex.exp (-(Complex.I * (α j : ℂ))) = -4 * ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (α j : ℂ)) =
          Complex.cos (α j) + Complex.I * Complex.sin (α j) := by
        simpa [mul_comm] using Complex.exp_mul_I (α j : ℂ)
      have h2 : Complex.exp (-(Complex.I * (α j : ℂ))) =
          Complex.cos (α j) - Complex.I * Complex.sin (α j) := by
        rw [show -(Complex.I * (α j : ℂ)) = (-(α j : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      rw [h1, h2]
      have hcos : Real.cos (α j) = 1 - 2 * Real.sin (α j / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (α j / 2)
        have hpyth := Real.sin_sq_add_cos_sq (α j / 2)
        rw [show α j = 2 * (α j / 2) by ring, h2]
        rw [show 2 * (α j / 2) / 2 = α j / 2 by ring]
        nlinarith
      have hcosC : Complex.cos (α j : ℂ) = 1 - 2 * ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, hcos]; push_cast; ring
      rw [hcosC]; ring
    have he1 : Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (α j : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (α j : ℂ)) * Complex.exp (Complex.I * (α j : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (α j : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (α j : ℂ)) * Complex.exp (-(Complex.I * (α j : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he1, he2]
    have hsn := hsin_ne j
    field_simp [hsn]
    rw [show (Real.sin (α j / 2) ^ 2 : ℝ) = Real.sin (α j / 2) ^ 2 from rfl] at htrig
    rw [htrig]; push_cast; ring
  -- Key exponential identity: `(-1)^j = -I * exp (I * d * α_j)`.
  have hsign_exp : ∀ j : Fin (2 * d),
      (-1 : ℂ) ^ j.val = -Complex.I * Complex.exp (Complex.I * (d : ℂ) * (α j : ℂ)) := by
    intro j
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have harg : Complex.I * (d : ℂ) * (α j : ℂ) =
        ((j.val : ℂ) * (Real.pi * Complex.I)) + (Real.pi / 2) * Complex.I := by
      dsimp only [α]; push_cast; field_simp [hd']
    rw [harg, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring_nf; simp [Complex.I_sq]
  -- Evaluate the geometric sum for `1 ≤ k ≤ d - 1` (gives `0`) and `k = d` (gives `2 * d * I`).
  have hgeom_zero : ∀ k : ℕ, 1 ≤ k → k ≤ d - 1 →
      ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
        Complex.exp (Complex.I * (k : ℂ) * (α j : ℂ)) = 0 := by
    intro k hk1 hk2
    set ζ := Complex.exp (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (d : ℂ)))
    have hrewrite : ∀ j : Fin (2 * d),
        (-1 : ℂ) ^ j.val * Complex.exp (Complex.I * (k : ℂ) * (α j : ℂ)) =
          (-Complex.I * Complex.exp (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (2 * (d : ℂ))))) *
            ζ ^ j.val := fun j => by
      rw [hsign_exp j, mul_assoc, ← Complex.exp_add,
        show ζ ^ j.val = Complex.exp ((j.val : ℂ) * (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (d : ℂ)))) from
          (Complex.exp_nat_mul _ j.val).symm,
        show -Complex.I * Complex.exp (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (2 * (d : ℂ)))) *
            Complex.exp ((j.val : ℂ) * (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (d : ℂ)))) =
          -Complex.I * (Complex.exp (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (2 * (d : ℂ)))) *
            Complex.exp ((j.val : ℂ) * (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (d : ℂ))))) by ring,
        ← Complex.exp_add]
      congr 2; dsimp only [α]; push_cast; ring
    simp_rw [hrewrite, ← Finset.mul_sum]
    have hζ_pow : ζ ^ (2 * d) = 1 := by
      rw [← Complex.exp_nat_mul]
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [show ((2 * d : ℕ) : ℂ) * (Complex.I * ((k + d : ℕ) : ℂ) * (Real.pi / (d : ℂ))) =
          ((k + d : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hd']]
      exact Complex.exp_nat_mul_two_pi_mul_I (k + d)
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have heqC : ((k + d : ℕ) : ℂ) = (2 * n : ℤ) * (d : ℂ) := by
        have := congrArg (fun z : ℂ => z * (d : ℂ) / (Real.pi * Complex.I)) hn
        field_simp [hd', hpi, hI] at this
        push_cast at this ⊢; linear_combination this
      have heq : (k + d : ℤ) = 2 * n * d := by exact_mod_cast heqC
      have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
      have hk1Z : (1 : ℤ) ≤ k := by exact_mod_cast hk1
      have hk2Z : (k : ℤ) ≤ d - 1 := by omega
      by_cases hn0 : n ≤ 0
      · nlinarith
      · have hn1 : 1 ≤ n := by omega
        nlinarith
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) (2 * d), geom_sum_eq hζ_ne, hζ_pow, sub_self,
      zero_div, mul_zero]
  -- By induction, `f k = k * f 1` for all `0 ≤ k ≤ d`.
  have hlin : ∀ k : ℕ, k ≤ d → f (k : ℤ) = (k : ℂ) * f 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simpa using hf0
      | 1 => simp
      | k + 2 =>
        have hstep := hdiff2 ((k + 1 : ℕ) : ℤ)
        rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at hstep
        have hzero := hgeom_zero (k + 1) (by omega) (by omega)
        rw [show (∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
            Complex.exp (Complex.I * (((k + 1 : ℕ) : ℤ) : ℂ) * (α j : ℂ))) = 0 by
              convert hzero using 2, mul_zero] at hstep
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih k (by omega) (by omega)
        rw [ih1, ih0] at hstep
        push_cast at hstep ⊢
        linear_combination hstep
  -- Symmetry `f (d + 1) = f (d - 1)` together with `hdiff2 d` pins `f 1 = 4 * d * I`.
  have hf_dp1 : f ((d : ℤ) + 1) = f ((d : ℤ) - 1) := by
    have hshift : ∀ k : ℤ, f (2 * (d : ℤ) - k) = -f (-k) := fun k => by
      dsimp only [f]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg : Complex.I * ((2 * (d : ℤ) - k : ℤ) : ℂ) * (α j : ℂ) =
          Complex.I * ((-k : ℤ) : ℂ) * (α j : ℂ) + ((2 * j.val + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        dsimp only [α]; push_cast; field_simp [hd']; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
        show (-1 : ℂ) ^ (2 * j.val + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      ring
    rw [show (d : ℤ) + 1 = 2 * (d : ℤ) - ((d : ℤ) - 1) by ring, hshift, hneg, neg_neg]
  have hd_step := hdiff2 (d : ℤ)
  have hd_sum : ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
      Complex.exp (Complex.I * (d : ℂ) * (α j : ℂ)) = 2 * (d : ℂ) * Complex.I := by
    have hterm : ∀ j : Fin (2 * d),
        (-1 : ℂ) ^ j.val * Complex.exp (Complex.I * (d : ℂ) * (α j : ℂ)) = Complex.I := fun j => by
      rw [hsign_exp j]
      have hsq : Complex.exp (Complex.I * (d : ℂ) * (α j : ℂ)) *
          Complex.exp (Complex.I * (d : ℂ) * (α j : ℂ)) = -1 := by
        rw [← Complex.exp_add]
        have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        rw [show Complex.I * (d : ℂ) * (α j : ℂ) + Complex.I * (d : ℂ) * (α j : ℂ) =
            ((2 * j.val + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) by
          dsimp only [α]; push_cast; field_simp [hd']; ring,
          Complex.exp_nat_mul, Complex.exp_pi_mul_I,
          show (-1 : ℂ) ^ (2 * j.val + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
      linear_combination -Complex.I * hsq
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hf_dp1, show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, hlin (d - 1) (by omega),
    hlin d (le_refl d)] at hd_step
  have hd_sum' : ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
      Complex.exp (Complex.I * ((d : ℤ) : ℂ) * (α j : ℂ)) = 2 * (d : ℂ) * Complex.I := by
    simpa using hd_sum
  rw [hd_sum'] at hd_step
  have hf1 : f 1 = 4 * (d : ℂ) * Complex.I := by
    rw [Nat.cast_sub hd, Nat.cast_one] at hd_step
    linear_combination -hd_step / 2
  -- Conclude for all `-d ≤ m ≤ d`.
  change f m = _
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0
    have hmd : m ≤ d := by exact_mod_cast (le_of_abs_le hm)
    rw [hlin m hmd, hf1]; push_cast; ring
  · have hpos : 0 ≤ -m := by omega
    lift -m to ℕ using hpos with k hk
    have hkd : k ≤ d := by
      have := neg_le_of_abs_le hm
      omega
    have hm_eq : m = -(k : ℤ) := by omega
    rw [hm_eq, hneg, hlin k hkd, hf1]; push_cast; ring

/-- Weight normalization for Riesz interpolation: `∑_{j=0}^{2d-1} 1 / sin^2 (α_j / 2) = 4 * d^2`. -/
private theorem riesz_weight_sum {d : ℕ} (hd : 0 < d) :
    let α : Fin (2 * d) → ℝ := fun j => ((2 * j.val + 1 : ℝ) * Real.pi) / (2 * (d : ℝ))
    (∑ j : Fin (2 * d), (1 : ℝ) / Real.sin (α j / 2) ^ 2) = 4 * (d : ℝ) ^ 2 := by
  intro α
  have h := riesz_trig_sum hd (d : ℤ) (by simp)
  have hterm : ∀ j : Fin (2 * d),
      (-1 : ℂ) ^ j.val * Complex.exp (Complex.I * ((d : ℤ) : ℂ) * (α j : ℂ)) /
        ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) =
      Complex.I * (((1 : ℝ) / Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := fun j => by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have harg : Complex.I * ((d : ℤ) : ℂ) * (α j : ℂ) =
        ((j.val : ℂ) * (Real.pi * Complex.I)) + (Real.pi / 2) * Complex.I := by
      dsimp only [α]; push_cast; field_simp [hd']
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
      Complex.exp_pi_div_two_mul_I]
    have hsq : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsin_sq : ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have hsin_pos : 0 < Real.sin (α j / 2) := Real.sin_pos_of_pos_of_lt_pi
        (by
          have hd' : (0 : ℝ) < d := by positivity
          have hj' : (0 : ℝ) < (2 * j.val + 1 : ℝ) := by positivity
          dsimp only [α]; positivity)
        (by have hj : (2 * j.val + 1 : ℝ) < 4 * d := by
              have := j.isLt; exact_mod_cast (by omega : 2 * j.val + 1 < 4 * d)
            have hd' : (0 : ℝ) < d := by positivity
            dsimp only [α]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      exact_mod_cast (pow_pos hsin_pos 2).ne'
    calc (-1 : ℂ) ^ j.val * ((-1 : ℂ) ^ j.val * Complex.I) / ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)
        = ((-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val) * Complex.I / ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by
          ring
      _ = Complex.I / ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by rw [hsq, one_mul]
      _ = Complex.I * (((1 : ℝ) / Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hsum_eq : (∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
        Complex.exp (Complex.I * ((d : ℤ) : ℂ) * (α j : ℂ)) /
        ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)) =
      Complex.I * ∑ j : Fin (2 * d), (((1 : ℝ) / Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  have h' : Complex.I * ∑ j : Fin (2 * d), (((1 : ℝ) / Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) =
      (4 : ℂ) * (d : ℂ) * ((d : ℤ) : ℂ) * Complex.I := hsum_eq.symm.trans h
  have hI := congrArg (fun z : ℂ => (z / Complex.I).re) h'
  have hIs : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [mul_div_cancel_left₀ _ hIs, mul_div_cancel_right₀ _ hIs] at hI
  rw [show (∑ j : Fin (2 * d), (((1 : ℝ) / Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)) =
      ((∑ j : Fin (2 * d), (1 : ℝ) / Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) by push_cast; rfl] at hI
  have hre_rhs : ((4 : ℂ) * (d : ℂ) * ((d : ℤ) : ℂ)).re = 4 * (d : ℝ) ^ 2 := by
    rw [show (4 : ℂ) * (d : ℂ) * ((d : ℤ) : ℂ) = ((4 * (d : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [Complex.ofReal_re, hre_rhs] at hI
  exact hI

/-- Bernstein's inequality via Riesz interpolation. Any complex trigonometric polynomial
`h θ = ∑ m ∈ Icc (-d) d, a m * exp (I * m * θ)` bounded by `M` satisfies `‖h' θ‖ ≤ d * M`. -/
private theorem trigPoly_deriv_norm_le {d : ℕ} (a : ℤ → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ θ : ℝ, ‖∑ m ∈ Icc (-(d : ℤ)) d, a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ M)
    (θ : ℝ) :
    ‖∑ m ∈ Icc (-(d : ℤ)) d, (Complex.I * (m : ℂ) * a m) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ (d : ℝ) * M := by
  by_cases hd : d = 0
  · subst hd
    simp only [Nat.cast_zero, neg_zero, Icc_self, Finset.sum_singleton, Int.cast_zero, mul_zero,
      zero_mul, norm_zero, le_refl]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let α : Fin (2 * d) → ℝ := fun j => ((2 * j.val + 1 : ℝ) * Real.pi) / (2 * (d : ℝ))
  let h : ℝ → ℂ := fun t => ∑ m ∈ Icc (-(d : ℤ)) d, a m * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))
  have hriesz : (∑ m ∈ Icc (-(d : ℤ)) d, (Complex.I * (m : ℂ) * a m) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin (2 * d),
        (-1 : ℂ) ^ j.val * h (θ + α j) / ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by
    dsimp only [h]
    rw [Finset.mul_sum]
    conv_rhs =>
      arg 2; ext j
      rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_abs : |m| ≤ (d : ℤ) := abs_le.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2⟩
    have hpull :
        ∑ j : Fin (2 * d), ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ j.val *
              (a m * Complex.exp (Complex.I * (m : ℂ) * ((θ + α j : ℝ) : ℂ))) /
              ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)) =
          ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) *
            (a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) *
            ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.val *
              Complex.exp (Complex.I * (m : ℂ) * (α j : ℂ)) /
              ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((θ + α j : ℝ) : ℂ) = (θ : ℂ) + (α j : ℂ) by push_cast; rfl,
        mul_add, Complex.exp_add]
      ring
    rw [hpull, riesz_trig_sum hd_pos m hm_abs]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    push_cast; field_simp [hd']
  rw [hriesz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / (4 * (d : ℝ))) * ‖∑ j : Fin (2 * d),
          (-1 : ℂ) ^ j.val * h (θ + α j) / ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)‖
      ≤ (1 / (4 * (d : ℝ))) * ∑ j : Fin (2 * d),
          ‖(-1 : ℂ) ^ j.val * h (θ + α j) / ((Real.sin (α j / 2) ^ 2 : ℝ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (4 * (d : ℝ))) * ∑ j : Fin (2 * d), M * ((1 : ℝ) / Real.sin (α j / 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_one_div]
        exact div_le_div_of_nonneg_right (hbound (θ + α j)) (sq_nonneg _)
    _ = (1 / (4 * (d : ℝ))) * (M * (4 * (d : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum, riesz_weight_sum hd_pos]
    _ = (d : ℝ) * M := by
        have hd' : (d : ℝ) ≠ 0 := by positivity
        field_simp [hd']

/-- Every real polynomial `p` composed with `R * (1 - cos θ) / 2` expands as a trigonometric
polynomial of degree at most `p.natDegree`. -/
private theorem poly_comp_cos_trig_repr (p : ℝ[X]) (R : ℝ) :
    ∃ a : ℤ → ℂ, ∀ θ : ℝ,
      ((p.eval (R * (1 - Real.cos θ) / 2) : ℝ) : ℂ) =
        ∑ m ∈ Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ),
          a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  have hpow : ∀ (k : ℕ), ∃ a : ℤ → ℂ, ∀ θ : ℝ,
      (((R * (1 - Real.cos θ) / 2 : ℝ) : ℂ) ^ k) =
        ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m => if m = 0 then 1 else 0, fun θ => ?_⟩
      simp
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      let a' : ℤ → ℂ := fun m => if m ∈ Icc (-(k : ℤ)) k then a m else 0
      refine ⟨fun m => ((R / 2 : ℝ) : ℂ) * (a' m - (1 / 2 : ℂ) * a' (m - 1) - (1 / 2 : ℂ) * a' (m + 1)),
        fun θ => ?_⟩
      have hcos : ((1 - Real.cos θ : ℝ) : ℂ) =
          1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
            (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) := by
        have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
            Complex.cos θ + Complex.I * Complex.sin θ := by
          simpa [mul_comm] using Complex.exp_mul_I (θ : ℂ)
        have h2 : Complex.exp (-(Complex.I * (θ : ℂ))) =
            Complex.cos θ - Complex.I * Complex.sin θ := by
          rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
            Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
        rw [h1, h2]; push_cast; ring
      rw [pow_succ, ha θ]
      have hfac : ((R * (1 - Real.cos θ) / 2 : ℝ) : ℂ) =
          ((R / 2 : ℝ) : ℂ) * (1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
            (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) := by
        have hR : ((R * (1 - Real.cos θ) / 2 : ℝ) : ℂ) =
            ((R / 2 : ℝ) : ℂ) * ((1 - Real.cos θ : ℝ) : ℂ) := by push_cast; ring
        rw [hR, hcos]
      rw [hfac]
      have hsum_a' : ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
          ∑ m ∈ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
            a' m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
        symm
        have hsub : Icc (-(k : ℤ)) (k : ℤ) ⊆ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) :=
          Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun m hm => by simp only [a', ite_eq_left hm]
        · intro m _ hm; simp only [a', ite_eq_right hm, zero_mul]
      have hshift_p : ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m *
            (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) =
          ∑ m ∈ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
            a' (m - 1) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
        have himg : ∑ m ∈ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
              a' (m - 1) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
            ∑ m ∈ (Icc (-(k : ℤ)) (k : ℤ)).image (· + 1),
              a' (m - 1) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
          symm
          refine Finset.sum_subset (fun m hm => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega,
              by have := (Finset.mem_Icc.mp hx).2; omega⟩) fun m _ hm => ?_
          have hnot : m - 1 ∉ Icc (-(k : ℤ)) (k : ℤ) := fun hmem =>
            hm (Finset.mem_image.mpr ⟨m - 1, hmem, by omega⟩)
          simp only [a', ite_eq_right hnot, zero_mul]
        rw [himg, Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [add_sub_cancel_right, a', ite_eq_left hm, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hshift_m : ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m *
            (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) =
          ∑ m ∈ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
            a' (m + 1) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
        have himg : ∑ m ∈ Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ),
              a' (m + 1) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
            ∑ m ∈ (Icc (-(k : ℤ)) (k : ℤ)).image (· - 1),
              a' (m + 1) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
          symm
          refine Finset.sum_subset (fun m hm => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hx).1; omega,
              by have := (Finset.mem_Icc.mp hx).2; omega⟩) fun m _ hm => ?_
          have hnot : m + 1 ∉ Icc (-(k : ℤ)) (k : ℤ) := fun hmem =>
            hm (Finset.mem_image.mpr ⟨m + 1, hmem, by omega⟩)
          simp only [a', ite_eq_right hnot, zero_mul]
        rw [himg, Finset.sum_image (fun _ _ _ _ h => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [sub_add_cancel, a', ite_eq_left hm, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [mul_comm]
      calc ((R / 2 : ℝ) : ℂ) * (1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
              (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) *
            (∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
          = ((R / 2 : ℝ) : ℂ) *
              ((∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) -
                (1 / 2 : ℂ) * (∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m *
                  (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)))) -
                (1 / 2 : ℂ) * (∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m *
                  (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))))) := by
              have hA : (∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) *
                  Complex.exp (Complex.I * (θ : ℂ)) =
                  ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m *
                    (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
              have hB : (∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) *
                  Complex.exp (-(Complex.I * (θ : ℂ))) =
                  ∑ m ∈ Icc (-(k : ℤ)) (k : ℤ), a m *
                    (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ)))) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
              linear_combination -((R / 2 : ℝ) : ℂ) * (1 / 2 : ℂ) * hA -
                ((R / 2 : ℝ) : ℂ) * (1 / 2 : ℂ) * hB
        _ = _ := by
              rw [hsum_a', hshift_p, hshift_m]
              simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
  choose ap hap using hpow
  let a_pad : ℕ → ℤ → ℂ := fun k m => if m ∈ Icc (-(k : ℤ)) (k : ℤ) then ap k m else 0
  refine ⟨fun m => ∑ k ∈ range (p.natDegree + 1), (p.coeff k : ℂ) * a_pad k m, fun θ => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, Complex.ofReal_pow, hap, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hsub : Icc (-(k : ℤ)) (k : ℤ) ⊆ Icc (-(p.natDegree : ℤ)) (p.natDegree : ℤ) :=
    Icc_subset_Icc (by omega) (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm => by simp only [a_pad, ite_eq_left hm]; ring
  · intro m _ hm; simp only [a_pad, ite_eq_right hm, mul_zero, zero_mul]

/-- Elementary sine lower bound: `sin x ≥ (5 / 6) * x` for all `x ∈ [0, 1]`. -/
private theorem sin_ge_five_sixths_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (5 / 6 : ℝ) * x ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := by
    intro t ht
    have hmono : MonotoneOn (fun u => u - Real.sin u) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ => by
        have hd : HasDerivAt (fun v : ℝ => v - Real.sin v) (1 - Real.cos u) u :=
          (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)
        rw [hd.deriv]
        exact sub_nonneg.mpr (Real.cos_le_one u)
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simp at h0; linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hmono : MonotoneOn (fun u => Real.cos u - (1 - u ^ 2 / 2)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu => by
        have hu0 : 0 ≤ u := by
          rw [interior_Ici] at hu; exact le_of_lt hu
        have hd : HasDerivAt (fun v : ℝ => Real.cos v - (1 - v ^ 2 / 2)) (u - Real.sin u) u := by
          have := (Real.hasDerivAt_cos u).sub ((hasDerivAt_const u (1 : ℝ)).sub
            ((hasDerivAt_pow 2 u).div_const 2))
          convert this using 1; ring
        rw [hd.deriv]
        exact sub_nonneg.mpr (h1 u hu0)
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simp at this
    linarith
  have hmono : MonotoneOn (fun u => Real.sin u - (u - u ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu => by
      have hu0 : 0 ≤ u := by
        rw [interior_Ici] at hu; exact le_of_lt hu
      have hd : HasDerivAt (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6))
          (Real.cos u - (1 - u ^ 2 / 2)) u := by
        have h1' : HasDerivAt (fun v : ℝ => Real.sin v - (v - v ^ 3 / 6))
            (Real.cos u - (1 - (3 * u ^ 2) / 6)) u :=
          (Real.hasDerivAt_sin u).sub ((hasDerivAt_id u).sub
            (by simpa using (hasDerivAt_pow 3 u).div_const 6))
        exact h1'.congr_deriv (by ring)
      rw [hd.deriv]
      exact sub_nonneg.mpr (h2 u hu0)
  have h3 := hmono (Set.mem_Ici.mpr (le_refl 0)) hx0 hx0
  simp at h3
  have hcube : x ^ 3 ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hx1 hx0]
  linarith

/-- Derivative of a complex trigonometric polynomial `∑_{m=-d}^d c m exp (I m θ)`. -/
private theorem hasDerivAt_trigPoly {d : ℕ} (c : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ m ∈ Icc (-(d : ℤ)) d,
        c m * Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)))
      (∑ m ∈ Icc (-(d : ℤ)) d,
        (Complex.I * (m : ℂ) * c m) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ :=
  HasDerivAt.fun_sum fun m _ => by
    have hid : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ))
        (Complex.I * (m : ℂ)) θ := by
      have := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      exact this.congr_deriv (by simp)
    have hexp := ((Complex.hasDerivAt_exp _).comp θ hid).const_mul (c m)
    exact hexp.congr_deriv (by ring)

/-- Real second-derivative Taylor bound at `0`: if `hr' 0 = 0` and `|hr'' θ| ≤ B` for `θ ≥ 0`,
then `|hr θ - hr 0| ≤ (B / 2) * θ ^ 2` for all `θ ≥ 0`. -/
private theorem abs_sub_le_half_sq_of_second_deriv {hr h1 h2 : ℝ → ℝ} {B : ℝ}
    (hd1 : ∀ θ, HasDerivAt hr (h1 θ) θ)
    (hd2 : ∀ θ, HasDerivAt h1 (h2 θ) θ)
    (hz : h1 0 = 0)
    (hB : ∀ θ, 0 ≤ θ → |h2 θ| ≤ B)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    |hr θ - hr 0| ≤ (B / 2) * θ ^ 2 := by
  have h1_le : ∀ u : ℝ, 0 ≤ u → |h1 u| ≤ B * u := fun u hu => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h1) (f' := h2) (s := Set.Ici 0) (C := B)
      (fun v _ => (hd2 v).hasDerivWithinAt)
      (fun v hv => by simpa [Real.norm_eq_abs] using hB v hv)
      (convex_Ici 0) (Set.mem_Ici.mpr (le_refl 0)) hu
    simpa [hz, Real.norm_eq_abs, abs_of_nonneg hu] using hmvt
  have hcont : Continuous hr :=
    continuous_iff_continuousAt.mpr fun t => (hd1 t).continuousAt
  have hupper : MonotoneOn (fun u => (B / 2) * u ^ 2 - (hr u - hr 0)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_const.mul (continuous_pow 2)).sub (hcont.sub continuous_const) |>.continuousOn)
      (fun u _ => (((hasDerivAt_pow 2 u).const_mul (B / 2)).sub
        ((hd1 u).sub_const (hr 0))).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu0 : 0 ≤ u := by rw [interior_Ici] at hu; exact le_of_lt hu
        have hd : HasDerivAt (fun v => (B / 2) * v ^ 2 - (hr v - hr 0)) (B * u - h1 u) u :=
          (((hasDerivAt_pow 2 u).const_mul (B / 2)).sub ((hd1 u).sub_const (hr 0))).congr_deriv
            (by ring)
        rw [hd.deriv]
        linarith [(abs_le.mp (h1_le u hu0)).2])
  have hlower : MonotoneOn (fun u => (B / 2) * u ^ 2 + (hr u - hr 0)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_const.mul (continuous_pow 2)).add (hcont.sub continuous_const) |>.continuousOn)
      (fun u _ => (((hasDerivAt_pow 2 u).const_mul (B / 2)).add
        ((hd1 u).sub_const (hr 0))).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu0 : 0 ≤ u := by rw [interior_Ici] at hu; exact le_of_lt hu
        have hd : HasDerivAt (fun v => (B / 2) * v ^ 2 + (hr v - hr 0)) (B * u + h1 u) u :=
          (((hasDerivAt_pow 2 u).const_mul (B / 2)).add ((hd1 u).sub_const (hr 0))).congr_deriv
            (by ring)
        rw [hd.deriv]
        linarith [(abs_le.mp (h1_le u hu0)).1])
  have hu := hupper (Set.mem_Ici.mpr (le_refl 0)) hθ hθ
  have hl := hlower (Set.mem_Ici.mpr (le_refl 0)) hθ hθ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self,
    add_zero] at hu hl
  rw [abs_le]; constructor <;> linarith

/-- **Zhandry polynomial-method step bound.** Any real polynomial `p` of degree at most `d`
satisfying `0 ≤ p.eval t ≤ 1` for all `t ∈ [0, 1 / δ]` (with `0 < δ ≤ 1`) obeys
`|p.eval 1 - p.eval 0| ≤ (3 / 2) * d ^ 2 * δ`. -/
theorem poly_step_bound_of_bounded {p : ℝ[X]} {d : ℕ} {δ : ℝ}
    (hdeg : p.natDegree ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / δ → 0 ≤ p.eval t ∧ p.eval t ≤ 1) :
    |p.eval 1 - p.eval 0| ≤ (3 / 2 : ℝ) * (d : ℝ) ^ 2 * δ := by
  by_cases hd0 : d = 0
  · subst hd0
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hconst]; simp
  by_cases hδ_big : (1 / 4 : ℝ) ≤ δ
  · by_cases hd1 : d = 1
    · subst hd1
      have hlin : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
        ext n; cases n with
        | zero => simp
        | succ n => cases n with
          | zero => simp
          | succ n =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]
      have h0 := hbound 0 (le_refl 0) (by positivity)
      have hR := hbound (1 / δ) (by positivity) (le_refl _)
      rw [hlin] at h0 hR ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_zero, add_zero, mul_one] at h0 hR ⊢
      have habs : |p.coeff 1 * (1 / δ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [show p.coeff 0 + p.coeff 1 - p.coeff 0 = p.coeff 1 by ring]
      have h1 : |p.coeff 1| ≤ δ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / δ)] at habs
        calc |p.coeff 1| = |p.coeff 1| * (1 / δ) * δ := by field_simp [hδ.ne']
          _ ≤ 1 * δ := mul_le_mul_of_nonneg_right habs hδ.le
          _ = δ := one_mul δ
      nlinarith
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      have h0 := hbound 0 (le_refl 0) (by positivity)
      have h1 := hbound 1 (by norm_num) ((one_le_div hδ).mpr hδ1)
      have habs : |p.eval 1 - p.eval 0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith
  -- Main regime `0 < δ < 1 / 4`: lift to `h θ = 2 * p(R * (1 - cos θ) / 2) - 1` on `ℝ`.
  push Not at hδ_big
  set R : ℝ := 1 / δ
  have hR_pos : 0 < R := by positivity
  let q : ℝ[X] := Polynomial.C 2 * p - Polynomial.C 1
  have hq_deg : q.natDegree ≤ d := by
    calc q.natDegree
        ≤ max (Polynomial.C 2 * p).natDegree (Polynomial.C 1 : ℝ[X]).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ d := max_le (Polynomial.natDegree_C_mul_le _ _ |>.trans hdeg) (by simp)
  obtain ⟨a, ha⟩ := poly_comp_cos_trig_repr q R
  let a_pad : ℤ → ℂ := fun m => if m ∈ Icc (-(q.natDegree : ℤ)) q.natDegree then a m else 0
  let a1 : ℤ → ℂ := fun m => Complex.I * (m : ℂ) * a_pad m
  let a2 : ℤ → ℂ := fun m => Complex.I * (m : ℂ) * a1 m
  let hr : ℝ → ℝ := fun θ => q.eval (R * (1 - Real.cos θ) / 2)
  let h1 : ℝ → ℝ := fun θ => (∑ m ∈ Icc (-(d : ℤ)) d, a1 m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).re
  let h2 : ℝ → ℝ := fun θ => (∑ m ∈ Icc (-(d : ℤ)) d, a2 m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).re
  have hh_eq : ∀ θ : ℝ,
      (∑ m ∈ Icc (-(d : ℤ)) d, a_pad m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        ((hr θ : ℝ) : ℂ) := fun θ => by
    rw [show ((hr θ : ℝ) : ℂ) = _ from ha θ]
    have hsub : Icc (-(q.natDegree : ℤ)) (q.natDegree : ℤ) ⊆ Icc (-(d : ℤ)) (d : ℤ) :=
      Icc_subset_Icc (by omega) (by omega)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun m hm => by simp only [a_pad, ite_eq_left hm]
    · intro m _ hm; simp only [a_pad, ite_eq_right hm, zero_mul]
  have hh_bound : ∀ θ : ℝ,
      ‖∑ m ∈ Icc (-(d : ℤ)) d, a_pad m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ 1 := fun θ => by
    rw [hh_eq θ, Complex.norm_real, Real.norm_eq_abs]
    have ht0 : 0 ≤ R * (1 - Real.cos θ) / 2 := by
      have := Real.cos_le_one θ; positivity
    have ht1 : R * (1 - Real.cos θ) / 2 ≤ R := by
      have := Real.neg_one_le_cos θ; nlinarith
    have hb := hbound _ ht0 ht1
    simp only [hr, q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    rw [abs_le]; constructor <;> linarith
  have hh'_bound : ∀ θ : ℝ,
      ‖∑ m ∈ Icc (-(d : ℤ)) d, a1 m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ (d : ℝ) := by
    intro θ; simpa [a1] using trigPoly_deriv_norm_le a_pad (by norm_num) hh_bound θ
  have hh''_bound : ∀ θ : ℝ,
      ‖∑ m ∈ Icc (-(d : ℤ)) d, a2 m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ ≤ (d : ℝ) ^ 2 := by
    intro θ
    have := trigPoly_deriv_norm_le a1 (by positivity) hh'_bound θ
    simpa [a2, sq] using this
  have hderiv_hr : ∀ θ : ℝ, HasDerivAt hr (h1 θ) θ := fun θ => by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_trigPoly (d := d) a_pad θ)
    simpa only [Function.comp_def, Complex.reCLM_apply, hh_eq, Complex.ofReal_re, h1, a1] using hre
  have hderiv_h1 : ∀ θ : ℝ, HasDerivAt h1 (h2 θ) θ := fun θ => by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_trigPoly (d := d) a1 θ)
    simpa only [Function.comp_def, Complex.reCLM_apply, h1, h2, a2] using hre
  have hh1_zero : h1 0 = 0 := by
    have hg : HasDerivAt (fun t : ℝ => R * (1 - Real.cos t) / 2) (R * Real.sin 0 / 2) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).const_mul R).div_const 2).congr_deriv
        (by ring)
    have hchain := (q.hasDerivAt _).comp 0 hg
    simpa [Real.sin_zero] using (hderiv_hr 0).unique hchain
  -- Choose `φ₀ ∈ [0, 1]` with `sin φ₀ = √δ`, set `θ₀ = 2 * φ₀` so `R * (1 - cos θ₀) / 2 = 1`.
  have hsqrt_le : Real.sqrt δ ≤ Real.sin 1 := by
    have h1' : Real.sqrt δ < 1 / 2 := by
      have hs : Real.sqrt δ < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hδ.le hδ_big
      have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have h2' : (5 / 6 : ℝ) ≤ Real.sin 1 := by simpa using sin_ge_five_sixths_mul (by norm_num) (le_refl 1)
    linarith
  have hmem : Real.sqrt δ ∈ Set.Icc (Real.sin 0) (Real.sin 1) :=
    ⟨by rw [Real.sin_zero]; exact Real.sqrt_nonneg δ, hsqrt_le⟩
  obtain ⟨φ₀, hφ₀_mem, hφ₀_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    Real.continuous_sin.continuousOn hmem
  have hφ₀_bound : φ₀ ≤ (6 / 5 : ℝ) * Real.sqrt δ := by
    have := sin_ge_five_sixths_mul hφ₀_mem.1 hφ₀_mem.2
    rw [hφ₀_eq] at this; linarith
  let θ₀ : ℝ := 2 * φ₀
  have hθ₀_eval : R * (1 - Real.cos θ₀) / 2 = 1 := by
    have hcos : 1 - Real.cos (2 * φ₀) = 2 * Real.sin φ₀ ^ 2 := by
      have := Real.cos_two_mul φ₀
      have hpyth := Real.sin_sq_add_cos_sq φ₀
      linarith
    rw [show θ₀ = 2 * φ₀ from rfl, hcos, hφ₀_eq, Real.sq_sqrt hδ.le]
    dsimp only [R]; field_simp [hδ.ne']
  have hθ₀_sq : θ₀ ^ 2 ≤ (144 / 25 : ℝ) * δ := by
    have h1' : θ₀ ≤ (12 / 5 : ℝ) * Real.sqrt δ := by dsimp only [θ₀]; linarith
    have h2' : 0 ≤ θ₀ := by dsimp only [θ₀]; linarith [hφ₀_mem.1]
    have h3' : θ₀ ^ 2 ≤ ((12 / 5 : ℝ) * Real.sqrt δ) ^ 2 := by nlinarith
    have h4' : ((12 / 5 : ℝ) * Real.sqrt δ) ^ 2 = (144 / 25 : ℝ) * δ := by
      rw [mul_pow, Real.sq_sqrt hδ.le]; norm_num
    linarith
  have hdiff := abs_sub_le_half_sq_of_second_deriv hderiv_hr hderiv_h1 hh1_zero
    (fun u _ => (Complex.abs_re_le_norm _).trans (hh''_bound u))
    (show 0 ≤ θ₀ by dsimp only [θ₀]; linarith [hφ₀_mem.1])
  have hhr_diff : hr θ₀ - hr 0 = 2 * (p.eval 1 - p.eval 0) := by
    dsimp only [hr, q]
    rw [hθ₀_eval, Real.cos_zero]
    simp only [sub_self, mul_zero, zero_div, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C]
    ring
  rw [hhr_diff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hdiff
  nlinarith [sq_nonneg (d : ℝ)]

/-- Product distribution on `X → Y` sampling each coordinate `f x` independently and uniformly
from the good set `{y : Y | ¬ Bad x y}`. -/
noncomputable def goodCoinsPMF {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (Bad : X → Y → Prop) [DecidableRel Bad]
    (hgood : ∀ x : X, (univ.filter fun y : Y => ¬ Bad x y).Nonempty) : PMF (X → Y) :=
  pmfPi fun x =>
    let G := univ.filter fun y : Y => ¬ Bad x y
    PMF.ofFintype (fun y => if ¬ Bad x y then (G.card : ℝ≥0∞)⁻¹ else 0) <| by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hgood x).card_ne_zero)
          (ENNReal.natCast_ne_top _)]

/-- Parameterized family of coordinate distributions interpolating between `goodCoinsPMF Bad`
(`t = 0`) and `uniform (X → Y)` (`t = 1`). Well-normalized whenever every `x` has at least one good
output (`hgood`). -/
private noncomputable def scaledBadWeight {X Y : Type*} [Fintype Y]
    (Bad : X → Y → Prop) [DecidableRel Bad] (t : ℝ) (x : X) (y : Y) : ℝ :=
  if Bad x y then t / (Fintype.card Y : ℝ)
  else (1 - t * ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ)) /
    ((univ.filter fun y' : Y => ¬ Bad x y').card : ℝ)

/-- For every `t` and `x`, the coordinate weights `scaledBadWeight Bad t x` sum to `1`. -/
private theorem scaledBadWeight_sum_one {X Y : Type*} [Fintype Y] [Nonempty Y]
    (Bad : X → Y → Prop) [DecidableRel Bad]
    (hgood : ∀ x : X, (univ.filter fun y : Y => ¬ Bad x y).Nonempty) (t : ℝ) (x : X) :
    ∑ y : Y, scaledBadWeight Bad t x y = 1 := by
  classical
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : ((univ.filter fun y' : Y => ¬ Bad x y').card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hgood x).card_ne_zero
  rw [← Finset.sum_filter_add_sum_filter_not univ (Bad x)]
  have h1 : ∑ y ∈ univ.filter (Bad x), scaledBadWeight Bad t x y =
      ((univ.filter (Bad x)).card : ℝ) * (t / (Fintype.card Y : ℝ)) := by
    calc ∑ y ∈ univ.filter (Bad x), scaledBadWeight Bad t x y
        = ∑ _y ∈ univ.filter (Bad x), (t / (Fintype.card Y : ℝ)) :=
            Finset.sum_congr rfl fun y hy => by simp [scaledBadWeight, (Finset.mem_filter.mp hy).2]
      _ = ((univ.filter (Bad x)).card : ℝ) * (t / (Fintype.card Y : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ y ∈ univ.filter (fun y => ¬ Bad x y), scaledBadWeight Bad t x y =
      1 - t * ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ) := by
    calc ∑ y ∈ univ.filter (fun y => ¬ Bad x y), scaledBadWeight Bad t x y
        = ∑ _y ∈ univ.filter (fun y => ¬ Bad x y),
            (1 - t * ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ)) /
              ((univ.filter fun y' : Y => ¬ Bad x y').card : ℝ) :=
            Finset.sum_congr rfl fun y hy => by simp [scaledBadWeight, (Finset.mem_filter.mp hy).2]
      _ = ((univ.filter fun y => ¬ Bad x y).card : ℝ) *
            ((1 - t * ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ)) /
              ((univ.filter fun y' : Y => ¬ Bad x y').card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 - t * ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ) := by
            field_simp [hG]
  rw [h1, h2]; ring

/-- Expectation of any `d`-degree indicator polynomial against `∏_x scaledBadWeight Bad t x` is a
real polynomial in `t` of degree at most `d`. -/
private theorem isIndPoly_expect_scaledBad_isPoly {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (Bad : X → Y → Prop) [DecidableRel Bad] {d : ℕ} {F : (X → Y) → ℝ}
    (hF : IsIndPoly d (fun f => (F f : ℂ)))
    (hgood : ∀ x : X, (univ.filter fun y : Y => ¬ Bad x y).Nonempty) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ t : ℝ, p.eval t = ∑ f : X → Y, (∏ x : X, scaledBadWeight Bad t x (f x)) * F f := by
  classical
  obtain ⟨c, hc⟩ := hF
  -- Build the degree-≤ 1 polynomial for each coordinate weight `scaledBadWeight Bad · x y`.
  let wPoly : X → Y → ℝ[X] := fun x y =>
    if Bad x y then Polynomial.C (1 / (Fintype.card Y : ℝ)) * Polynomial.X
    else Polynomial.C (1 / ((univ.filter fun y' : Y => ¬ Bad x y').card : ℝ)) *
      (1 - Polynomial.C (((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ)) * Polynomial.X)
  have hw_eval : ∀ t x y, (wPoly x y).eval t = scaledBadWeight Bad t x y := fun t x y => by
    dsimp only [wPoly, scaledBadWeight]
    split_ifs <;> simp <;> ring
  have hw_deg : ∀ x y, (wPoly x y).natDegree ≤ 1 := fun x y => by
    dsimp only [wPoly]
    split_ifs
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  -- For each tuple `p = ⟨n, h⟩`, its expectation is either `0` (conflicting `y` at some `x`)
  -- or `∏_{x ∈ image} wPoly x y_x`, of degree `≤ |image| ≤ n ≤ d`.
  let termPoly : (Σ n : Fin (d + 1), Fin n.val → X × Y) → ℝ[X] := fun p =>
    if ∃ i j : Fin p.1.val, (p.2 i).1 = (p.2 j).1 ∧ (p.2 i).2 ≠ (p.2 j).2 then 0
    else
      let s := univ.image fun i => (p.2 i).1
      ∏ x ∈ s.attach, wPoly x.1 ((p.2 (Finset.mem_image.mp x.2).choose).2)
  have hterm_deg : ∀ p, (termPoly p).natDegree ≤ d := fun p => by
    dsimp only [termPoly]
    split_ifs with hconf
    · simp
    · let s := univ.image fun i => (p.2 i).1
      calc (∏ x ∈ s.attach, wPoly x.1 ((p.2 (Finset.mem_image.mp x.2).choose).2)).natDegree
          ≤ ∑ x ∈ s.attach, (wPoly x.1 ((p.2 (Finset.mem_image.mp x.2).choose).2)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _x ∈ s.attach, 1 := Finset.sum_le_sum fun x _ => hw_deg _ _
        _ = s.card := by simp
        _ ≤ p.1.val := Finset.card_image_le.trans (by simp)
        _ ≤ d := Nat.le_of_lt_succ p.1.isLt
  have hterm_eval : ∀ (t : ℝ) (p : Σ n : Fin (d + 1), Fin n.val → X × Y),
      (termPoly p).eval t =
        ∑ f : X → Y, (∏ x : X, scaledBadWeight Bad t x (f x)) *
          (∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℝ) else 0) := by
    intro t p
    dsimp only [termPoly]
    split_ifs with hconf
    · obtain ⟨i, j, hx, hy⟩ := hconf
      rw [Polynomial.eval_zero]; symm
      refine Finset.sum_eq_zero fun f _ => ?_
      have hzero : ∏ k : Fin p.1.val, (if f (p.2 k).1 = (p.2 k).2 then (1 : ℝ) else 0) = 0 := by
        by_cases hi : f (p.2 i).1 = (p.2 i).2
        · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [← hx, hi, hy]
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hzero]
    · push Not at hconf
      let s := univ.image fun i => (p.2 i).1
      let yOf : s → Y := fun x => (p.2 (Finset.mem_image.mp x.2).choose).2
      have hind_eq : ∀ f : X → Y,
          (∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℝ) else 0) =
            if (fun x : s => f x.1) = yOf then 1 else 0 := fun f => by
        by_cases hf : (fun x : s => f x.1) = yOf
        · rw [ite_eq_left hf]
          refine Finset.prod_eq_one fun i _ => ?_
          have hmem : (p.2 i).1 ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have hci := congrFun hf ⟨(p.2 i).1, hmem⟩
          have heq := hconf i (Finset.mem_image.mp hmem).choose
            ((Finset.mem_image.mp hmem).choose_spec.2.symm)
          exact ite_eq_left (hci.trans heq.symm)
        · rw [ite_eq_right hf]
          have ⟨x, hx⟩ : ∃ x : s, f x.1 ≠ yOf x := by
            by_contra hall; push Not at hall; exact hf (funext hall)
          let i := (Finset.mem_image.mp x.2).choose
          have hi : (p.2 i).1 = x.1 := (Finset.mem_image.mp x.2).choose_spec.2
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (by rw [hi]; exact hx))
      simp_rw [hind_eq]
      let e : (X → Y) ≃ (s → Y) × ({x : X // x ∉ s} → Y) :=
        { toFun := fun f => (fun x => f x.1, fun x => f x.1)
          invFun := fun g x => if hx : x ∈ s then g.1 ⟨x, hx⟩ else g.2 ⟨x, hx⟩
          left_inv := fun f => funext fun x => by by_cases hx : x ∈ s <;> simp [hx]
          right_inv := fun ⟨g₁, g₂⟩ => Prod.ext (funext fun x => by simp [x.2])
            (funext fun x => by simp [x.2]) }
      rw [← Fintype.sum_equiv e.symm
        (fun g => (∏ x : X, scaledBadWeight Bad t x (e.symm g x)) *
          (if g.1 = yOf then (1 : ℝ) else 0))
        (fun f => (∏ x : X, scaledBadWeight Bad t x (f x)) *
          (if (fun x : s => f x.1) = yOf then (1 : ℝ) else 0))
        (fun g => by simp [e])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single yOf]
      · simp only [↓reduceIte, mul_one]
        have hfac : ∀ h : {x : X // x ∉ s} → Y,
            ∏ x : X, scaledBadWeight Bad t x (e.symm (yOf, h) x) =
              (∏ x : s, scaledBadWeight Bad t x.1 (yOf x)) *
                (∏ x : {x : X // x ∉ s}, scaledBadWeight Bad t x.1 (h x)) := fun h => by
          rw [← Finset.prod_filter_mul_prod_filter_not univ (· ∈ s)]
          congr 1
          · rw [← Finset.prod_coe_sort (univ.filter (· ∈ s))]
            exact Fintype.prod_equiv
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ fun x => by
              have hx : x.1 ∈ s := (Finset.mem_filter.mp x.2).2
              simp [e, hx]
          · rw [← Finset.prod_coe_sort (univ.filter (· ∉ s))]
            exact Fintype.prod_equiv
              { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ fun x => by
              have hx : x.1 ∉ s := (Finset.mem_filter.mp x.2).2
              simp [e, hx]
        simp_rw [hfac, ← Finset.mul_sum]
        have hrest : ∑ h : {x : X // x ∉ s} → Y,
            ∏ x : {x : X // x ∉ s}, scaledBadWeight Bad t x.1 (h x) = 1 := by
          rw [← Fintype.prod_sum]
          exact Finset.prod_eq_one fun x _ => scaledBadWeight_sum_one Bad hgood t x.1
        rw [hrest, mul_one, Polynomial.eval_prod]
        change (∏ j ∈ s.attach, (wPoly j.1 (yOf j)).eval t) =
          ∏ x : s, scaledBadWeight Bad t x.1 (yOf x)
        rw [Finset.univ_eq_attach]
        exact Finset.prod_congr rfl fun x _ => hw_eval t x.1 (yOf x)
      · intro g _ hg; simp [hg]
      · intro h; exact absurd (Finset.mem_univ yOf) h
  let P : ℝ[X] := ∑ p, Polynomial.C (c p).re * termPoly p
  refine ⟨P, (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun p _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (hterm_deg p), fun t => ?_⟩
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hterm_eval t, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hre := congrArg Complex.re (hc f)
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re] at hre
  have hprod_re : ∀ p : Σ n : Fin (d + 1), Fin n.val → X × Y,
      (∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℂ) else 0) =
        ((∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℝ) else 0 : ℝ) : ℂ) := fun p => by
    push_cast
    exact Finset.prod_congr rfl fun i _ => by by_cases h : f (p.2 i).1 = (p.2 i).2 <;> simp [h]
  have hFre : F f = ∑ p, (c p).re *
      ∏ i : Fin p.1.val, if f (p.2 i).1 = (p.2 i).2 then (1 : ℝ) else 0 := by
    rw [hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp := hprod_re p
    simp only [hp, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hFre, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Scaled-bad-weight polynomial bound for any `[0, 1]`-valued `IsIndPoly d` observable. -/
private theorem goodCoins_indPoly_bound {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (Bad : X → Y → Prop) [DecidableRel Bad] {d : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hbad : ∀ x : X, ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ) ≤ δ)
    {F : (X → Y) → ℝ} (hF_poly : IsIndPoly d (fun f => (F f : ℂ)))
    (hF_rng : ∀ f, 0 ≤ F f ∧ F f ≤ 1) :
    |∑ f : X → Y, (uniform (X → Y) f).toReal * F f -
        ∑ f : X → Y, (goodCoinsPMF Bad (fun x => by
          have hpos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          have hlt : ((univ.filter (Bad x)).card : ℝ) < (Fintype.card Y : ℝ) := by
            have := hbad x; rw [div_le_iff₀ hpos] at this; nlinarith
          have hltN : (univ.filter (Bad x)).card < Fintype.card Y := by exact_mod_cast hlt
          have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := Bad x)
          rw [Finset.card_univ] at hsum
          exact Finset.card_pos.mp (by omega)) f).toReal * F f| ≤
      (3 / 2 : ℝ) * (d : ℝ) ^ 2 * δ := by
  have hgood : ∀ x : X, (univ.filter fun y : Y => ¬ Bad x y).Nonempty := fun x => by
    have hpos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hlt : ((univ.filter (Bad x)).card : ℝ) < (Fintype.card Y : ℝ) := by
      have := hbad x; rw [div_le_iff₀ hpos] at this; nlinarith
    have hltN : (univ.filter (Bad x)).card < Fintype.card Y := by exact_mod_cast hlt
    have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := Bad x)
    rw [Finset.card_univ] at hsum
    exact Finset.card_pos.mp (by omega)
  by_cases hδ_zero : δ = 0
  · subst hδ_zero
    have hnoBad : ∀ x y, ¬ Bad x y := fun x y hxy => by
      have hpos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have := hbad x
      rw [div_le_iff₀ hpos] at this
      have hcard0 : (univ.filter (Bad x)).card = 0 :=
        Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith : ((univ.filter (Bad x)).card : ℝ) ≤ 0))
      have := Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩⟩
      omega
    have heqPMF : goodCoinsPMF Bad hgood = uniform (X → Y) := by
      ext f
      rw [goodCoinsPMF, pmfPi_apply]
      simp only [PMF.ofFintype_apply, uniform, Fintype.card_pi]
      have hfilt : ∀ x, univ.filter (fun y : Y => ¬ Bad x y) = univ := fun x => by
        ext y; simp [hnoBad x y]
      simp_rw [ite_eq_left (hnoBad _ _), hfilt, Finset.card_univ, Finset.prod_const, Finset.card_univ]
      rw [Nat.cast_pow, ENNReal.inv_pow]
    simp [heqPMF]
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
  obtain ⟨p, hp_deg, hp_eval⟩ := isIndPoly_expect_scaledBad_isPoly Bad hF_poly hgood
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / δ → 0 ≤ p.eval t ∧ p.eval t ≤ 1 := fun t ht0 ht1 => by
    rw [hp_eval t]
    have hnn : ∀ x y, 0 ≤ scaledBadWeight Bad t x y := fun x y => by
      dsimp only [scaledBadWeight]
      split_ifs
      · positivity
      · have hle : t * ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ) ≤ 1 := by
          have hb := hbad x
          have : t * (((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ)) ≤ (1 / δ) * δ :=
            mul_le_mul ht1 hb (by positivity) (by positivity)
          rw [mul_div_assoc]
          exact this.trans_eq (by field_simp [hδ_pos.ne'])
        exact div_nonneg (by linarith) (by positivity)
    have hsum1 : ∑ f : X → Y, ∏ x : X, scaledBadWeight Bad t x (f x) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun x _ => scaledBadWeight_sum_one Bad hgood t x
    constructor
    · exact Finset.sum_nonneg fun f _ =>
        mul_nonneg (Finset.prod_nonneg fun x _ => hnn x (f x)) (hF_rng f).1
    · calc ∑ f : X → Y, (∏ x : X, scaledBadWeight Bad t x (f x)) * F f
          ≤ ∑ f : X → Y, (∏ x : X, scaledBadWeight Bad t x (f x)) * 1 :=
            Finset.sum_le_sum fun f _ =>
              mul_le_mul_of_nonneg_left (hF_rng f).2 (Finset.prod_nonneg fun x _ => hnn x (f x))
        _ = 1 := by simpa using hsum1
  have hp0 : p.eval 0 = ∑ f : X → Y, (goodCoinsPMF Bad hgood f).toReal * F f := by
    rw [hp_eval 0]
    refine Finset.sum_congr rfl fun f _ => congrArg (· * F f) ?_
    rw [goodCoinsPMF, pmfPi_apply_toReal]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [PMF.ofFintype_apply, scaledBadWeight]
    by_cases hb : Bad x (f x)
    · simp [hb]
    · simp [hb, ENNReal.toReal_inv]
  have hp1 : p.eval 1 = ∑ f : X → Y, (uniform (X → Y) f).toReal * F f := by
    rw [hp_eval 1]
    refine Finset.sum_congr rfl fun f _ => congrArg (· * F f) ?_
    rw [uniform_apply_toReal, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    dsimp only [scaledBadWeight]
    split_ifs
    · simp
    · have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := Bad x)
      rw [Finset.card_univ] at hsum
      have hsumR : ((univ.filter (Bad x)).card : ℝ) +
          ((univ.filter fun y : Y => ¬ Bad x y).card : ℝ) = (Fintype.card Y : ℝ) := by
        exact_mod_cast hsum
      have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hG : ((univ.filter fun y : Y => ¬ Bad x y).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hgood x).card_ne_zero
      field_simp [hY, hG]; linarith
  have hres := poly_step_bound_of_bounded hp_deg hδ_pos hδ1.le hbound
  rwa [hp1, hp0] at hres

/-- **Good-coins distinguishability bound (`6 * q ^ 2 * δ`).** If every `x : X` has at most a `δ`
fraction (`δ < 1`) of `Bad x y` outputs under `uniform Y`, then any `q`-query algorithm `A`
distinguishes `uniform (X → Y)` from `goodCoinsPMF Bad` with advantage at most `6 * q ^ 2 * δ`. -/
theorem goodCoins_distinguish_prob_le {X Y Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] {q : ℕ}
    (A : QAlg X Y Z q) (act : Y → Y → Y)
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)} (hP : IsProj P)
    (hact : ∀ f : X → Y, IsUnitary (permFamilyOracle (Z := Z) act f))
    (Bad : X → Y → Prop) [DecidableRel Bad] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hbad : ∀ x : X, ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ) ≤ δ)
    (hgood : ∀ x : X, (univ.filter fun y : Y => ¬ Bad x y).Nonempty) :
    |∑ f : X → Y, (uniform (X → Y) f).toReal * measProb P (runQAlgWith A (permFamilyOracle act f)) -
        ∑ f : X → Y, (goodCoinsPMF Bad hgood f).toReal *
          measProb P (runQAlgWith A (permFamilyOracle act f))| ≤
      6 * (q : ℝ) ^ 2 * δ := by
  have h := goodCoins_indPoly_bound Bad hδ0 hδ1 hbad
    (isIndPoly_measProb_runQAlgWith_permFamily A act P)
    (fun f => ⟨measProb_nonneg P _, measProb_le_one hP (norm_runQAlgWith A (hact f)).le⟩)
  calc _ ≤ (3 / 2 : ℝ) * ((2 * q : ℕ) : ℝ) ^ 2 * δ := h
    _ = 6 * (q : ℝ) ^ 2 * δ := by push_cast; ring

/-- **`goodCoins` output-bad probability bound.** For any `q`-query algorithm `A` against a
uniformly random oracle where `Pr_{y ← U}[Bad x y] ≤ δ` for every `x`, the expected probability that
a final query-register measurement yields `(x, f x)` satisfying `Bad x (f x)` is at most
`8 * (q + 1) ^ 2 * δ` (`6 * (q + 1) ^ 2 * δ` when `δ < 1`, and `1 ≤ 8 * (q + 1) ^ 2 * δ` when
`δ ≥ 1`). -/
theorem goodCoins_poly_bound_prob_le {X Y Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] {q : ℕ}
    (A : QAlg X Y Z q) (act : Y → Y → Y)
    (hact : ∀ f : X → Y, IsUnitary (permFamilyOracle (Z := Z) act f))
    (Bad : X → Y → Prop) [DecidableRel Bad] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbad : ∀ x : X, ((univ.filter (Bad x)).card : ℝ) / (Fintype.card Y : ℝ) ≤ δ) :
    ∑ f : X → Y, (uniform (X → Y) f).toReal *
        measProb (queryProj {x : X | Bad x (f x)}) (runQAlgWith A (permFamilyOracle act f)) ≤
      8 * ((q + 1 : ℕ) : ℝ) ^ 2 * δ := by
  by_cases hδ1 : δ < 1
  · have hgood : ∀ x : X, (univ.filter fun y : Y => ¬ Bad x y).Nonempty := fun x => by
      have hpos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hlt : ((univ.filter (Bad x)).card : ℝ) < (Fintype.card Y : ℝ) := by
        have := hbad x; rw [div_le_iff₀ hpos] at this; nlinarith
      have hltN : (univ.filter (Bad x)).card < Fintype.card Y := by exact_mod_cast hlt
      have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset Y)) (p := Bad x)
      rw [Finset.card_univ] at hsum
      exact Finset.card_pos.mp (by omega)
    let F : (X → Y) → ℝ := fun f =>
      measProb (queryProj {x : X | Bad x (f x)}) (runQAlgWith A (permFamilyOracle act f))
    have hF_poly : IsIndPoly (2 * (q + 1)) (fun f => (F f : ℂ)) := by
      have hcoord : ∀ t : X × Y × Z, IsIndPoly (q + 1) (fun f =>
          queryProj {x : X | Bad x (f x)} (runQAlgWith A (permFamilyOracle act f)) t) := by
        rintro ⟨x, y, z⟩
        have hexp : ∀ f,
            queryProj {x' : X | Bad x' (f x')} (runQAlgWith A (permFamilyOracle act f)) (x, y, z) =
              ∑ v : Y, (if f x = v then (1 : ℂ) else 0) *
                ((if Bad x v then (1 : ℂ) else 0) *
                  runQAlgWith A (permFamilyOracle act f) (x, y, z)) := by
          intro f
          rw [Finset.sum_eq_single (f x)]
          · by_cases hb : Bad x (f x) <;> simp [queryProj_apply, hb]
          · intro v _ hv; simp [Ne.symm hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        simpa only [hexp] using IsIndPoly.sum fun v =>
          IsIndPoly.indicator_mul x v <|
            IsIndPoly.smul _ (by
              simpa [runQAlgWith] using
                isIndPoly_stateBeforeQueryWith_permFamily A act (Fin.last q) (x, y, z))
      have hme : ∀ f, (F f : ℂ) = ∑ t : X × Y × Z,
          starRingEnd ℂ (queryProj {x | Bad x (f x)} (runQAlgWith A (permFamilyOracle act f)) t) *
            queryProj {x | Bad x (f x)} (runQAlgWith A (permFamilyOracle act f)) t := by
        intro f; unfold F measProb
        rw [QState.norm_sq_eq, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun t _ => by simpa using (Complex.conj_mul' _).symm
      rw [show 2 * (q + 1) = (q + 1) + (q + 1) by omega]
      simpa only [hme] using IsIndPoly.sum fun t => (hcoord t).conj.mul (hcoord t)
    have hF_rng : ∀ f, 0 ≤ F f ∧ F f ≤ 1 := fun f =>
      ⟨measProb_nonneg _ _, measProb_le_one (queryProj_isProj _) (norm_runQAlgWith A (hact f)).le⟩
    have hzero : ∑ f : X → Y, (goodCoinsPMF Bad hgood f).toReal * F f = 0 := by
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hall : ∀ x : X, ¬ Bad x (f x)
      · have hproj0 : queryProj {x : X | Bad x (f x)} (runQAlgWith A (permFamilyOracle act f)) = 0 := by
          ext ⟨x, y, z⟩; simp [queryProj_apply, hall x]
        simp [F, measProb, hproj0]
      · push Not at hall
        obtain ⟨x, hx⟩ := hall
        have hp0 : (goodCoinsPMF Bad hgood f).toReal = 0 := by
          rw [goodCoinsPMF, pmfPi_apply_toReal]
          exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [PMF.ofFintype_apply, hx])
        simp [hp0]
    have hbound := goodCoins_indPoly_bound Bad hδ0 hδ1 hbad hF_poly hF_rng
    rw [hzero, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun f _ =>
      mul_nonneg ENNReal.toReal_nonneg (hF_rng f).1)] at hbound
    have h6 : (3 / 2 : ℝ) * ((2 * (q + 1) : ℕ) : ℝ) ^ 2 * δ = 6 * ((q + 1 : ℕ) : ℝ) ^ 2 * δ := by
      push_cast; ring
    rw [h6] at hbound
    have hsq : 0 ≤ ((q + 1 : ℕ) : ℝ) ^ 2 * δ := by positivity
    linarith
  · push Not at hδ1
    calc ∑ f : X → Y, (uniform (X → Y) f).toReal *
            measProb (queryProj {x : X | Bad x (f x)}) (runQAlgWith A (permFamilyOracle act f))
        ≤ ∑ f : X → Y, (uniform (X → Y) f).toReal * 1 :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
            (measProb_le_one (queryProj_isProj _) (norm_runQAlgWith A (hact f)).le)
            ENNReal.toReal_nonneg
      _ = 1 := by simpa using pmf_sum_toReal_eq_one (uniform (X → Y))
      _ ≤ 8 * ((q + 1 : ℕ) : ℝ) ^ 2 * δ := by
          have : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
            nlinarith
          nlinarith

/-- **`BitVec m` good-coins bound.** Specialization of `goodCoins_poly_bound_prob_le` under any
`2 * (q + 1)`-wise uniform distribution `μ`. -/
theorem goodCoins_bitVec_poly_bound_prob_le {X Z : Type*} {m q : ℕ}
    [Fintype X] [DecidableEq X] [Fintype (BitVec m)] [Fintype Z] [DecidableEq Z]
    (A : QAlg X (BitVec m) Z q)
    (Bad : X → BitVec m → Prop) [DecidableRel Bad] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbad : ∀ x : X, ((univ.filter (Bad x)).card : ℝ) / (Fintype.card (BitVec m) : ℝ) ≤ δ)
    {μ : PMF (X → BitVec m)} (hμ : KWiseUniform (2 * (q + 1)) μ) :
    ∑ f : X → BitVec m, (μ f).toReal *
        measProb (queryProj {x : X | Bad x (f x)}) (runQAlgBitVec A f) ≤
      8 * ((q + 1 : ℕ) : ℝ) ^ 2 * δ := by
  let F : (X → BitVec m) → ℝ := fun f =>
    measProb (queryProj {x : X | Bad x (f x)}) (runQAlgBitVec A f)
  have hF_poly : IsIndPoly (2 * (q + 1)) (fun f => (F f : ℂ)) := by
    have hcoord : ∀ t : X × BitVec m × Z, IsIndPoly (q + 1) (fun f =>
        queryProj {x : X | Bad x (f x)} (runQAlgBitVec A f) t) := by
      rintro ⟨x, y, z⟩
      have hexp : ∀ f,
          queryProj {x' : X | Bad x' (f x')} (runQAlgBitVec A f) (x, y, z) =
            ∑ v : BitVec m, (if f x = v then (1 : ℂ) else 0) *
              ((if Bad x v then (1 : ℂ) else 0) * runQAlgBitVec A f (x, y, z)) := by
        intro f
        rw [Finset.sum_eq_single (f x)]
        · by_cases hb : Bad x (f x) <;> simp [queryProj_apply, hb]
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa only [hexp] using IsIndPoly.sum fun v =>
        IsIndPoly.indicator_mul x v <|
          IsIndPoly.smul _ (by
            have h := isIndPoly_stateBeforeQueryWith_permFamily A (· ^^^ ·) (Fin.last q) (x, y, z)
            exact h)
    have hme : ∀ f, (F f : ℂ) = ∑ t : X × BitVec m × Z,
        starRingEnd ℂ (queryProj {x | Bad x (f x)} (runQAlgBitVec A f) t) *
          queryProj {x | Bad x (f x)} (runQAlgBitVec A f) t := by
      intro f; unfold F measProb
      rw [QState.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun t _ => by simpa using (Complex.conj_mul' _).symm
    rw [show 2 * (q + 1) = (q + 1) + (q + 1) by omega]
    simpa only [hme] using IsIndPoly.sum fun t => (hcoord t).conj.mul (hcoord t)
  rw [hF_poly.expect_re_eq hμ]
  exact goodCoins_poly_bound_prob_le A (· ^^^ ·) (fun f => bitVecXorOracle_isUnitary f) Bad hδ0 hbad

end PolyMethod

end Xiphos.QROM
