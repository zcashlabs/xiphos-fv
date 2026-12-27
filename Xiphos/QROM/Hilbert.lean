module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Finite-dimensional complex Hilbert space for QROM proofs

Defines finite-dimensional quantum state spaces `QState ι := EuclideanSpace ℂ ι` together with
unitary operators, orthogonal projectors, coordinate projectors, and Born-rule measurement
probabilities.

## What is here

* `QState.basis` gives unit-norm computational basis states `|x⟩` (witnessing normalized states on
  any nonempty finite basis), with `QState.norm_sq_eq` and `QState.inner_eq_sum`.
* `IsUnitary` characterizes inner-product-preserving linear operators, closed under identity and
  composition, preserving norms and distances.
* `IsProj` characterizes orthogonal projectors (`P ∘ P = P`, self-adjoint), with complementary
  projectors, Pythagoras `‖ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2`, and contraction `‖P ψ‖ ≤ ‖ψ‖`.
* `coordProj` projects onto a subset `S ⊆ ι`, decomposing `‖ψ‖ ^ 2` over fibers and singletons.
* `measProb` defines Born-rule probabilities `‖P ψ‖ ^ 2`, with statistical-distance bounds
  `abs_measProb_sub_le` (`2 * ‖ψ - φ‖`) and `abs_measProb_sub_le_of_norm_eq` (`‖ψ - φ‖`).
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-- A pure quantum state space with finite computational basis `ι`. -/
abbrev QState (ι : Type*) := EuclideanSpace ℂ ι

namespace QState

/-- The computational basis state `|x⟩` with amplitude `1` at `x` and `0` elsewhere. -/
noncomputable def basis {ι : Type*} [DecidableEq ι] (x : ι) : QState ι :=
  EuclideanSpace.single x (1 : ℂ)

/-- Every computational basis state `|x⟩` has unit norm. -/
theorem norm_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) : ‖basis x‖ = 1 := by
  simp [basis]

/-- The squared norm of `ψ` equals `∑ x, ‖ψ x‖ ^ 2`. -/
theorem norm_sq_eq {ι : Type*} [Fintype ι] (ψ : QState ι) :
    ‖ψ‖ ^ 2 = ∑ x : ι, ‖ψ x‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq ψ

/-- The inner product `⟪ψ, φ⟫_ℂ` expands as `∑ x, conj (ψ x) * φ x`. -/
theorem inner_eq_sum {ι : Type*} [Fintype ι] (ψ φ : QState ι) :
    ⟪ψ, φ⟫_ℂ = ∑ x : ι, starRingEnd ℂ (ψ x) * φ x := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

end QState

/-! ## Unitary operators -/

/-- A linear operator on `QState ι` is unitary if it preserves all inner products. -/
def IsUnitary {ι : Type*} [Fintype ι] (U : QState ι →ₗ[ℂ] QState ι) : Prop :=
  ∀ ψ φ : QState ι, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ

namespace IsUnitary

variable {ι : Type*} [Fintype ι]

/-- The identity operator is unitary. -/
theorem id : IsUnitary (LinearMap.id : QState ι →ₗ[ℂ] QState ι) := fun _ _ => rfl

/-- The composition of two unitary operators is unitary. -/
theorem comp {U V : QState ι →ₗ[ℂ] QState ι} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U.comp V) := fun ψ φ => by
  show ⟪U (V ψ), U (V φ)⟫_ℂ = ⟪ψ, φ⟫_ℂ
  rw [hU, hV]

/-- A unitary operator preserves squared norms. -/
theorem norm_sq_eq {U : QState ι →ₗ[ℂ] QState ι} (hU : IsUnitary U) (ψ : QState ι) :
    ‖U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hU]

/-- A unitary operator preserves norms: `‖U ψ‖ = ‖ψ‖`. -/
theorem norm_eq {U : QState ι →ₗ[ℂ] QState ι} (hU : IsUnitary U) (ψ : QState ι) :
    ‖U ψ‖ = ‖ψ‖ := by
  nlinarith [hU.norm_sq_eq ψ, norm_nonneg (U ψ), norm_nonneg ψ]

/-- A unitary operator preserves distances: `‖U ψ - U φ‖ = ‖ψ - φ‖`. -/
theorem dist_eq {U : QState ι →ₗ[ℂ] QState ι} (hU : IsUnitary U) (ψ φ : QState ι) :
    ‖U ψ - U φ‖ = ‖ψ - φ‖ := by
  rw [← map_sub, hU.norm_eq]

end IsUnitary

/-! ## Orthogonal projectors -/

/-- A linear operator `P` is an orthogonal projector if it is idempotent and self-adjoint. -/
def IsProj {ι : Type*} [Fintype ι] (P : QState ι →ₗ[ℂ] QState ι) : Prop :=
  P.comp P = P ∧ ∀ ψ φ : QState ι, ⟪P ψ, φ⟫_ℂ = ⟪ψ, P φ⟫_ℂ

namespace IsProj

variable {ι : Type*} [Fintype ι] {P : QState ι →ₗ[ℂ] QState ι}

/-- Idempotence applied to a state: `P (P ψ) = P ψ`. -/
theorem idem (hP : IsProj P) (ψ : QState ι) : P (P ψ) = P ψ := by
  simpa using LinearMap.congr_fun hP.1 ψ

/-- Self-adjointness: `⟪P ψ, φ⟫_ℂ = ⟪ψ, P φ⟫_ℂ`. -/
theorem selfAdjoint (hP : IsProj P) (ψ φ : QState ι) : ⟪P ψ, φ⟫_ℂ = ⟪ψ, P φ⟫_ℂ :=
  hP.2 ψ φ

/-- The complement `I - P` of an orthogonal projector is also an orthogonal projector. -/
theorem compl (hP : IsProj P) : IsProj (LinearMap.id - P) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ; simp [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, hP.idem]
  · simp [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hP.selfAdjoint]

/-- The projected component `P ψ` is orthogonal to `ψ - P ψ`. -/
theorem inner_compl_eq_zero (hP : IsProj P) (ψ : QState ι) : ⟪P ψ, ψ - P ψ⟫_ℂ = 0 := by
  rw [inner_sub_right, ← hP.selfAdjoint (P ψ) ψ, hP.idem, sub_self]

/-- **Pythagorean identity.** Every state splits orthogonally as
`‖ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2`. -/
theorem pythagoras (hP : IsProj P) (ψ : QState ι) :
    ‖ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2 := by
  conv_lhs => rw [show ψ = P ψ + (ψ - P ψ) by abel]
  rw [norm_add_sq (𝕜 := ℂ), hP.inner_compl_eq_zero ψ]
  simp

/-- Orthogonal projection does not increase squared norm. -/
theorem norm_sq_le (hP : IsProj P) (ψ : QState ι) : ‖P ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  linarith [hP.pythagoras ψ, sq_nonneg ‖ψ - P ψ‖]

/-- Orthogonal projection is a contraction: `‖P ψ‖ ≤ ‖ψ‖`. -/
theorem norm_le (hP : IsProj P) (ψ : QState ι) : ‖P ψ‖ ≤ ‖ψ‖ := by
  nlinarith [hP.norm_sq_le ψ, norm_nonneg (P ψ), norm_nonneg ψ]

/-- Complementary projection contracts norm: `‖ψ - P ψ‖ ≤ ‖ψ‖`. -/
theorem norm_compl_le (hP : IsProj P) (ψ : QState ι) : ‖ψ - P ψ‖ ≤ ‖ψ‖ := by
  simpa [LinearMap.sub_apply] using hP.compl.norm_le ψ

end IsProj

/-! ## Coordinate projectors -/

/-- Orthogonal projection onto `S ⊆ ι`, keeping amplitudes on `S` and zeroing those outside `S`. -/
def coordProj {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] :
    QState ι →ₗ[ℂ] QState ι where
  toFun ψ := WithLp.toLp 2 fun x => if x ∈ S then ψ x else 0
  map_add' ψ φ := by ext x; by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c ψ := by ext x; by_cases hx : x ∈ S <;> simp [hx]

/-- Evaluating `coordProj S ψ` at `x`. -/
@[simp] theorem coordProj_apply {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    (ψ : QState ι) (x : ι) :
    coordProj S ψ x = if x ∈ S then ψ x else 0 := rfl

/-- Evaluating the complementary coordinate projection `(I - coordProj S) ψ` at `x`. -/
theorem coordProj_compl_apply {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)]
    (ψ : QState ι) (x : ι) :
    ((LinearMap.id - coordProj S : QState ι →ₗ[ℂ] QState ι) ψ) x = if x ∈ S then 0 else ψ x := by
  change ψ x - coordProj S ψ x = if x ∈ S then 0 else ψ x
  by_cases hx : x ∈ S <;> simp [hx]

/-- Every coordinate projection `coordProj S` is an orthogonal projector. -/
theorem coordProj_isProj {ι : Type*} [Fintype ι] (S : Set ι) [DecidablePred (· ∈ S)] :
    IsProj (coordProj S) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ x; by_cases hx : x ∈ S <;> simp [LinearMap.comp_apply, hx]
  · simp only [QState.inner_eq_sum, coordProj_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [hx]

/-- The squared norm of `coordProj S ψ` sums `‖ψ x‖ ^ 2` over `x ∈ S`. -/
theorem norm_sq_coordProj {ι : Type*} [Fintype ι] (S : Set ι) [DecidablePred (· ∈ S)]
    (ψ : QState ι) :
    ‖coordProj S ψ‖ ^ 2 = ∑ x : ι, if x ∈ S then ‖ψ x‖ ^ 2 else 0 := by
  rw [QState.norm_sq_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-- Squared norms of fiber coordinate projections sum to `‖ψ‖ ^ 2`. -/
theorem sum_norm_sq_coordProj_fiber {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (f : ι → α) (ψ : QState ι) :
    ∑ a : α, ‖coordProj {x : ι | f x = a} ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [norm_sq_coordProj]
  rw [Finset.sum_comm, QState.norm_sq_eq]
  simp

/-- Squared norms of singleton coordinate projections sum to `‖ψ‖ ^ 2`. -/
theorem sum_norm_sq_coordProj_single {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : QState ι) :
    ∑ x : ι, ‖coordProj ({x} : Set ι) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp_rw [norm_sq_coordProj, Set.mem_singleton_iff]
  rw [Finset.sum_comm, QState.norm_sq_eq]
  simp

/-! ## Measurement probabilities and statistical distance -/

/-- Born-rule probability `‖P ψ‖ ^ 2` of outcome `P` on state `ψ`. -/
noncomputable def measProb {ι : Type*} [Fintype ι]
    (P : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) : ℝ :=
  ‖P ψ‖ ^ 2

/-- Every Born-rule measurement probability is nonnegative. -/
theorem measProb_nonneg {ι : Type*} [Fintype ι]
    (P : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) : 0 ≤ measProb P ψ :=
  sq_nonneg _

/-- For an orthogonal projector `P` and sub-normalized `ψ`, `measProb P ψ ≤ 1`. -/
theorem measProb_le_one {ι : Type*} [Fintype ι]
    {P : QState ι →ₗ[ℂ] QState ι} {ψ : QState ι}
    (hP : IsProj P) (hψ : ‖ψ‖ ≤ 1) : measProb P ψ ≤ 1 := by
  unfold measProb
  nlinarith [(hP.norm_le ψ).trans hψ, norm_nonneg (P ψ)]

/-- **Born-rule statistical-distance bound.** For an orthogonal projector `P` and sub-normalized
states `ψ`, `φ`, `|measProb P ψ - measProb P φ| ≤ 2 * ‖ψ - φ‖`. -/
theorem abs_measProb_sub_le {ι : Type*} [Fintype ι]
    {P : QState ι →ₗ[ℂ] QState ι} {ψ φ : QState ι}
    (hP : IsProj P) (hψ : ‖ψ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) :
    |measProb P ψ - measProb P φ| ≤ 2 * ‖ψ - φ‖ := by
  have hsum : ‖P ψ‖ + ‖P φ‖ ≤ 2 := by
    linarith [(hP.norm_le ψ).trans hψ, (hP.norm_le φ).trans hφ]
  have hdiff : |‖P ψ‖ - ‖P φ‖| ≤ ‖ψ - φ‖ :=
    (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact hP.norm_le _)
  have hfac : measProb P ψ - measProb P φ = (‖P ψ‖ + ‖P φ‖) * (‖P ψ‖ - ‖P φ‖) := by
    unfold measProb; ring
  rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg (‖P ψ‖ - ‖P φ‖)]

/-- **Sharp Born-rule statistical-distance bound for equal-norm states.** When `‖ψ‖ = ‖φ‖ ≤ 1`,
the reflection `Q = 2 P - I` cancels the norm terms and yields `|measProb P ψ - measProb P φ| ≤ ‖ψ - φ‖`. -/
theorem abs_measProb_sub_le_of_norm_eq {ι : Type*} [Fintype ι]
    {P : QState ι →ₗ[ℂ] QState ι} {ψ φ : QState ι}
    (hP : IsProj P) (hnorm : ‖ψ‖ = ‖φ‖) (hψ : ‖ψ‖ ≤ 1) :
    |measProb P ψ - measProb P φ| ≤ ‖ψ - φ‖ := by
  let Q : QState ι →ₗ[ℂ] QState ι := (2 : ℂ) • P - LinearMap.id
  have hQ_sa : ∀ u v : QState ι, ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := fun u v => by
    simp [Q, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hP.selfAdjoint,
      map_ofNat]
  have hQ_invol : ∀ v : QState ι, Q (Q v) = v := fun v => by
    simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, hP.idem]; module
  have hQ_unitary : IsUnitary Q := fun u v => by rw [hQ_sa, hQ_invol]
  have hQ_re : ∀ v : QState ι, RCLike.re ⟪v, Q v⟫_ℂ = 2 * ‖P v‖ ^ 2 - ‖v‖ ^ 2 := fun v => by
    have hPv : ⟪v, P v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
      conv_lhs => rw [← hP.idem v]
      exact (hP.selfAdjoint v (P v)).symm
    have hinner : ⟪v, Q v⟫_ℂ = (2 : ℂ) * ⟪P v, P v⟫_ℂ - ⟪v, v⟫_ℂ := by
      simp [Q, inner_sub_right, inner_smul_right, hPv]
    rw [hinner, map_sub, RCLike.re_eq_complex_re]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ),
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  -- Express `2 * (measProb P ψ - measProb P φ)` as `Re ⟪ψ - φ, Q (ψ + φ)⟫_ℂ`.
  have hcross : RCLike.re ⟪ψ, Q φ⟫_ℂ = RCLike.re ⟪φ, Q ψ⟫_ℂ := by
    rw [show ⟪φ, Q ψ⟫_ℂ = starRingEnd ℂ ⟪ψ, Q φ⟫_ℂ by rw [← hQ_sa, inner_conj_symm],
      RCLike.re_eq_complex_re, Complex.conj_re]
  have hdiff_eq : 2 * (measProb P ψ - measProb P φ) = RCLike.re ⟪ψ - φ, Q (ψ + φ)⟫_ℂ := by
    have hexpand : ⟪ψ - φ, Q (ψ + φ)⟫_ℂ = ⟪ψ, Q ψ⟫_ℂ + ⟪ψ, Q φ⟫_ℂ - ⟪φ, Q ψ⟫_ℂ - ⟪φ, Q φ⟫_ℂ := by
      rw [map_add, inner_sub_left, inner_add_right, inner_add_right]; ring
    rw [hexpand, map_sub, map_sub, map_add, hQ_re ψ, hQ_re φ, hcross, hnorm]
    unfold measProb; ring
  have hbound : |RCLike.re ⟪ψ - φ, Q (ψ + φ)⟫_ℂ| ≤ 2 * ‖ψ - φ‖ := by
    have hns : ‖Q (ψ + φ)‖ ≤ 2 := by
      rw [hQ_unitary.norm_eq]; linarith [norm_add_le ψ φ]
    calc |RCLike.re ⟪ψ - φ, Q (ψ + φ)⟫_ℂ|
        ≤ ‖ψ - φ‖ * ‖Q (ψ + φ)‖ := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖ψ - φ‖ * 2 := mul_le_mul_of_nonneg_left hns (norm_nonneg _)
      _ = 2 * ‖ψ - φ‖ := mul_comm _ _
  have habs : |2 * (measProb P ψ - measProb P φ)| = 2 * |measProb P ψ - measProb P φ| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [hdiff_eq ▸ hbound, habs]

end Xiphos.QROM
