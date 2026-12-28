module

public import Xiphos.QROM.CompressedOracle
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local Decompression Commutator and Real-vs-Diagonal Validation Bounds

Establishes operator-norm and Born-rule bounds comparing standard-basis (decompressed) validation
of a compressed-oracle entry against diagonal (recorded-database) validation, without requiring
`ValidCompState` or any support invariant on the input state.

## What is here

* **Abstract duality and branching lemmas**: `norm_sq_comm_selfAdjoint_proj_le` turns a one-sided
  cross-block bound `‖P (L (ψ - P ψ))‖ ≤ α * ‖ψ - P ψ‖` into the full commutator bound
  `‖(L P - P L) φ‖ ≤ α * ‖φ‖`; `diagBranchOp` and `realBranchOp` formalize controlled branching
  `V₀ (I - P) + V₁ P` and its conjugation `L ∘ diagBranchOp ∘ L`, yielding
  `norm_realBranchOp_sub_diagBranchOp_le` (`≤ 2 * α * ‖ψ‖`) and
  `abs_measProb_realBranchOp_sub_diagBranchOp_le` (`≤ 2 * α`).
* **Single-coordinate decompression commutator**: `norm_sq_comm_stdDecompLocal_subsetProj_le` and
  `norm_comm_stdDecompLocal_subsetProj_le` prove
  `‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ≤ √(2 * p) * ‖φ‖`
  whenever `(|T| : ℝ) / 2 ^ m ≤ p`, for arbitrary `φ : QState (Option (BitVec m))`.
* **Entangled and dynamic-coordinate DB lifts**: `decompLocalAt`, `subsetProjAt`, `decompAtDB`,
  and `subsetProjAtDB` lift the commutator and validation bounds to arbitrary entangled states
  `QState (A × Option (BitVec m))` and `QState (A × DB X m)` with coordinate selector
  `coord : A → X`, keeping `p` completely general and specializing to `(2 : ℝ) ^ (-γ)` via
  `abs_measProb_real_vs_diag_db_of_spread_le`.
* **Full-decompression equivalence**: `decompAll_conj_singleCoord_eq_decompAtDB` shows that for
  any operator acting only on the selected coordinate `coord a`, conjugating by full-database
  decompression equals conjugating by `decompAtDB coord`.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Abstract self-adjoint commutator and real-vs-diagonal branching -/

/-- **Two-sided commutator from one-sided cross-block bound.** If `L` is self-adjoint, `P` is an
orthogonal projector, and `‖P (L (ψ - P ψ))‖ ≤ α * ‖ψ - P ψ‖` for all `ψ`, then
`‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖` for all `φ`. -/
theorem norm_comm_selfAdjoint_proj_le {ι : Type*} [Fintype ι]
    {L P : QState ι →ₗ[ℂ] QState ι} {α : ℝ} (hα : 0 ≤ α)
    (hLsa : ∀ u v : QState ι, ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ)
    (hP : IsProj P)
    (hcross : ∀ ψ : QState ι, ‖P (L (ψ - P ψ))‖ ≤ α * ‖ψ - P ψ‖)
    (φ : QState ι) :
    ‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖ := by
  -- Step 1: bound the opposite off-diagonal block `w = (I - P) L (P φ)` by duality.
  set w : QState ι := L (P φ) - P (L (P φ))
  have hw_proj : P w = 0 := by
    simp only [w, map_sub, hP.idem, sub_self]
  have hw_compl : w - P w = w := by rw [hw_proj, sub_zero]
  have hw_sq : ‖w‖ ^ 2 ≤ α * ‖w‖ * ‖P φ‖ := by
    have hinner : ⟪w, w⟫_ℂ = ⟪P (L w), P φ⟫_ℂ := by
      calc ⟪w, w⟫_ℂ
          = ⟪w, L (P φ)⟫_ℂ - ⟪w, P (L (P φ))⟫_ℂ := by rw [← inner_sub_right]
        _ = ⟪w, L (P φ)⟫_ℂ := by rw [← hP.selfAdjoint w (L (P φ)), hw_proj, inner_zero_left, sub_zero]
        _ = ⟪L w, P φ⟫_ℂ := (hLsa w (P φ)).symm
        _ = ⟪L w, P (P φ)⟫_ℂ := by rw [hP.idem]
        _ = ⟪P (L w), P φ⟫_ℂ := (hP.selfAdjoint (L w) (P φ)).symm
    have hre : ‖w‖ ^ 2 = RCLike.re ⟪P (L w), P φ⟫_ℂ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    calc ‖w‖ ^ 2
        = RCLike.re ⟪P (L w), P φ⟫_ℂ := hre
      _ ≤ ‖⟪P (L w), P φ⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖P (L w)‖ * ‖P φ‖ := norm_inner_le_norm _ _
      _ ≤ (α * ‖w‖) * ‖P φ‖ := by
          have hc := hcross w
          rw [hw_compl] at hc
          exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hw_le : ‖w‖ ≤ α * ‖P φ‖ := by
    by_cases h0 : ‖w‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
      nlinarith
  -- Step 2: combine both orthogonal blocks of `[L, P] φ` via Pythagoras.
  set c : QState ι := L (P φ) - P (L φ)
  have hPc : P c = -(P (L (φ - P φ))) := by
    simp only [c, map_sub, hP.idem]; abel
  have hQc : c - P c = w := by
    simp only [c, w, hPc, map_sub]; abel
  have hc_sq : ‖c‖ ^ 2 ≤ (α * ‖φ‖) ^ 2 := by
    have h1 : ‖P c‖ ^ 2 ≤ α ^ 2 * ‖φ - P φ‖ ^ 2 := by
      rw [hPc, norm_neg]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hcross φ) 2
      rwa [mul_pow] at hsq
    have h2 : ‖c - P c‖ ^ 2 ≤ α ^ 2 * ‖P φ‖ ^ 2 := by
      rw [hQc]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      rwa [mul_pow] at hsq
    calc ‖c‖ ^ 2
        = ‖P c‖ ^ 2 + ‖c - P c‖ ^ 2 := hP.pythagoras c
      _ ≤ α ^ 2 * (‖P φ‖ ^ 2 + ‖φ - P φ‖ ^ 2) := by linarith
      _ = α ^ 2 * ‖φ‖ ^ 2 := by rw [← hP.pythagoras φ]
      _ = (α * ‖φ‖) ^ 2 := by ring
  nlinarith [norm_nonneg c, mul_nonneg hα (norm_nonneg φ)]

/-- Squared-norm form of `norm_comm_selfAdjoint_proj_le`. -/
theorem norm_sq_comm_selfAdjoint_proj_le {ι : Type*} [Fintype ι]
    {L P : QState ι →ₗ[ℂ] QState ι} {α : ℝ} (hα : 0 ≤ α)
    (hLsa : ∀ u v : QState ι, ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ)
    (hP : IsProj P)
    (hcross : ∀ ψ : QState ι, ‖P (L (ψ - P ψ))‖ ≤ α * ‖ψ - P ψ‖)
    (φ : QState ι) :
    ‖L (P φ) - P (L φ)‖ ^ 2 ≤ α ^ 2 * ‖φ‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_comm_selfAdjoint_proj_le hα hLsa hP hcross φ) 2
  rwa [mul_pow] at h

/-- Diagonal controlled-branch operator `V₀ (I - P) + V₁ P`. -/
def diagBranchOp {ι : Type*}
    (V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) : QState ι →ₗ[ℂ] QState ι :=
  V₀.comp (LinearMap.id - P) + V₁.comp P

/-- Evaluation formula for `diagBranchOp V₀ V₁ P`. -/
theorem diagBranchOp_apply {ι : Type*}
    (V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) :
    diagBranchOp V₀ V₁ P ψ = V₀ (ψ - P ψ) + V₁ (P ψ) := rfl

/-- Standard-basis (decompressed) controlled-branch operator `L ∘ (V₀ (I - P) + V₁ P) ∘ L`. -/
def realBranchOp {ι : Type*}
    (L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) : QState ι →ₗ[ℂ] QState ι :=
  L.comp ((diagBranchOp V₀ V₁ P).comp L)

/-- Evaluation formula for `realBranchOp L V₀ V₁ P`. -/
theorem realBranchOp_apply {ι : Type*}
    (L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) :
    realBranchOp L V₀ V₁ P ψ = L (V₀ (L ψ - P (L ψ)) + V₁ (P (L ψ))) := rfl

/-- `diagBranchOp V₀ V₁ P` is unitary whenever `V₀, V₁` are unitary and commute with `P`. -/
theorem diagBranchOp_isUnitary {ι : Type*} [Fintype ι]
    {V₀ V₁ P : QState ι →ₗ[ℂ] QState ι}
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁) (hP : IsProj P)
    (hcomm₀ : ∀ ψ, P (V₀ ψ) = V₀ (P ψ)) (hcomm₁ : ∀ ψ, P (V₁ ψ) = V₁ (P ψ)) :
    IsUnitary (diagBranchOp V₀ V₁ P) := by
  intro ψ φ
  have hQ_inner : ∀ u v : QState ι, ⟪P u, v - P v⟫_ℂ = 0 := fun u v => by
    rw [inner_sub_right, ← hP.selfAdjoint (P u) v, hP.idem, sub_self]
  have horth₁ : ⟪V₀ (ψ - P ψ), V₁ (P φ)⟫_ℂ = 0 := by
    have hp0 : P (V₀ (ψ - P ψ)) = 0 := by rw [hcomm₀, map_sub, hP.idem, sub_self, map_zero]
    have hp1 : V₁ (P φ) = P (V₁ (P φ)) := by rw [hcomm₁, hP.idem]
    rw [hp1, ← hP.selfAdjoint, hp0, inner_zero_left]
  have horth₂ : ⟪V₁ (P ψ), V₀ (φ - P φ)⟫_ℂ = 0 := by
    have hp1 : V₁ (P ψ) = P (V₁ (P ψ)) := by rw [hcomm₁, hP.idem]
    have hp0 : P (V₀ (φ - P φ)) = 0 := by rw [hcomm₀, map_sub, hP.idem, sub_self, map_zero]
    rw [hp1, hP.selfAdjoint, hp0, inner_zero_right]
  calc ⟪diagBranchOp V₀ V₁ P ψ, diagBranchOp V₀ V₁ P φ⟫_ℂ
      = ⟪V₀ (ψ - P ψ), V₀ (φ - P φ)⟫_ℂ + ⟪V₀ (ψ - P ψ), V₁ (P φ)⟫_ℂ +
          ⟪V₁ (P ψ), V₀ (φ - P φ)⟫_ℂ + ⟪V₁ (P ψ), V₁ (P φ)⟫_ℂ := by
          simp only [diagBranchOp_apply, inner_add_left, inner_add_right]; ring
    _ = ⟪ψ - P ψ, φ - P φ⟫_ℂ + ⟪P ψ, P φ⟫_ℂ := by
          rw [horth₁, horth₂, hV₀, hV₁]; ring
    _ = ⟪ψ, φ⟫_ℂ := by
          have h1 : ⟪ψ - P ψ, P φ⟫_ℂ = 0 := by
            rw [← inner_conj_symm, hQ_inner φ ψ, map_zero]
          have h2 : ⟪P ψ, φ - P φ⟫_ℂ = 0 := hQ_inner ψ φ
          conv_rhs => rw [show ψ = (ψ - P ψ) + P ψ by abel, show φ = (φ - P φ) + P φ by abel]
          simp only [inner_add_left, inner_add_right, h1, h2]; ring

/-- `realBranchOp L V₀ V₁ P` is unitary whenever `L` and `diagBranchOp V₀ V₁ P` are unitary. -/
theorem realBranchOp_isUnitary {ι : Type*} [Fintype ι]
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι}
    (hL : IsUnitary L) (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁) (hP : IsProj P)
    (hcomm₀ : ∀ ψ, P (V₀ ψ) = V₀ (P ψ)) (hcomm₁ : ∀ ψ, P (V₁ ψ) = V₁ (P ψ)) :
    IsUnitary (realBranchOp L V₀ V₁ P) :=
  hL.comp ((diagBranchOp_isUnitary hV₀ hV₁ hP hcomm₀ hcomm₁).comp hL)

/-- Exact algebraic identity expressing `realBranchOp - diagBranchOp` through `[L, P]`. -/
theorem realBranchOp_sub_diagBranchOp_apply {ι : Type*}
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι}
    (hLinvol : ∀ ψ, L (L ψ) = ψ)
    (hLV₀ : ∀ ψ, L (V₀ ψ) = V₀ (L ψ)) (hLV₁ : ∀ ψ, L (V₁ ψ) = V₁ (L ψ))
    (ψ : QState ι) :
    realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ =
      V₁ (L (P (L ψ)) - P (L (L ψ))) - V₀ (L (P (L ψ)) - P (L (L ψ))) := by
  simp only [realBranchOp_apply, diagBranchOp_apply, map_add, map_sub, hLV₀, hLV₁, hLinvol]
  abel

/-- **Abstract real-vs-diagonal validation difference bound.** When `L` is unitary and involutive,
`V₀, V₁` are unitary and commute with `L`, and `‖[L, P] φ‖ ≤ α * ‖φ‖`,
`‖(realBranchOp L V₀ V₁ P - diagBranchOp V₀ V₁ P) ψ‖ ≤ 2 * α * ‖ψ‖`. -/
theorem norm_realBranchOp_sub_diagBranchOp_le {ι : Type*} [Fintype ι]
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι} {α : ℝ}
    (hL : IsUnitary L) (hLinvol : ∀ ψ, L (L ψ) = ψ)
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁)
    (hLV₀ : ∀ ψ, L (V₀ ψ) = V₀ (L ψ)) (hLV₁ : ∀ ψ, L (V₁ ψ) = V₁ (L ψ))
    (hcomm : ∀ φ, ‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖)
    (ψ : QState ι) :
    ‖realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ‖ ≤ 2 * α * ‖ψ‖ := by
  rw [realBranchOp_sub_diagBranchOp_apply hLinvol hLV₀ hLV₁]
  set w := L (P (L ψ)) - P (L (L ψ))
  calc ‖V₁ w - V₀ w‖
      ≤ ‖V₁ w‖ + ‖V₀ w‖ := norm_sub_le _ _
    _ = 2 * ‖w‖ := by rw [hV₁.norm_eq, hV₀.norm_eq]; ring
    _ ≤ 2 * (α * ‖L ψ‖) := by gcongr; exact hcomm (L ψ)
    _ = 2 * α * ‖ψ‖ := by rw [hL.norm_eq]; ring

/-- Squared-norm form of `norm_realBranchOp_sub_diagBranchOp_le`. -/
theorem norm_sq_realBranchOp_sub_diagBranchOp_le {ι : Type*} [Fintype ι]
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι} {α : ℝ}
    (hL : IsUnitary L) (hLinvol : ∀ ψ, L (L ψ) = ψ)
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁)
    (hLV₀ : ∀ ψ, L (V₀ ψ) = V₀ (L ψ)) (hLV₁ : ∀ ψ, L (V₁ ψ) = V₁ (L ψ))
    (hcomm : ∀ φ, ‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖)
    (ψ : QState ι) :
    ‖realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ‖ ^ 2 ≤ 4 * α ^ 2 * ‖ψ‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_realBranchOp_sub_diagBranchOp_le hL hLinvol hV₀ hV₁ hLV₀ hLV₁ hcomm ψ) 2
  calc _ ≤ (2 * α * ‖ψ‖) ^ 2 := h
    _ = 4 * α ^ 2 * ‖ψ‖ ^ 2 := by ring

/-- **Abstract measurement-probability difference bound for real-vs-diagonal validation.**
Using the equal-norm reflection bound `abs_measProb_sub_le_of_norm_eq`, any post-processing unitary
`U` and orthogonal projector `M` distinguish `realBranchOp` from `diagBranchOp` by at most `2 * α`. -/
theorem abs_measProb_realBranchOp_sub_diagBranchOp_le {ι : Type*} [Fintype ι]
    {L V₀ V₁ P M U : QState ι →ₗ[ℂ] QState ι} {α : ℝ} (hα : 0 ≤ α)
    (hL : IsUnitary L) (hLinvol : ∀ ψ, L (L ψ) = ψ)
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁) (hP : IsProj P)
    (hLV₀ : ∀ ψ, L (V₀ ψ) = V₀ (L ψ)) (hLV₁ : ∀ ψ, L (V₁ ψ) = V₁ (L ψ))
    (hPV₀ : ∀ ψ, P (V₀ ψ) = V₀ (P ψ)) (hPV₁ : ∀ ψ, P (V₁ ψ) = V₁ (P ψ))
    (hcomm : ∀ φ, ‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖)
    (hM : IsProj M) (hU : IsUnitary U)
    {ψ : QState ι} (hψ : ‖ψ‖ ≤ 1) :
    |measProb M (U (realBranchOp L V₀ V₁ P ψ)) - measProb M (U (diagBranchOp V₀ V₁ P ψ))| ≤
      2 * α := by
  have hD := diagBranchOp_isUnitary hV₀ hV₁ hP hPV₀ hPV₁
  have hR := realBranchOp_isUnitary hL hV₀ hV₁ hP hPV₀ hPV₁
  have hnorm_eq : ‖U (realBranchOp L V₀ V₁ P ψ)‖ = ‖U (diagBranchOp V₀ V₁ P ψ)‖ := by
    rw [hU.norm_eq, hU.norm_eq, hR.norm_eq, hD.norm_eq]
  have hnorm_le : ‖U (realBranchOp L V₀ V₁ P ψ)‖ ≤ 1 := by
    rw [hU.norm_eq, hR.norm_eq]; exact hψ
  calc |measProb M (U (realBranchOp L V₀ V₁ P ψ)) - measProb M (U (diagBranchOp V₀ V₁ P ψ))|
      ≤ ‖U (realBranchOp L V₀ V₁ P ψ) - U (diagBranchOp V₀ V₁ P ψ)‖ :=
          abs_measProb_sub_le_of_norm_eq hM hnorm_eq hnorm_le
    _ = ‖realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ‖ := hU.dist_eq _ _
    _ ≤ 2 * α * ‖ψ‖ := norm_realBranchOp_sub_diagBranchOp_le hL hLinvol hV₀ hV₁ hLV₀ hLV₁ hcomm ψ
    _ ≤ 2 * α := by nlinarith

/-! ## Single-coordinate decompression commutator (no `ValidCompState` required) -/

/-- General single-coordinate unqueried bound with no `ValidCompState` precondition: if `φ`
vanishes on `{some y | y ∈ T}`, then `‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤
2 * (|T| / 2 ^ m) * ‖φ‖ ^ 2`. Re-proved here so `LocalValidation` does not depend on
`LiveCompressed`. -/
private theorem local_subsetProj_stdDecompLocal_of_disj {m : ℕ} (T : Finset (BitVec m))
    {φ : QState (Option (BitVec m))} (hdisj : ∀ y ∈ T, φ (some y) = 0) :
    ‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤
      2 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  set c : ℂ := -((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y')) +
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none
  have hcs : ‖∑ y' : BitVec m, φ (some y')‖ ^ 2 ≤
      (2 ^ m : ℝ) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
    have h1 := norm_sum_le (Finset.univ : Finset (BitVec m)) (fun y' => φ (some y'))
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitVec m)))
      (f := fun y' => ‖φ (some y')‖)
    simp only [Finset.card_univ, card_bitVec, Nat.cast_pow, Nat.cast_ofNat] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hc_sq : ‖c‖ ^ 2 ≤ (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
    have ht1 : ‖-((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y'))‖ ^ 2 ≤
        (1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
      rw [norm_mul, norm_neg, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hpos)]
      calc (1 / (2 ^ m : ℝ)) ^ 2 * ‖∑ y' : BitVec m, φ (some y')‖ ^ 2
          ≤ (1 / (2 ^ m : ℝ)) ^ 2 * ((2 ^ m : ℝ) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2) := by
            gcongr
        _ = (1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
            field_simp [ne_of_gt hpos]
    have ht2 : ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none‖ ^ 2 =
        (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)),
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
    have hadd : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v => by
      have := norm_add_le u v
      nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]
    have hns := QState.norm_sq_eq φ
    rw [Fintype.sum_option] at hns
    calc ‖c‖ ^ 2
        ≤ 2 * (‖-((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y'))‖ ^ 2 +
            ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none‖ ^ 2) := hadd _ _
      _ ≤ 2 * ((1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 +
            (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2) := by linarith
      _ = (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by rw [hns]; ring
  rw [QState.norm_sq_eq, Fintype.sum_option]
  simp only [subsetProj_apply_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, subsetProj_apply_some]
  have hterm : ∀ y : BitVec m,
      ‖if y ∈ T then stdDecompLocal m φ (some y) else 0‖ ^ 2 =
        if y ∈ T then ‖c‖ ^ 2 else 0 := fun y => by
    by_cases hy : y ∈ T
    · simp only [hy, ↓reduceIte]
      rw [stdDecompLocal_apply_some, hdisj y hy, zero_sub]
      simp [c]
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  calc (T.card : ℝ) * ‖c‖ ^ 2
      ≤ (T.card : ℝ) * ((2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2) := by gcongr
    _ = 2 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by ring

/-- **Local decompression commutator bound (single coordinate, arbitrary state).**
For any subset `T : Finset (BitVec m)` with `(|T| : ℝ) / 2 ^ m ≤ p` and any state
`φ : QState (Option (BitVec m))` (no `ValidCompState` precondition),
`‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ≤ √(2 * p) * ‖φ‖`. -/
theorem norm_comm_stdDecompLocal_subsetProj_le {m : ℕ} (T : Finset (BitVec m))
    {p : ℝ} (hp : (T.card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (φ : QState (Option (BitVec m))) :
    ‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ≤
      Real.sqrt (2 * p) * ‖φ‖ := by
  have hp_nn : 0 ≤ p := (by positivity : (0 : ℝ) ≤ (T.card : ℝ) / (2 ^ m : ℝ)).trans hp
  refine norm_comm_selfAdjoint_proj_le (Real.sqrt_nonneg (2 * p))
    (stdDecompLocal_selfAdjoint m) (subsetProj_isProj T) (fun ψ => ?_) φ
  have hdisj : ∀ y ∈ T, (ψ - subsetProj T ψ) (some y) = 0 := fun y hy => by
    change ψ (some y) - subsetProj T ψ (some y) = 0
    simp [hy]
  have hsq : ‖subsetProj T (stdDecompLocal m (ψ - subsetProj T ψ))‖ ^ 2 ≤
      (Real.sqrt (2 * p) * ‖ψ - subsetProj T ψ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    calc ‖subsetProj T (stdDecompLocal m (ψ - subsetProj T ψ))‖ ^ 2
        ≤ 2 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖ψ - subsetProj T ψ‖ ^ 2 :=
          local_subsetProj_stdDecompLocal_of_disj T hdisj
      _ ≤ 2 * p * ‖ψ - subsetProj T ψ‖ ^ 2 := by gcongr
  nlinarith [norm_nonneg (subsetProj T (stdDecompLocal m (ψ - subsetProj T ψ))),
    mul_nonneg (Real.sqrt_nonneg (2 * p)) (norm_nonneg (ψ - subsetProj T ψ))]

/-- Squared-norm form of `norm_comm_stdDecompLocal_subsetProj_le`. -/
theorem norm_sq_comm_stdDecompLocal_subsetProj_le {m : ℕ} (T : Finset (BitVec m))
    {p : ℝ} (hp : (T.card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (φ : QState (Option (BitVec m))) :
    ‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤
      2 * p * ‖φ‖ ^ 2 := by
  have hp_nn : 0 ≤ p := (by positivity : (0 : ℝ) ≤ (T.card : ℝ) / (2 ^ m : ℝ)).trans hp
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_comm_stdDecompLocal_subsetProj_le T hp φ) 2
  rwa [mul_pow, Real.sq_sqrt (by linarith)] at h

/-- **Exact-density local decompression commutator bound** at `p = |T| / 2 ^ m`. -/
theorem norm_comm_stdDecompLocal_subsetProj_card_le {m : ℕ} (T : Finset (BitVec m))
    (φ : QState (Option (BitVec m))) :
    ‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ≤
      Real.sqrt (2 * ((T.card : ℝ) / (2 ^ m : ℝ))) * ‖φ‖ :=
  norm_comm_stdDecompLocal_subsetProj_le T le_rfl φ

/-! ## Entangled fiberwise lift on `A × Option (BitVec m)` -/

/-- Lift `stdDecompLocal m` to act on the `Option (BitVec m)` register, leaving `A` untouched. -/
noncomputable def decompLocalAt {A : Type*} (m : ℕ) :
    QState (A × Option (BitVec m)) →ₗ[ℂ] QState (A × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun q =>
    stdDecompLocal m (WithLp.toLp 2 fun d => ψ (q.1, d)) q.2
  map_add' ψ φ := by
    ext ⟨a, d⟩
    exact congrArg (· d) (map_add (stdDecompLocal m)
      (WithLp.toLp 2 fun d' => ψ (a, d')) (WithLp.toLp 2 fun d' => φ (a, d')))
  map_smul' c ψ := by
    ext ⟨a, d⟩
    exact congrArg (· d) (map_smul (stdDecompLocal m) c (WithLp.toLp 2 fun d' => ψ (a, d')))

/-- Coordinate formula for `decompLocalAt m`. -/
theorem decompLocalAt_apply {A : Type*} (m : ℕ) (ψ : QState (A × Option (BitVec m)))
    (a : A) (d : Option (BitVec m)) :
    decompLocalAt m ψ (a, d) = stdDecompLocal m (WithLp.toLp 2 fun d' => ψ (a, d')) d := rfl

/-- `decompLocalAt m` is involutive. -/
theorem decompLocalAt_apply_self {A : Type*} (m : ℕ) (ψ : QState (A × Option (BitVec m))) :
    decompLocalAt m (decompLocalAt m ψ) = ψ := by
  ext ⟨a, d⟩
  exact congrArg (· d) (stdDecompLocal_apply_self m (WithLp.toLp 2 fun d' => ψ (a, d')))

/-- `decompLocalAt m` is self-adjoint. -/
theorem decompLocalAt_selfAdjoint {A : Type*} [Fintype A] (m : ℕ)
    (ψ φ : QState (A × Option (BitVec m))) :
    ⟪decompLocalAt m ψ, φ⟫_ℂ = ⟪ψ, decompLocalAt m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa [QState.inner_eq_sum, decompLocalAt_apply] using
    stdDecompLocal_selfAdjoint m (WithLp.toLp 2 fun d => ψ (a, d))
      (WithLp.toLp 2 fun d => φ (a, d))

/-- `decompLocalAt m` is unitary. -/
theorem decompLocalAt_isUnitary {A : Type*} [Fintype A] (m : ℕ) :
    IsUnitary (decompLocalAt (A := A) m) := fun ψ φ => by
  rw [decompLocalAt_selfAdjoint, decompLocalAt_apply_self]

/-- Fiberwise subset projector on `QState (A × Option (BitVec m))`, allowing the bad subset
`T a : Finset (BitVec m)` to depend arbitrarily on the entangled register `a : A`. -/
def subsetProjAt {A : Type*} {m : ℕ} (T : A → Finset (BitVec m)) :
    QState (A × Option (BitVec m)) →ₗ[ℂ] QState (A × Option (BitVec m)) :=
  coordProj {q : A × Option (BitVec m) | inSubsetOpt (T q.1) q.2}

/-- `subsetProjAt T` is an orthogonal projector. -/
theorem subsetProjAt_isProj {A : Type*} [Fintype A] {m : ℕ} (T : A → Finset (BitVec m)) :
    IsProj (subsetProjAt T) := coordProj_isProj _

/-- Fiberwise coordinate evaluation of `subsetProjAt T`. -/
theorem subsetProjAt_apply {A : Type*} {m : ℕ} (T : A → Finset (BitVec m))
    (ψ : QState (A × Option (BitVec m))) (a : A) (d : Option (BitVec m)) :
    subsetProjAt T ψ (a, d) = subsetProj (T a) (WithLp.toLp 2 fun d' => ψ (a, d')) d := by
  cases d <;> rfl

/-- **Entangled local decompression commutator bound (squared norm).** -/
theorem norm_sq_comm_decompLocalAt_subsetProjAt_le {A : Type*} [Fintype A] {m : ℕ}
    (T : A → Finset (BitVec m)) {p : ℝ} (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × Option (BitVec m))) :
    ‖decompLocalAt m (subsetProjAt T ψ) - subsetProjAt T (decompLocalAt m ψ)‖ ^ 2 ≤
      2 * p * ‖ψ‖ ^ 2 := by
  rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  set φ : QState (Option (BitVec m)) := WithLp.toLp 2 fun d => ψ (a, d)
  have hlhs : ∑ d : Option (BitVec m),
      ‖(decompLocalAt m (subsetProjAt T ψ) - subsetProjAt T (decompLocalAt m ψ)) (a, d)‖ ^ 2 =
      ‖stdDecompLocal m (subsetProj (T a) φ) - subsetProj (T a) (stdDecompLocal m φ)‖ ^ 2 := by
    rw [QState.norm_sq_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    cases d <;> rfl
  rw [hlhs, show ∑ d : Option (BitVec m), ‖ψ (a, d)‖ ^ 2 = ‖φ‖ ^ 2 from (QState.norm_sq_eq φ).symm]
  exact norm_sq_comm_stdDecompLocal_subsetProj_le (T a) (hp a) φ

/-- **Entangled local decompression commutator bound:** `‖[L, P_T] ψ‖ ≤ √(2 * p) * ‖ψ‖`. -/
theorem norm_comm_decompLocalAt_subsetProjAt_le {A : Type*} [Fintype A] {m : ℕ}
    (T : A → Finset (BitVec m)) {p : ℝ} (hp_nn : 0 ≤ p)
    (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × Option (BitVec m))) :
    ‖decompLocalAt m (subsetProjAt T ψ) - subsetProjAt T (decompLocalAt m ψ)‖ ≤
      Real.sqrt (2 * p) * ‖ψ‖ := by
  have hsq := norm_sq_comm_decompLocalAt_subsetProjAt_le T hp ψ
  have hrhs : (Real.sqrt (2 * p) * ‖ψ‖) ^ 2 = 2 * p * ‖ψ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [norm_nonneg (decompLocalAt m (subsetProjAt T ψ) - subsetProjAt T (decompLocalAt m ψ)),
    mul_nonneg (Real.sqrt_nonneg (2 * p)) (norm_nonneg ψ)]

/-! ## Dynamic-coordinate DB lift on `A × DB X m` -/

/-- Reindexing equivalence pulling coordinate `coord a` out of `DB X m` into the right factor. -/
def dbDynamicSplitEquiv {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X) :
    (A × DB X m) ≃ ((a : A) × DBRest X m (coord a)) × Option (BitVec m) where
  toFun q := (⟨q.1, fun u => q.2 u.1⟩, q.2 (coord q.1))
  invFun r := (r.1.1, dbMerge (coord r.1.1) r.1.2 r.2)
  left_inv q := by
    refine Prod.ext rfl (funext fun x => ?_)
    by_cases h : x = coord q.1
    · subst h; simp
    · simp [dbMerge_ne h]
  right_inv r := by
    rcases r with ⟨⟨a, D_rest⟩, d⟩
    refine Prod.ext ?_ (by simp)
    exact Sigma.ext rfl (heq_of_eq (funext fun u => by simp [dbMerge_ne u.2]))

/-- Local decompression of database coordinate `coord a` on `QState (A × DB X m)`. -/
noncomputable def decompAtDB {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    ∑ d' : Option (BitVec m),
      stdDecompMat m (q.2 (coord q.1)) d' * ψ (q.1, Function.update q.2 (coord q.1) d')
  map_add' ψ φ := by ext ⟨a, D⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨a, D⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d' _ => by ring

/-- Coordinate formula for `decompAtDB m coord`. -/
theorem decompAtDB_apply {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X)
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m) :
    decompAtDB m coord ψ (a, D) =
      ∑ d' : Option (BitVec m),
        stdDecompMat m (D (coord a)) d' * ψ (a, Function.update D (coord a) d') := rfl

/-- Fiberwise formula expressing `decompAtDB m coord` as `decompLocalAt m` along
`dbDynamicSplitEquiv m coord`. -/
private theorem decompAtDB_conj_split {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X)
    (ψ : QState (A × DB X m)) :
    (fun r : ((a : A) × DBRest X m (coord a)) × Option (BitVec m) =>
      decompAtDB m coord ψ ((dbDynamicSplitEquiv m coord).symm r)) =
    fun r => decompLocalAt m
      (WithLp.toLp 2 fun r' => ψ ((dbDynamicSplitEquiv m coord).symm r')) r := by
  funext ⟨⟨a, D_rest⟩, d⟩
  simp only [dbDynamicSplitEquiv, Equiv.coe_fn_symm_mk, decompAtDB_apply, dbMerge_self,
    update_dbMerge, decompLocalAt_apply, stdDecompLocal_apply]

/-- `decompAtDB m coord` is involutive. -/
theorem decompAtDB_apply_self {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X)
    (ψ : QState (A × DB X m)) :
    decompAtDB m coord (decompAtDB m coord ψ) = ψ := by
  ext ⟨a, D⟩
  let e := dbDynamicSplitEquiv m coord
  obtain ⟨⟨⟨a', D_rest⟩, d⟩, heq⟩ := e.symm.surjective (a, D)
  rw [← heq]
  have h1 := congrFun (decompAtDB_conj_split m coord (decompAtDB m coord ψ)) (⟨a', D_rest⟩, d)
  have h2 : (WithLp.toLp 2 fun r' => decompAtDB m coord ψ (e.symm r')) =
      decompLocalAt m (WithLp.toLp 2 fun r' => ψ (e.symm r')) := by
    ext r'; exact congrFun (decompAtDB_conj_split m coord ψ) r'
  rw [h1, h2, decompLocalAt_apply_self]

/-- `decompAtDB m coord` is unitary. -/
theorem decompAtDB_isUnitary {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) :
    IsUnitary (decompAtDB (A := A) (X := X) m coord) := fun ψ φ => by
  let e := dbDynamicSplitEquiv m coord
  have hstep : ∀ χ : QState (A × DB X m),
      (WithLp.toLp 2 fun r => decompAtDB m coord χ (e.symm r)) =
        decompLocalAt m (WithLp.toLp 2 fun r => χ (e.symm r)) :=
    fun χ => by ext r; exact congrFun (decompAtDB_conj_split m coord χ) r
  calc ⟪decompAtDB m coord ψ, decompAtDB m coord φ⟫_ℂ
      = ⟪decompLocalAt m (WithLp.toLp 2 fun r => ψ (e.symm r)),
          decompLocalAt m (WithLp.toLp 2 fun r => φ (e.symm r))⟫_ℂ := by
          simp only [QState.inner_eq_sum]
          rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← hstep ψ, ← hstep φ]
    _ = ⟪(WithLp.toLp 2 fun r => ψ (e.symm r) : QState _),
          WithLp.toLp 2 fun r => φ (e.symm r)⟫_ℂ := decompLocalAt_isUnitary m _ _
    _ = ⟪ψ, φ⟫_ℂ := by
          simp only [QState.inner_eq_sum]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- Dynamic-coordinate subset projector on `QState (A × DB X m)` checking
`D (coord a) ∈ {some v | v ∈ T a}`. -/
def subsetProjAtDB {A X : Type*} {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m)) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) :=
  coordProj {q : A × DB X m | inSubsetOpt (T q.1) (q.2 (coord q.1))}

/-- `subsetProjAtDB coord T` is an orthogonal projector. -/
theorem subsetProjAtDB_isProj {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X] {m : ℕ}
    (coord : A → X) (T : A → Finset (BitVec m)) :
    IsProj (subsetProjAtDB coord T) := coordProj_isProj _

/-- **Dynamic-coordinate decompression commutator bound (squared norm, arbitrary state).** -/
theorem norm_sq_comm_decompAtDB_subsetProjAtDB_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    {p : ℝ} (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDB m coord (subsetProjAtDB coord T ψ) -
      subsetProjAtDB coord T (decompAtDB m coord ψ)‖ ^ 2 ≤ 2 * p * ‖ψ‖ ^ 2 := by
  have hsum_split : ∀ (χ : QState (A × DB X m)),
      ‖χ‖ ^ 2 = ∑ a : A, ∑ D_rest : DBRest X m (coord a),
        ‖(WithLp.toLp 2 fun d : Option (BitVec m) =>
          χ (a, dbMerge (coord a) D_rest d) : QState (Option (BitVec m)))‖ ^ 2 := fun χ => by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
      (fun q : DBRest X m (coord a) × Option (BitVec m) =>
        ‖χ (a, dbMerge (coord a) q.1 q.2)‖ ^ 2)
      (fun D : DB X m => ‖χ (a, D)‖ ^ 2) (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D_rest _ => ?_
    exact (QState.norm_sq_eq (WithLp.toLp 2 fun d : Option (BitVec m) =>
      χ (a, dbMerge (coord a) D_rest d))).symm
  rw [hsum_split, hsum_split ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun D_rest _ => ?_
  set φ : QState (Option (BitVec m)) :=
    WithLp.toLp 2 fun d => ψ (a, dbMerge (coord a) D_rest d)
  have hfib : (WithLp.toLp 2 fun d : Option (BitVec m) =>
      (decompAtDB m coord (subsetProjAtDB coord T ψ) -
        subsetProjAtDB coord T (decompAtDB m coord ψ)) (a, dbMerge (coord a) D_rest d)) =
      stdDecompLocal m (subsetProj (T a) φ) - subsetProj (T a) (stdDecompLocal m φ) := by
    ext d
    change decompAtDB m coord (subsetProjAtDB coord T ψ) (a, dbMerge (coord a) D_rest d) -
        subsetProjAtDB coord T (decompAtDB m coord ψ) (a, dbMerge (coord a) D_rest d) = _
    have h1 : decompAtDB m coord (subsetProjAtDB coord T ψ) (a, dbMerge (coord a) D_rest d) =
        stdDecompLocal m (subsetProj (T a) φ) d := by
      rw [decompAtDB_apply, stdDecompLocal_apply, dbMerge_self]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [update_dbMerge]
      simp only [subsetProjAtDB, subsetProj, coordProj_apply, Set.mem_ofPred_eq, dbMerge_self]
      cases d' <;> rfl
    have h2 : subsetProjAtDB coord T (decompAtDB m coord ψ) (a, dbMerge (coord a) D_rest d) =
        subsetProj (T a) (stdDecompLocal m φ) d := by
      simp only [subsetProjAtDB, subsetProj, coordProj_apply, Set.mem_ofPred_eq, dbMerge_self]
      by_cases hd : inSubsetOpt (T a) d
      · simp only [hd, ↓reduceIte, decompAtDB_apply, stdDecompLocal_apply, dbMerge_self]
        refine Finset.sum_congr rfl fun d' _ => by rw [update_dbMerge]
      · simp [hd]
    exact congrArg₂ Sub.sub h1 h2
  rw [hfib]
  exact norm_sq_comm_stdDecompLocal_subsetProj_le (T a) (hp a) φ

/-- **Dynamic-coordinate decompression commutator bound:**
`‖[decompAtDB m coord, subsetProjAtDB coord T] ψ‖ ≤ √(2 * p) * ‖ψ‖`. -/
theorem norm_comm_decompAtDB_subsetProjAtDB_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    {p : ℝ} (hp_nn : 0 ≤ p) (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDB m coord (subsetProjAtDB coord T ψ) -
      subsetProjAtDB coord T (decompAtDB m coord ψ)‖ ≤ Real.sqrt (2 * p) * ‖ψ‖ := by
  have hsq := norm_sq_comm_decompAtDB_subsetProjAtDB_le coord T hp ψ
  have hrhs : (Real.sqrt (2 * p) * ‖ψ‖) ^ 2 = 2 * p * ‖ψ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [norm_nonneg (decompAtDB m coord (subsetProjAtDB coord T ψ) -
      subsetProjAtDB coord T (decompAtDB m coord ψ)),
    mul_nonneg (Real.sqrt_nonneg (2 * p)) (norm_nonneg ψ)]

/-- **Real-vs-diagonal validation norm bound on `QState (A × DB X m)`.**
Compares checking `inSubsetOpt (T a)` after locally decompressing `D (coord a)` against checking
`inSubsetOpt (T a)` directly on the recorded database entry `D (coord a)`. -/
theorem norm_real_vs_diag_db_le {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X] {m : ℕ}
    (coord : A → X) (T : A → Finset (BitVec m))
    {V₀ V₁ : QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m)}
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁)
    (hLV₀ : ∀ ψ, decompAtDB m coord (V₀ ψ) = V₀ (decompAtDB m coord ψ))
    (hLV₁ : ∀ ψ, decompAtDB m coord (V₁ ψ) = V₁ (decompAtDB m coord ψ))
    {p : ℝ} (hp_nn : 0 ≤ p) (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × DB X m)) :
    ‖realBranchOp (decompAtDB m coord) V₀ V₁ (subsetProjAtDB coord T) ψ -
      diagBranchOp V₀ V₁ (subsetProjAtDB coord T) ψ‖ ≤
      2 * Real.sqrt (2 * p) * ‖ψ‖ :=
  norm_realBranchOp_sub_diagBranchOp_le
    (decompAtDB_isUnitary m coord) (decompAtDB_apply_self m coord)
    hV₀ hV₁ hLV₀ hLV₁ (norm_comm_decompAtDB_subsetProjAtDB_le coord T hp_nn hp) ψ

/-- **Real-vs-diagonal validation probability bound on `QState (A × DB X m)`.** -/
theorem abs_measProb_real_vs_diag_db_le {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    {V₀ V₁ M U : QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m)}
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁)
    (hLV₀ : ∀ ψ, decompAtDB m coord (V₀ ψ) = V₀ (decompAtDB m coord ψ))
    (hLV₁ : ∀ ψ, decompAtDB m coord (V₁ ψ) = V₁ (decompAtDB m coord ψ))
    (hPV₀ : ∀ ψ, subsetProjAtDB coord T (V₀ ψ) = V₀ (subsetProjAtDB coord T ψ))
    (hPV₁ : ∀ ψ, subsetProjAtDB coord T (V₁ ψ) = V₁ (subsetProjAtDB coord T ψ))
    (hM : IsProj M) (hU : IsUnitary U)
    {p : ℝ} (hp_nn : 0 ≤ p) (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    {ψ : QState (A × DB X m)} (hψ : ‖ψ‖ ≤ 1) :
    |measProb M (U (realBranchOp (decompAtDB m coord) V₀ V₁ (subsetProjAtDB coord T) ψ)) -
      measProb M (U (diagBranchOp V₀ V₁ (subsetProjAtDB coord T) ψ))| ≤
      2 * Real.sqrt (2 * p) :=
  abs_measProb_realBranchOp_sub_diagBranchOp_le (Real.sqrt_nonneg (2 * p))
    (decompAtDB_isUnitary m coord) (decompAtDB_apply_self m coord)
    hV₀ hV₁ (subsetProjAtDB_isProj coord T) hLV₀ hLV₁ hPV₀ hPV₁
    (norm_comm_decompAtDB_subsetProjAtDB_le coord T hp_nn hp) hM hU hψ

/-- **Spread specialization (`p = 2 ^ (-γ)`).** When `(T a).card ≤ Γ` and `Γ / 2 ^ m ≤ 2 ^ (-γ)`,
the real-vs-diagonal probability difference is at most `2 * √2 * (√(2 ^ γ))⁻¹`. -/
theorem abs_measProb_real_vs_diag_db_of_spread_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m γ Γ : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    (hΓ : ∀ a : A, (T a).card ≤ Γ)
    (hspread : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹)
    {V₀ V₁ M U : QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m)}
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁)
    (hLV₀ : ∀ ψ, decompAtDB m coord (V₀ ψ) = V₀ (decompAtDB m coord ψ))
    (hLV₁ : ∀ ψ, decompAtDB m coord (V₁ ψ) = V₁ (decompAtDB m coord ψ))
    (hPV₀ : ∀ ψ, subsetProjAtDB coord T (V₀ ψ) = V₀ (subsetProjAtDB coord T ψ))
    (hPV₁ : ∀ ψ, subsetProjAtDB coord T (V₁ ψ) = V₁ (subsetProjAtDB coord T ψ))
    (hM : IsProj M) (hU : IsUnitary U)
    {ψ : QState (A × DB X m)} (hψ : ‖ψ‖ ≤ 1) :
    |measProb M (U (realBranchOp (decompAtDB m coord) V₀ V₁ (subsetProjAtDB coord T) ψ)) -
      measProb M (U (diagBranchOp V₀ V₁ (subsetProjAtDB coord T) ψ))| ≤
      2 * Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  have hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹ := fun a =>
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hΓ a)) (by positivity)).trans hspread
  have h := abs_measProb_real_vs_diag_db_le coord T hV₀ hV₁ hLV₀ hLV₁ hPV₀ hPV₁ hM hU
    (by positivity) hp hψ
  calc _ ≤ 2 * Real.sqrt (2 * ((2 : ℝ) ^ γ)⁻¹) := h
    _ = 2 * Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv]; ring

/-! ## Compatibility with full-database decompression -/

/-- Lift `decompAll m` to the `DB X m` factor of `QState (A × DB X m)`. -/
noncomputable def decompAllOnDB {A X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    decompAll m (WithLp.toLp 2 fun D => ψ (q.1, D)) q.2
  map_add' ψ φ := by
    ext ⟨a, D⟩
    exact congrArg (· D) (map_add (decompAll m)
      (WithLp.toLp 2 fun D' => ψ (a, D')) (WithLp.toLp 2 fun D' => φ (a, D')))
  map_smul' c ψ := by
    ext ⟨a, D⟩
    exact congrArg (· D) (map_smul (decompAll m) c (WithLp.toLp 2 fun D' => ψ (a, D')))

/-- Coordinate formula for `decompAllOnDB m`. -/
theorem decompAllOnDB_apply {A X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m) :
    decompAllOnDB m ψ (a, D) =
      ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ (a, D') := rfl

/-- Decompression on all coordinates except `coord a`. -/
noncomputable def decompRestDB {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    ∑ D' : DB X m,
      (if D' (coord q.1) = q.2 (coord q.1) then
        ∏ u : {x' : X // x' ≠ coord q.1}, stdDecompMat m (q.2 u.1) (D' u.1)
       else 0) * ψ (q.1, D')
  map_add' ψ φ := by ext ⟨a, D⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext ⟨a, D⟩; simp [Finset.mul_sum, mul_left_comm]

private theorem prod_stdDecompMat_mul_self_aux {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (f g : α → Option (BitVec m)) :
    (∑ h : α → Option (BitVec m),
      (∏ u : α, stdDecompMat m (f u) (h u)) * (∏ u : α, stdDecompMat m (h u) (g u))) =
      if f = g then (1 : ℂ) else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun u d => stdDecompMat m (f u) d * stdDecompMat m d (g u))]
  simp_rw [stdDecompMat_mul_self]
  by_cases h : f = g
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ g u := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

/-- `decompRestDB m coord` is involutive. -/
theorem decompRestDB_apply_self {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) (ψ : QState (A × DB X m)) :
    decompRestDB m coord (decompRestDB m coord ψ) = ψ := by
  have hmerge : ∀ (φ : QState (A × DB X m)) (a : A)
      (D_rest : DBRest X m (coord a)) (d : Option (BitVec m)),
      decompRestDB m coord φ (a, dbMerge (coord a) D_rest d) =
        ∑ D'_rest : DBRest X m (coord a),
          (∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u) (D'_rest u)) *
            φ (a, dbMerge (coord a) D'_rest d) := fun φ a D_rest d => by
    change ∑ D' : DB X m,
      (if D' (coord a) = dbMerge (coord a) D_rest d (coord a) then
        ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (dbMerge (coord a) D_rest d u.1) (D' u.1)
       else 0) * φ (a, D') = _
    rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
      (fun p : DBRest X m (coord a) × Option (BitVec m) =>
        (if p.2 = d then
          ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u) (p.1 u)
         else 0) * φ (a, dbMerge (coord a) p.1 p.2))
      (fun D' =>
        (if D' (coord a) = dbMerge (coord a) D_rest d (coord a) then
          ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (dbMerge (coord a) D_rest d u.1) (D' u.1)
         else 0) * φ (a, D'))
      (fun ⟨D'_rest, d'⟩ => by
        simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self]
        split_ifs
        · exact congrArg (· * _) (Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2, dbMerge_ne u.2])
        · rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D'_rest _ => ?_
    rw [Finset.sum_eq_single d (fun _ _ h => by simp [h]) (by simp)]
    simp
  ext ⟨a, D⟩
  obtain ⟨⟨D_rest, d⟩, rfl⟩ := (dbSplitEquiv m (coord a)).symm.surjective D
  change decompRestDB m coord (decompRestDB m coord ψ) (a, dbMerge (coord a) D_rest d) =
    ψ (a, dbMerge (coord a) D_rest d)
  rw [hmerge (decompRestDB m coord ψ) a D_rest d]
  have h1 : ∀ D'_rest : DBRest X m (coord a),
      (∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u) (D'_rest u)) *
        decompRestDB m coord ψ (a, dbMerge (coord a) D'_rest d) =
      ∑ D''_rest : DBRest X m (coord a),
        (∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u) (D'_rest u)) *
          ((∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D'_rest u) (D''_rest u)) *
            ψ (a, dbMerge (coord a) D''_rest d)) := fun D'_rest => by
    rw [hmerge ψ a D'_rest d, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun D'_rest _ => h1 D'_rest, Finset.sum_comm]
  have h2 : ∀ D''_rest : DBRest X m (coord a),
      ∑ D'_rest : DBRest X m (coord a),
        (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
          ((∏ u, stdDecompMat m (D'_rest u) (D''_rest u)) *
            ψ (a, dbMerge (coord a) D''_rest d)) =
      (if D_rest = D''_rest then (1 : ℂ) else 0) * ψ (a, dbMerge (coord a) D''_rest d) := by
    intro D''_rest
    calc _ = (∑ D'_rest : DBRest X m (coord a),
              (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
                (∏ u, stdDecompMat m (D'_rest u) (D''_rest u))) *
              ψ (a, dbMerge (coord a) D''_rest d) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := congrArg (· * _) (prod_stdDecompMat_mul_self_aux m D_rest D''_rest)
  rw [Finset.sum_congr rfl fun D''_rest _ => h2 D''_rest,
    Finset.sum_eq_single D_rest (fun _ _ h => by simp [h.symm]) (by simp)]
  simp

/-- Factorization `decompAllOnDB m = decompAtDB m coord ∘ decompRestDB m coord`. -/
theorem decompAllOnDB_eq_comp {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) (ψ : QState (A × DB X m)) :
    decompAllOnDB m ψ = decompAtDB m coord (decompRestDB m coord ψ) := by
  ext ⟨a, D⟩
  rw [decompAllOnDB_apply, decompAtDB_apply]
  have hprod : ∀ D' : DB X m,
      (∏ x : X, stdDecompMat m (D x) (D' x)) =
        stdDecompMat m (D (coord a)) (D' (coord a)) *
          ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1) := fun D' => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (coord a))]
    congr 1
    exact Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [hprod]
  rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
    (fun p : DBRest X m (coord a) × Option (BitVec m) =>
      (stdDecompMat m (D (coord a)) p.2 *
        ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (p.1 u)) *
        ψ (a, dbMerge (coord a) p.1 p.2))
    (fun D' =>
      (stdDecompMat m (D (coord a)) (D' (coord a)) *
        ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1)) *
        ψ (a, D'))
    (fun ⟨D'_rest, d'⟩ => by
      simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self]
      congr 2; exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => ?_
  change _ = stdDecompMat m (D (coord a)) d' *
    ∑ D' : DB X m,
      (if D' (coord a) = Function.update D (coord a) d' (coord a) then
        ∏ u : {x' : X // x' ≠ coord a},
          stdDecompMat m (Function.update D (coord a) d' u.1) (D' u.1)
       else 0) * ψ (a, D')
  rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
    (fun p : DBRest X m (coord a) × Option (BitVec m) =>
      (if p.2 = d' then
        ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (p.1 u)
       else 0) * ψ (a, dbMerge (coord a) p.1 p.2))
    (fun D' =>
      (if D' (coord a) = Function.update D (coord a) d' (coord a) then
        ∏ u : {x' : X // x' ≠ coord a},
          stdDecompMat m (Function.update D (coord a) d' u.1) (D' u.1)
       else 0) * ψ (a, D'))
    (fun ⟨D'_rest, d''⟩ => by
      simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self, Function.update_self]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun u _ => by rw [Function.update_of_ne u.2, dbMerge_ne u.2]),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D'_rest _ => ?_
  rw [Finset.sum_eq_single d' (fun _ _ h => by simp [h]) (by simp)]
  simp [mul_assoc]

/-- **Full-vs-local conjugation identity.** If `R` commutes with decompression at every coordinate
other than `coord a`, then conjugating `R` by `decompAllOnDB m` equals conjugating `R` by
`decompAtDB m coord`. -/
theorem decompAll_conj_singleCoord_eq_decompAtDB {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X)
    (R : QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m))
    (hcomm : ∀ ψ, decompRestDB m coord (R ψ) = R (decompRestDB m coord ψ))
    (ψ : QState (A × DB X m)) :
    decompAllOnDB m (R (decompAllOnDB m ψ)) =
      decompAtDB m coord (R (decompAtDB m coord ψ)) := by
  have hswap : ∀ φ, decompAtDB m coord (decompRestDB m coord φ) =
      decompRestDB m coord (decompAtDB m coord φ) := fun φ => by
    ext ⟨a, D⟩
    rw [decompAtDB_apply]
    change ∑ d' : Option (BitVec m),
      stdDecompMat m (D (coord a)) d' *
        ∑ D' : DB X m,
          (if D' (coord a) = Function.update D (coord a) d' (coord a) then
            ∏ u : {x' : X // x' ≠ coord a},
              stdDecompMat m (Function.update D (coord a) d' u.1) (D' u.1)
           else 0) * φ (a, D') =
      ∑ D' : DB X m,
        (if D' (coord a) = D (coord a) then
          ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1)
         else 0) *
          ∑ d' : Option (BitVec m),
            stdDecompMat m (D' (coord a)) d' * φ (a, Function.update D' (coord a) d')
    have hprod_eq : ∀ (d' : Option (BitVec m)) (D' : DB X m),
        ∏ u : {x' : X // x' ≠ coord a},
            stdDecompMat m (Function.update D (coord a) d' u.1) (D' u.1) =
          ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1) := fun d' D' =>
      Finset.prod_congr rfl fun u _ => by rw [Function.update_of_ne u.2]
    simp_rw [Function.update_self, hprod_eq]
    rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
      (fun p : DBRest X m (coord a) × Option (BitVec m) =>
        (if p.2 = D (coord a) then
          ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (p.1 u)
         else 0) *
          ∑ d' : Option (BitVec m),
            stdDecompMat m p.2 d' * φ (a, dbMerge (coord a) p.1 d'))
      _ (fun ⟨D'_rest, d''⟩ => by
        simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self, update_dbMerge]
        congr 1; congr 1
        exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]),
      Fintype.sum_prod_type]
    have hinner : ∀ d' : Option (BitVec m),
        ∑ D' : DB X m,
          (if D' (coord a) = d' then
            ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1)
           else 0) * φ (a, D') =
        ∑ D'_rest : DBRest X m (coord a),
          (∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D'_rest u)) *
            φ (a, dbMerge (coord a) D'_rest d') := fun d' => by
      rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
        (fun p : DBRest X m (coord a) × Option (BitVec m) =>
          (if p.2 = d' then
            ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (p.1 u)
           else 0) * φ (a, dbMerge (coord a) p.1 p.2))
        _ (fun ⟨D'_rest, d''⟩ => by
          simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self]
          congr 1; congr 1
          exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun D'_rest _ => ?_
      rw [Finset.sum_eq_single d' (fun _ _ h => by simp [h]) (by simp)]
      simp
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D'_rest _ => ?_
    symm
    rw [Finset.sum_eq_single (D (coord a)) (fun _ _ h => by simp [h]) (by simp)]
    simp only [↓reduceIte]
    exact Finset.sum_congr rfl fun d' _ => by ring
  rw [decompAllOnDB_eq_comp m coord, decompAllOnDB_eq_comp m coord,
    hcomm, ← hswap, decompRestDB_apply_self]

end Xiphos.QROM
