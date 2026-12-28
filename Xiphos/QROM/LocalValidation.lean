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
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Abstract self-adjoint commutator and real-vs-diagonal branching -/

private theorem norm_le_sqrt_mul {x c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (_hx : 0 ≤ x)
    (h : x ^ 2 ≤ c * y ^ 2) : x ≤ Real.sqrt c * y := by
  have : (Real.sqrt c * y) ^ 2 = c * y ^ 2 := by rw [mul_pow, Real.sq_sqrt hc]
  nlinarith [Real.sqrt_nonneg c, mul_nonneg (Real.sqrt_nonneg c) hy]

/-- Two-sided commutator bound from a one-sided cross-block bound `‖P (L (ψ - P ψ))‖ ≤ α ‖ψ - P ψ‖`. -/
theorem norm_comm_selfAdjoint_proj_le {ι : Type*} [Fintype ι]
    {L P : QState ι →ₗ[ℂ] QState ι} {α : ℝ} (hα : 0 ≤ α)
    (hLsa : ∀ u v : QState ι, ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ)
    (hP : IsProj P)
    (hcross : ∀ ψ : QState ι, ‖P (L (ψ - P ψ))‖ ≤ α * ‖ψ - P ψ‖)
    (φ : QState ι) :
    ‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖ := by
  set w := L (P φ) - P (L (P φ))
  have hw_proj : P w = 0 := by simp only [w, map_sub, hP.idem, sub_self]
  have hw_sq : ‖w‖ ^ 2 ≤ α * ‖w‖ * ‖P φ‖ := by
    have hinner : ⟪w, w⟫_ℂ = ⟪P (L w), P φ⟫_ℂ := by
      rw [show w = L (P φ) - P (L (P φ)) from rfl, inner_sub_right,
        ← hP.selfAdjoint, hw_proj, inner_zero_left, sub_zero, ← hLsa,
        ← hP.selfAdjoint, ← hP.selfAdjoint, hP.idem]
    calc ‖w‖ ^ 2 = RCLike.re ⟪P (L w), P φ⟫_ℂ := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
      _ ≤ ‖P (L w)‖ * ‖P φ‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (α * ‖w‖) * ‖P φ‖ :=
          mul_le_mul_of_nonneg_right (by simpa [hw_proj] using hcross w) (norm_nonneg _)
  have hw_le : ‖w‖ ≤ α * ‖P φ‖ := by
    by_cases h0 : ‖w‖ = 0 <;> [rw [h0]; nlinarith [lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)]]
    positivity
  set c := L (P φ) - P (L φ)
  have hPc : P c = -(P (L (φ - P φ))) := by simp only [c, map_sub, hP.idem]; abel
  have hQc : c - P c = w := by simp only [c, w, hPc, map_sub]; abel
  have h1 : ‖P c‖ ^ 2 ≤ α ^ 2 * ‖φ - P φ‖ ^ 2 := by
    rw [hPc, norm_neg]; simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcross φ) 2
  have h2 : ‖c - P c‖ ^ 2 ≤ α ^ 2 * ‖P φ‖ ^ 2 := by
    rw [hQc]; simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hw_le 2
  nlinarith [hP.pythagoras c, hP.pythagoras φ, norm_nonneg c, mul_nonneg hα (norm_nonneg φ)]

/-- Squared-norm form of `norm_comm_selfAdjoint_proj_le`. -/
theorem norm_sq_comm_selfAdjoint_proj_le {ι : Type*} [Fintype ι]
    {L P : QState ι →ₗ[ℂ] QState ι} {α : ℝ} (hα : 0 ≤ α)
    (hLsa : ∀ u v : QState ι, ⟪L u, v⟫_ℂ = ⟪u, L v⟫_ℂ)
    (hP : IsProj P)
    (hcross : ∀ ψ : QState ι, ‖P (L (ψ - P ψ))‖ ≤ α * ‖ψ - P ψ‖)
    (φ : QState ι) :
    ‖L (P φ) - P (L φ)‖ ^ 2 ≤ α ^ 2 * ‖φ‖ ^ 2 := by
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (norm_comm_selfAdjoint_proj_le hα hLsa hP hcross φ) 2

/-- Diagonal controlled-branch operator `V₀ (I - P) + V₁ P`. -/
def diagBranchOp {ι : Type*} (V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) : QState ι →ₗ[ℂ] QState ι :=
  V₀.comp (LinearMap.id - P) + V₁.comp P

/-- Evaluation formula for `diagBranchOp V₀ V₁ P`. -/
theorem diagBranchOp_apply {ι : Type*} (V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) :
    diagBranchOp V₀ V₁ P ψ = V₀ (ψ - P ψ) + V₁ (P ψ) := rfl

/-- Decompressed controlled-branch operator `L ∘ (V₀ (I - P) + V₁ P) ∘ L`. -/
def realBranchOp {ι : Type*} (L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) : QState ι →ₗ[ℂ] QState ι :=
  L.comp ((diagBranchOp V₀ V₁ P).comp L)

/-- Evaluation formula for `realBranchOp L V₀ V₁ P`. -/
theorem realBranchOp_apply {ι : Type*} (L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι) (ψ : QState ι) :
    realBranchOp L V₀ V₁ P ψ = L (V₀ (L ψ - P (L ψ)) + V₁ (P (L ψ))) := rfl

/-- `diagBranchOp V₀ V₁ P` is unitary whenever `V₀, V₁` are unitary and commute with `P`. -/
theorem diagBranchOp_isUnitary {ι : Type*} [Fintype ι]
    {V₀ V₁ P : QState ι →ₗ[ℂ] QState ι}
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁) (hP : IsProj P)
    (hcomm₀ : ∀ ψ, P (V₀ ψ) = V₀ (P ψ)) (hcomm₁ : ∀ ψ, P (V₁ ψ) = V₁ (P ψ)) :
    IsUnitary (diagBranchOp V₀ V₁ P) := by
  intro ψ φ
  have hQ_inner : ∀ u v : QState ι, ⟪P u, v - P v⟫_ℂ = 0 := fun u v => by
    rw [inner_sub_right, ← hP.selfAdjoint, hP.idem, sub_self]
  have horth₁ : ⟪V₀ (ψ - P ψ), V₁ (P φ)⟫_ℂ = 0 := by
    rw [show V₁ (P φ) = P (V₁ (P φ)) by rw [hcomm₁, hP.idem], ← hP.selfAdjoint,
      show P (V₀ (ψ - P ψ)) = 0 by rw [hcomm₀, map_sub, hP.idem, sub_self, map_zero],
      inner_zero_left]
  have horth₂ : ⟪V₁ (P ψ), V₀ (φ - P φ)⟫_ℂ = 0 := by
    rw [show V₁ (P ψ) = P (V₁ (P ψ)) by rw [hcomm₁, hP.idem], hP.selfAdjoint,
      show P (V₀ (φ - P φ)) = 0 by rw [hcomm₀, map_sub, hP.idem, sub_self, map_zero],
      inner_zero_right]
  have h1 : ⟪ψ - P ψ, P φ⟫_ℂ = 0 := by rw [← inner_conj_symm, hQ_inner φ ψ, map_zero]
  have h2 : ⟪P ψ, φ - P φ⟫_ℂ = 0 := hQ_inner ψ φ
  simp only [diagBranchOp_apply, inner_add_left, inner_add_right, horth₁, horth₂]
  rw [hV₀, hV₁]
  conv_rhs => rw [show ψ = (ψ - P ψ) + P ψ by abel, show φ = (φ - P φ) + P φ by abel]
  simp only [inner_add_left, inner_add_right, h1, h2]

/-- `realBranchOp L V₀ V₁ P` is unitary whenever `L, V₀, V₁` are unitary and `V₀, V₁` commute with `P`. -/
theorem realBranchOp_isUnitary {ι : Type*} [Fintype ι]
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι}
    (hL : IsUnitary L) (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁) (hP : IsProj P)
    (hcomm₀ : ∀ ψ, P (V₀ ψ) = V₀ (P ψ)) (hcomm₁ : ∀ ψ, P (V₁ ψ) = V₁ (P ψ)) :
    IsUnitary (realBranchOp L V₀ V₁ P) :=
  hL.comp ((diagBranchOp_isUnitary hV₀ hV₁ hP hcomm₀ hcomm₁).comp hL)

/-- Express `realBranchOp - diagBranchOp` directly through the commutator `[L, P]`. -/
theorem realBranchOp_sub_diagBranchOp_apply {ι : Type*}
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι}
    (hLinvol : ∀ ψ, L (L ψ) = ψ)
    (hLV₀ : ∀ ψ, L (V₀ ψ) = V₀ (L ψ)) (hLV₁ : ∀ ψ, L (V₁ ψ) = V₁ (L ψ))
    (ψ : QState ι) :
    realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ =
      V₁ (L (P (L ψ)) - P (L (L ψ))) - V₀ (L (P (L ψ)) - P (L (L ψ))) := by
  simp only [realBranchOp_apply, diagBranchOp_apply, map_add, map_sub, hLV₀, hLV₁, hLinvol]; abel

/-- Operator-norm bound `‖(realBranchOp - diagBranchOp) ψ‖ ≤ 2 * α * ‖ψ‖`. -/
theorem norm_realBranchOp_sub_diagBranchOp_le {ι : Type*} [Fintype ι]
    {L V₀ V₁ P : QState ι →ₗ[ℂ] QState ι} {α : ℝ}
    (hL : IsUnitary L) (hLinvol : ∀ ψ, L (L ψ) = ψ)
    (hV₀ : IsUnitary V₀) (hV₁ : IsUnitary V₁)
    (hLV₀ : ∀ ψ, L (V₀ ψ) = V₀ (L ψ)) (hLV₁ : ∀ ψ, L (V₁ ψ) = V₁ (L ψ))
    (hcomm : ∀ φ, ‖L (P φ) - P (L φ)‖ ≤ α * ‖φ‖)
    (ψ : QState ι) :
    ‖realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ‖ ≤ 2 * α * ‖ψ‖ := by
  rw [realBranchOp_sub_diagBranchOp_apply hLinvol hLV₀ hLV₁]
  calc _ ≤ ‖V₁ (L (P (L ψ)) - P (L (L ψ)))‖ + ‖V₀ (L (P (L ψ)) - P (L (L ψ)))‖ := norm_sub_le _ _
    _ = 2 * ‖L (P (L ψ)) - P (L (L ψ))‖ := by rw [hV₁.norm_eq, hV₀.norm_eq]; ring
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
  nlinarith

/-- Measurement-probability difference between `realBranchOp` and `diagBranchOp` is at most `2 * α`. -/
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
  calc _ ≤ ‖U (realBranchOp L V₀ V₁ P ψ) - U (diagBranchOp V₀ V₁ P ψ)‖ :=
          abs_measProb_sub_le_of_norm_eq hM
            (by rw [hU.norm_eq, hU.norm_eq, hR.norm_eq, hD.norm_eq])
            (by rw [hU.norm_eq, hR.norm_eq]; exact hψ)
    _ = ‖realBranchOp L V₀ V₁ P ψ - diagBranchOp V₀ V₁ P ψ‖ := hU.dist_eq _ _
    _ ≤ 2 * α * ‖ψ‖ := norm_realBranchOp_sub_diagBranchOp_le hL hLinvol hV₀ hV₁ hLV₀ hLV₁ hcomm ψ
    _ ≤ 2 * α := by nlinarith

/-! ## Single-coordinate decompression commutator (no `ValidCompState` required) -/

/-- Local single-coordinate unqueried bound with no `ValidCompState` precondition. -/
private theorem local_subsetProj_stdDecompLocal_of_disj {m : ℕ} (T : Finset (BitVec m))
    {φ : QState (Option (BitVec m))} (hdisj : ∀ y ∈ T, φ (some y) = 0) :
    ‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤ 2 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  set u : ℂ := -((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, φ (some y'))
  set v : ℂ := ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none
  have hu : ‖u‖ ^ 2 ≤ (1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitVec m)))
      (f := fun y' => ‖φ (some y')‖)
    simp only [Finset.card_univ, card_bitVec, Nat.cast_pow, Nat.cast_ofNat] at hcs
    have h1 := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le (Finset.univ : Finset (BitVec m)) fun y' => φ (some y')) 2).trans hcs
    simp only [u, norm_mul, norm_neg, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hpos)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [ne_of_gt hpos])
  have hv : ‖v‖ ^ 2 = (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2 := by
    simp only [v, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)), div_pow, one_pow,
      Real.sq_sqrt (le_of_lt hpos)]
  have hc_sq : ‖u + v‖ ^ 2 ≤ (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
    have hns := QState.norm_sq_eq φ; rw [Fintype.sum_option] at hns
    have htri := norm_add_le u v
    have hsq : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [norm_nonneg (u + v), norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]
    calc ‖u + v‖ ^ 2 ≤ 2 * ((1 / (2 ^ m : ℝ)) * ∑ y' : BitVec m, ‖φ (some y')‖ ^ 2 +
            (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2) := by linarith
      _ = (2 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by rw [hns]; ring
  rw [QState.norm_sq_eq, Fintype.sum_option]
  simp only [subsetProj_apply_none, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    subsetProj_apply_some]
  have hterm : ∀ y : BitVec m, ‖if y ∈ T then stdDecompLocal m φ (some y) else 0‖ ^ 2 =
      if y ∈ T then ‖u + v‖ ^ 2 else 0 := fun y => by
    by_cases hy : y ∈ T
    · simp only [hy, ↓reduceIte, stdDecompLocal_apply_some, hdisj y hy, zero_sub]; simp [u, v]
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hc_sq (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Local single-coordinate decompression commutator bound (no `ValidCompState` precondition). -/
theorem norm_comm_stdDecompLocal_subsetProj_le {m : ℕ} (T : Finset (BitVec m))
    {p : ℝ} (hp : (T.card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (φ : QState (Option (BitVec m))) :
    ‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ≤
      Real.sqrt (2 * p) * ‖φ‖ := by
  have hp_nn : 0 ≤ p := (by positivity : (0 : ℝ) ≤ (T.card : ℝ) / (2 ^ m : ℝ)).trans hp
  refine norm_comm_selfAdjoint_proj_le (Real.sqrt_nonneg (2 * p))
    (stdDecompLocal_selfAdjoint m) (subsetProj_isProj T) (fun ψ =>
      norm_le_sqrt_mul (by linarith) (norm_nonneg _) (norm_nonneg _) <|
        (local_subsetProj_stdDecompLocal_of_disj T fun y hy => by
          change ψ (some y) - subsetProj T ψ (some y) = 0; simp [hy]).trans (by gcongr)) φ

/-- Squared-norm form of `norm_comm_stdDecompLocal_subsetProj_le`. -/
theorem norm_sq_comm_stdDecompLocal_subsetProj_le {m : ℕ} (T : Finset (BitVec m))
    {p : ℝ} (hp : (T.card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (φ : QState (Option (BitVec m))) :
    ‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ^ 2 ≤
      2 * p * ‖φ‖ ^ 2 := by
  have hp_nn : 0 ≤ p := (by positivity : (0 : ℝ) ≤ (T.card : ℝ) / (2 ^ m : ℝ)).trans hp
  simpa [mul_pow, Real.sq_sqrt (by linarith)] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_comm_stdDecompLocal_subsetProj_le T hp φ) 2

/-- Exact-density local decompression commutator bound at `p = |T| / 2 ^ m`. -/
theorem norm_comm_stdDecompLocal_subsetProj_card_le {m : ℕ} (T : Finset (BitVec m))
    (φ : QState (Option (BitVec m))) :
    ‖stdDecompLocal m (subsetProj T φ) - subsetProj T (stdDecompLocal m φ)‖ ≤
      Real.sqrt (2 * ((T.card : ℝ) / (2 ^ m : ℝ))) * ‖φ‖ :=
  norm_comm_stdDecompLocal_subsetProj_le T le_rfl φ

/-! ## Entangled fiberwise lift on `A × Option (BitVec m)` -/

/-- Lift `stdDecompLocal m` to act on the `Option (BitVec m)` register, leaving `A` untouched. -/
noncomputable def decompLocalAt {A : Type*} (m : ℕ) :
    QState (A × Option (BitVec m)) →ₗ[ℂ] QState (A × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun q => stdDecompLocal m (WithLp.toLp 2 fun d => ψ (q.1, d)) q.2
  map_add' ψ φ := by
    ext ⟨a, d⟩; exact congrArg (· d) (map_add (stdDecompLocal m)
      (WithLp.toLp 2 fun d' => ψ (a, d')) (WithLp.toLp 2 fun d' => φ (a, d')))
  map_smul' c ψ := by
    ext ⟨a, d⟩; exact congrArg (· d) (map_smul (stdDecompLocal m) c
      (WithLp.toLp 2 fun d' => ψ (a, d')))

/-- Coordinate formula for `decompLocalAt m`. -/
theorem decompLocalAt_apply {A : Type*} (m : ℕ) (ψ : QState (A × Option (BitVec m)))
    (a : A) (d : Option (BitVec m)) :
    decompLocalAt m ψ (a, d) = stdDecompLocal m (WithLp.toLp 2 fun d' => ψ (a, d')) d := rfl

/-- `decompLocalAt m` is involutive. -/
theorem decompLocalAt_apply_self {A : Type*} (m : ℕ) (ψ : QState (A × Option (BitVec m))) :
    decompLocalAt m (decompLocalAt m ψ) = ψ := by
  ext ⟨a, d⟩; exact congrArg (· d) (stdDecompLocal_apply_self m (WithLp.toLp 2 fun d' => ψ (a, d')))

/-- `decompLocalAt m` is self-adjoint. -/
theorem decompLocalAt_selfAdjoint {A : Type*} [Fintype A] (m : ℕ)
    (ψ φ : QState (A × Option (BitVec m))) :
    ⟪decompLocalAt m ψ, φ⟫_ℂ = ⟪ψ, decompLocalAt m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by
    simpa [QState.inner_eq_sum, decompLocalAt_apply] using
      stdDecompLocal_selfAdjoint m (WithLp.toLp 2 fun d => ψ (a, d))
        (WithLp.toLp 2 fun d => φ (a, d))

/-- `decompLocalAt m` is unitary. -/
theorem decompLocalAt_isUnitary {A : Type*} [Fintype A] (m : ℕ) :
    IsUnitary (decompLocalAt (A := A) m) := fun ψ φ => by
  rw [decompLocalAt_selfAdjoint, decompLocalAt_apply_self]

/-- Fiberwise subset projector on `QState (A × Option (BitVec m))`. -/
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

/-- Entangled local decompression commutator bound (squared norm). -/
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
    rw [QState.norm_sq_eq]; exact Finset.sum_congr rfl fun d _ => by cases d <;> rfl
  rw [hlhs, show ∑ d : Option (BitVec m), ‖ψ (a, d)‖ ^ 2 = ‖φ‖ ^ 2 from (QState.norm_sq_eq φ).symm]
  exact norm_sq_comm_stdDecompLocal_subsetProj_le (T a) (hp a) φ

/-- Entangled local decompression commutator bound: `‖[L, P_T] ψ‖ ≤ √(2 * p) * ‖ψ‖`. -/
theorem norm_comm_decompLocalAt_subsetProjAt_le {A : Type*} [Fintype A] {m : ℕ}
    (T : A → Finset (BitVec m)) {p : ℝ} (hp_nn : 0 ≤ p)
    (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × Option (BitVec m))) :
    ‖decompLocalAt m (subsetProjAt T ψ) - subsetProjAt T (decompLocalAt m ψ)‖ ≤
      Real.sqrt (2 * p) * ‖ψ‖ :=
  norm_le_sqrt_mul (by linarith) (norm_nonneg _) (norm_nonneg _)
    (norm_sq_comm_decompLocalAt_subsetProjAt_le T hp ψ)

/-! ## Dynamic-coordinate DB lift on `A × DB X m` -/

/-- Reindexing equivalence pulling coordinate `coord a` out of `DB X m`. -/
def dbDynamicSplitEquiv {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X) :
    (A × DB X m) ≃ ((a : A) × DBRest X m (coord a)) × Option (BitVec m) where
  toFun q := (⟨q.1, fun u => q.2 u.1⟩, q.2 (coord q.1))
  invFun r := (r.1.1, dbMerge (coord r.1.1) r.1.2 r.2)
  left_inv q := Prod.ext rfl (funext fun x => by
    by_cases h : x = coord q.1 <;> [subst h; skip] <;> simp [dbMerge_ne, *])
  right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Sigma.ext rfl (heq_of_eq (funext fun u => by
    simp [dbMerge_ne u.2]))) (by simp)

/-- Local decompression of database coordinate `coord a` on `QState (A × DB X m)`. -/
noncomputable def decompAtDB {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    ∑ d' : Option (BitVec m),
      stdDecompMat m (q.2 (coord q.1)) d' * ψ (q.1, Function.update q.2 (coord q.1) d')
  map_add' _ _ := by ext ⟨_, _⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨a, D⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Coordinate formula for `decompAtDB m coord`. -/
theorem decompAtDB_apply {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X)
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m) :
    decompAtDB m coord ψ (a, D) =
      ∑ d' : Option (BitVec m),
        stdDecompMat m (D (coord a)) d' * ψ (a, Function.update D (coord a) d') := rfl

private theorem decompAtDB_conj_split {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X)
    (ψ : QState (A × DB X m)) :
    (fun r : ((a : A) × DBRest X m (coord a)) × Option (BitVec m) =>
      decompAtDB m coord ψ ((dbDynamicSplitEquiv m coord).symm r)) =
    fun r => decompLocalAt m
      (WithLp.toLp 2 fun r' => ψ ((dbDynamicSplitEquiv m coord).symm r')) r := by
  funext ⟨⟨_, _⟩, _⟩
  simp [dbDynamicSplitEquiv, decompAtDB_apply, update_dbMerge, decompLocalAt_apply,
    stdDecompLocal_apply]

/-- `decompAtDB m coord` is involutive. -/
theorem decompAtDB_apply_self {A X : Type*} [DecidableEq X] (m : ℕ) (coord : A → X)
    (ψ : QState (A × DB X m)) :
    decompAtDB m coord (decompAtDB m coord ψ) = ψ := by
  ext ⟨a, D⟩
  let e := dbDynamicSplitEquiv m coord
  obtain ⟨r, heq⟩ := e.symm.surjective (a, D)
  rw [← heq, congrFun (decompAtDB_conj_split m coord (decompAtDB m coord ψ)) r,
    show (WithLp.toLp 2 fun r' => decompAtDB m coord ψ (e.symm r')) =
      decompLocalAt m (WithLp.toLp 2 fun r' => ψ (e.symm r')) by
        ext r'; exact congrFun (decompAtDB_conj_split m coord ψ) r',
    decompLocalAt_apply_self]

/-- `decompAtDB m coord` is unitary. -/
theorem decompAtDB_isUnitary {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) :
    IsUnitary (decompAtDB (A := A) (X := X) m coord) := fun ψ φ => by
  let e := dbDynamicSplitEquiv m coord
  have hstep : ∀ χ, (WithLp.toLp 2 fun r => decompAtDB m coord χ (e.symm r)) =
      decompLocalAt m (WithLp.toLp 2 fun r => χ (e.symm r)) :=
    fun χ => by ext r; exact congrFun (decompAtDB_conj_split m coord χ) r
  calc ⟪decompAtDB m coord ψ, decompAtDB m coord φ⟫_ℂ
      = ⟪decompLocalAt m (WithLp.toLp 2 fun r => ψ (e.symm r)),
          decompLocalAt m (WithLp.toLp 2 fun r => φ (e.symm r))⟫_ℂ := by
          simp only [QState.inner_eq_sum]
          rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
          exact Finset.sum_congr rfl fun r _ => by rw [← hstep ψ, ← hstep φ]
    _ = ⟪ψ, φ⟫_ℂ := by
          rw [decompLocalAt_isUnitary m]; simp only [QState.inner_eq_sum]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- Dynamic-coordinate subset projector checking `D (coord a) ∈ {some v | v ∈ T a}`. -/
def subsetProjAtDB {A X : Type*} {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m)) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) :=
  coordProj {q : A × DB X m | inSubsetOpt (T q.1) (q.2 (coord q.1))}

/-- `subsetProjAtDB coord T` is an orthogonal projector. -/
theorem subsetProjAtDB_isProj {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X] {m : ℕ}
    (coord : A → X) (T : A → Finset (BitVec m)) :
    IsProj (subsetProjAtDB coord T) := coordProj_isProj _

/-- Dynamic-coordinate decompression commutator bound (squared norm). -/
theorem norm_sq_comm_decompAtDB_subsetProjAtDB_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    {p : ℝ} (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDB m coord (subsetProjAtDB coord T ψ) -
      subsetProjAtDB coord T (decompAtDB m coord ψ)‖ ^ 2 ≤ 2 * p * ‖ψ‖ ^ 2 := by
  have hsum_split : ∀ (χ : QState (A × DB X m)),
      ‖χ‖ ^ 2 = ∑ a : A, ∑ D_rest : DBRest X m (coord a),
        ‖(WithLp.toLp 2 fun d => χ (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2 := fun χ => by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun D_rest _ =>
      (QState.norm_sq_eq (WithLp.toLp 2 fun d => χ (a, dbMerge (coord a) D_rest d))).symm
  rw [hsum_split, hsum_split ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun D_rest _ => ?_
  set φ : QState (Option (BitVec m)) := WithLp.toLp 2 fun d => ψ (a, dbMerge (coord a) D_rest d)
  have hfib : (WithLp.toLp 2 fun d =>
      (decompAtDB m coord (subsetProjAtDB coord T ψ) -
        subsetProjAtDB coord T (decompAtDB m coord ψ)) (a, dbMerge (coord a) D_rest d)) =
      stdDecompLocal m (subsetProj (T a) φ) - subsetProj (T a) (stdDecompLocal m φ) := by
    ext d
    change decompAtDB m coord (subsetProjAtDB coord T ψ) (a, dbMerge (coord a) D_rest d) -
      subsetProjAtDB coord T (decompAtDB m coord ψ) (a, dbMerge (coord a) D_rest d) = _
    congr 1
    · change decompAtDB m coord (subsetProjAtDB coord T ψ) (a, dbMerge (coord a) D_rest d) =
        stdDecompLocal m (subsetProj (T a) φ) d
      rw [decompAtDB_apply, stdDecompLocal_apply, dbMerge_self]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [update_dbMerge]; simp only [subsetProjAtDB, subsetProj, coordProj_apply,
        Set.mem_ofPred_eq, dbMerge_self]; cases d' <;> rfl
    · change subsetProjAtDB coord T (decompAtDB m coord ψ) (a, dbMerge (coord a) D_rest d) =
        subsetProj (T a) (stdDecompLocal m φ) d
      simp only [subsetProjAtDB, subsetProj, coordProj_apply, Set.mem_ofPred_eq, dbMerge_self]
      by_cases hd : inSubsetOpt (T a) d
      · simp only [hd, ↓reduceIte, decompAtDB_apply, stdDecompLocal_apply, dbMerge_self]
        exact Finset.sum_congr rfl fun _ _ => by rw [update_dbMerge]
      · simp [hd]
  rw [hfib]; exact norm_sq_comm_stdDecompLocal_subsetProj_le (T a) (hp a) φ

/-- Dynamic-coordinate decompression commutator bound: `‖[decompAtDB, subsetProjAtDB] ψ‖ ≤ √(2p) ‖ψ‖`. -/
theorem norm_comm_decompAtDB_subsetProjAtDB_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    {p : ℝ} (hp_nn : 0 ≤ p) (hp : ∀ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDB m coord (subsetProjAtDB coord T ψ) -
      subsetProjAtDB coord T (decompAtDB m coord ψ)‖ ≤ Real.sqrt (2 * p) * ‖ψ‖ :=
  norm_le_sqrt_mul (by linarith) (norm_nonneg _) (norm_nonneg _)
    (norm_sq_comm_decompAtDB_subsetProjAtDB_le coord T hp ψ)

/-- Real-vs-diagonal validation norm bound on `QState (A × DB X m)`. -/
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

/-- Real-vs-diagonal validation probability bound on `QState (A × DB X m)`. -/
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

/-- Spread specialization (`p = 2 ^ (-γ)`) of `abs_measProb_real_vs_diag_db_le`. -/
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
  have h := abs_measProb_real_vs_diag_db_le coord T hV₀ hV₁ hLV₀ hLV₁ hPV₀ hPV₁ hM hU
    (by positivity)
    (fun a => (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hΓ a)) (by positivity)).trans hspread)
    hψ
  calc _ ≤ 2 * Real.sqrt (2 * ((2 : ℝ) ^ γ)⁻¹) := h
    _ = 2 * Real.sqrt 2 * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv]; ring

/-! ## Compatibility with full-database decompression -/

/-- Lift `decompAll m` to the `DB X m` factor of `QState (A × DB X m)`. -/
noncomputable def decompAllOnDB {A X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q => decompAll m (WithLp.toLp 2 fun D => ψ (q.1, D)) q.2
  map_add' ψ φ := by
    ext ⟨a, D⟩; exact congrArg (· D) (map_add (decompAll m)
      (WithLp.toLp 2 fun D' => ψ (a, D')) (WithLp.toLp 2 fun D' => φ (a, D')))
  map_smul' c ψ := by
    ext ⟨a, D⟩; exact congrArg (· D) (map_smul (decompAll m) c
      (WithLp.toLp 2 fun D' => ψ (a, D')))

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
  map_add' _ _ := by ext ⟨_, _⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨a, D⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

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
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ g u := by by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

/-- Shared DB-split sum helper collapsing `decompRestDB` evaluations along `dbMerge`. -/
private theorem sum_db_filter_coord_eq {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (x : X)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) (F : DB X m → ℂ) :
    (∑ D' : DB X m,
      (if D' x = d then ∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D' u.1) else 0) *
        F D') =
    ∑ D'_rest : DBRest X m x,
      (∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
        F (dbMerge x D'_rest d) := by
  rw [← Fintype.sum_equiv (dbSplitEquiv m x).symm
    (fun p : DBRest X m x × Option (BitVec m) =>
      (if p.2 = d then ∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (p.1 u) else 0) *
        F (dbMerge x p.1 p.2))
    _ (fun ⟨_, _⟩ => by
      simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self]
      split_ifs
      · exact congrArg (· * _) (Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2])
      · rfl),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.sum_eq_single d (fun _ _ h => by simp [h]) (by simp)]; simp

private theorem decompRestDB_apply_dbMerge {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) (φ : QState (A × DB X m)) (a : A)
    (D_rest : DBRest X m (coord a)) (d : Option (BitVec m)) :
    decompRestDB m coord φ (a, dbMerge (coord a) D_rest d) =
      ∑ D'_rest : DBRest X m (coord a),
        (∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u) (D'_rest u)) *
          φ (a, dbMerge (coord a) D'_rest d) := by
  change ∑ D' : DB X m,
    (if D' (coord a) = dbMerge (coord a) D_rest d (coord a) then
      ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (dbMerge (coord a) D_rest d u.1) (D' u.1)
     else 0) * φ (a, D') = _
  simp only [dbMerge_self]
  convert sum_db_filter_coord_eq m (coord a) D_rest d (fun D' => φ (a, D')) using 1
  exact Finset.sum_congr rfl fun D' _ => congrArg (· * _) <| by
    split_ifs
    · exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]
    · rfl

/-- `decompRestDB m coord` is involutive. -/
theorem decompRestDB_apply_self {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (coord : A → X) (ψ : QState (A × DB X m)) :
    decompRestDB m coord (decompRestDB m coord ψ) = ψ := by
  ext ⟨a, D⟩
  obtain ⟨⟨D_rest, d⟩, rfl⟩ := (dbSplitEquiv m (coord a)).symm.surjective D
  change decompRestDB m coord (decompRestDB m coord ψ) (a, dbMerge (coord a) D_rest d) =
    ψ (a, dbMerge (coord a) D_rest d)
  rw [decompRestDB_apply_dbMerge]
  simp_rw [decompRestDB_apply_dbMerge, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ D''_rest : DBRest X m (coord a),
      ∑ D'_rest : DBRest X m (coord a),
        (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
          ((∏ u, stdDecompMat m (D'_rest u) (D''_rest u)) *
            ψ (a, dbMerge (coord a) D''_rest d)) =
      (if D_rest = D''_rest then (1 : ℂ) else 0) * ψ (a, dbMerge (coord a) D''_rest d) :=
    fun D''_rest => by
      rw [← prod_stdDecompMat_mul_self_aux m D_rest D''_rest, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single D_rest (fun _ _ h => by simp [h.symm]) (by simp)]; simp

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
    exact congrArg _ <| Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
  simp_rw [hprod]
  rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
    (fun p : DBRest X m (coord a) × Option (BitVec m) =>
      stdDecompMat m (D (coord a)) p.2 *
        ((∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (p.1 u)) *
          ψ (a, dbMerge (coord a) p.1 p.2)))
    _ (fun ⟨_, _⟩ => by
      simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self, mul_assoc]
      congr 2; exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [show Function.update D (coord a) d' = dbMerge (coord a) (fun u => D u.1) d' from
      funext fun x => by by_cases h : x = coord a <;> [subst h; skip] <;> simp [dbMerge_ne, *],
    decompRestDB_apply_dbMerge, Finset.mul_sum]

/-- Full-vs-local conjugation identity for operators commuting with `decompRestDB m coord`. -/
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
    obtain ⟨⟨D_rest, d⟩, rfl⟩ := (dbSplitEquiv m (coord a)).symm.surjective D
    change decompAtDB m coord (decompRestDB m coord φ) (a, dbMerge (coord a) D_rest d) =
      decompRestDB m coord (decompAtDB m coord φ) (a, dbMerge (coord a) D_rest d)
    rw [decompAtDB_apply, decompRestDB_apply_dbMerge]
    simp_rw [dbMerge_self, update_dbMerge, decompRestDB_apply_dbMerge, decompAtDB_apply,
      dbMerge_self, update_dbMerge, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [decompAllOnDB_eq_comp m coord, decompAllOnDB_eq_comp m coord,
    hcomm, ← hswap, decompRestDB_apply_self]

end Xiphos.QROM
