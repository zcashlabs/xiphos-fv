module

public import Xiphos.QROM.Hilbert
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Superposition quantum oracles and query algorithms

Defines superposition XOR oracles on `QState (X × Y × Z)` (query input `X`, response `Y`,
workspace `Z`), query-register projectors, agreement-outside-`S` norm bounds, and `q`-query
quantum oracle algorithms `QAlg`.

## What is here

* `xorOracle` (`|x, y, z⟩ ↦ |x, y + H x, z⟩` for `[AddCommGroup Y]`) and `bitVecXorOracle`
  (`|x, y, z⟩ ↦ |x, y ^^^ H x, z⟩` for `BitVec m`) share a single private permutation-oracle
  kernel, inheriting unitarity, involutivity, basis action, and outside-`S` agreement.
* `queryProj` and `queryProjCompl` project onto query inputs in `S` and `Sᶜ`, with fiber and
  singleton squared-norm decompositions.
* `norm_oracle_sub_le_of_agrees_outside` bounds `‖O_G ψ - O_H ψ‖ ≤ 2 * ‖queryProj S ψ‖` whenever
  unitary oracles `O_G`, `O_H` agree outside `S`.
* `QAlg` executes `q` oracle calls interleaved with `q + 1` unitary transitions via
  `stateBeforeQueryWith` / `runQAlgWith` and its `xorOracle` / `bitVecXorOracle` specializations.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Generic permutation oracle helper -/

/-- `xorOracle` and `bitVecXorOracle` share unitary, involutive, and basis lemmas via this
query-indexed permutation helper. -/
private theorem permOracle_isUnitary {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (U : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) (e : X → Y ≃ Y)
    (hU : ∀ ψ x y z, U ψ (x, y, z) = ψ (x, e x y, z)) : IsUnitary U := fun ψ φ => by
  let E : X × Y × Z ≃ X × Y × Z :=
    { toFun := fun t => (t.1, e t.1 t.2.1, t.2.2)
      invFun := fun t => (t.1, (e t.1).symm t.2.1, t.2.2)
      left_inv := fun ⟨x, y, z⟩ => by simp
      right_inv := fun ⟨x, y, z⟩ => by simp }
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv E _ _ fun ⟨x, y, z⟩ => by simp [E, hU]

private theorem permOracle_involutive {X Y Z : Type*}
    (U : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) (f : X → Y → Y)
    (hU : ∀ ψ x y z, U ψ (x, y, z) = ψ (x, f x y, z))
    (hinv : ∀ x y, f x (f x y) = y) :
    U.comp U = LinearMap.id := by
  ext ψ ⟨x, y, z⟩
  simp [LinearMap.comp_apply, hU, hinv]

private theorem permOracle_basis {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (U : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) (f : X → Y → Y)
    (hU : ∀ ψ x y z, U ψ (x, y, z) = ψ (x, f x y, z))
    (hinv : ∀ x y, f x (f x y) = y) (x : X) (y : Y) (z : Z) :
    U (QState.basis (x, y, z)) = QState.basis (x, f x y, z) := by
  ext ⟨x', y', z'⟩
  have hiff : (x', f x' y', z') = (x, y, z) ↔ (x', y', z') = (x, f x y, z) := by
    constructor <;> rintro h <;> rcases Prod.mk.inj h with ⟨rfl, hyz⟩ <;>
      rcases Prod.mk.inj hyz with ⟨hy, rfl⟩
    · simp [show y' = f x' y by rw [← hinv x' y', hy]]
    · simp [hy, hinv]
  simp only [hU, QState.basis, EuclideanSpace.single, PiLp.single_apply, hiff]

private def xorBVEquiv {m : ℕ} (c : BitVec m) : BitVec m ≃ BitVec m :=
  ⟨(· ^^^ c), (· ^^^ c), fun y => by simp [BitVec.xor_assoc], fun y => by simp [BitVec.xor_assoc]⟩

/-! ## Superposition XOR oracles -/

/-- Superposition additive oracle `O_H` on `QState (X × Y × Z)`, mapping `(x, y, z)` to
amplitude `ψ (x, y + H x, z)`. Involutive when `∀ y : Y, y + y = 0`. -/
def xorOracle {X Y Z : Type*} [AddCommGroup Y] (H : X → Y) :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) where
  toFun ψ := WithLp.toLp 2 fun t => ψ (t.1, t.2.1 + H t.1, t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `xorOracle H ψ`. -/
@[simp] theorem xorOracle_apply {X Y Z : Type*} [AddCommGroup Y] (H : X → Y)
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    xorOracle H ψ (x, y, z) = ψ (x, y + H x, z) := rfl

/-- `xorOracle H` is unitary on `QState (X × Y × Z)`. -/
theorem xorOracle_isUnitary {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] (H : X → Y) : IsUnitary (xorOracle (Z := Z) H) :=
  permOracle_isUnitary _ (fun x => Equiv.addRight (H x)) (fun _ _ _ _ => rfl)

/-- Under `∀ y : Y, y + y = 0`, `xorOracle H` is involutive. -/
theorem xorOracle_involutive {X Y Z : Type*} [AddCommGroup Y]
    (h2 : ∀ y : Y, y + y = 0) (H : X → Y) :
    (xorOracle (Z := Z) H).comp (xorOracle H) = LinearMap.id :=
  permOracle_involutive _ (fun x y => y + H x) (fun _ _ _ _ => rfl)
    fun x y => by rw [add_assoc, h2, add_zero]

/-- On basis states under `∀ y : Y, y + y = 0`, `xorOracle H |x, y, z⟩ = |x, y + H x, z⟩`. -/
theorem xorOracle_basis {X Y Z : Type*} [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (h2 : ∀ y : Y, y + y = 0) (H : X → Y) (x : X) (y : Y) (z : Z) :
    xorOracle H (QState.basis (x, y, z)) = QState.basis (x, y + H x, z) :=
  permOracle_basis _ (fun x' y' => y' + H x') (fun _ _ _ _ => rfl)
    (fun x' y' => by rw [add_assoc, h2, add_zero]) x y z

/-- Characteristic-2 helper: every vector `y : Fin m → ZMod 2` satisfies `y + y = 0`. -/
theorem zmod2_vec_add_self {m : ℕ} (y : Fin m → ZMod 2) : y + y = 0 := by
  funext i; change y i + y i = 0; rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

/-! ## Direct `BitVec m` bitwise-XOR oracle -/

/-- Superposition bitwise-XOR oracle `O_H` on `QState (X × BitVec m × Z)`, mapping `(x, y, z)` to
amplitude `ψ (x, y ^^^ H x, z)`. Separate from `xorOracle` because `BitVec m` uses `+` mod `2^m`. -/
def bitVecXorOracle {X Z : Type*} {m : ℕ} (H : X → BitVec m) :
    QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z) where
  toFun ψ := WithLp.toLp 2 fun t => ψ (t.1, t.2.1 ^^^ H t.1, t.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `bitVecXorOracle H ψ`. -/
@[simp] theorem bitVecXorOracle_apply {X Z : Type*} {m : ℕ} (H : X → BitVec m)
    (ψ : QState (X × BitVec m × Z)) (x : X) (y : BitVec m) (z : Z) :
    bitVecXorOracle H ψ (x, y, z) = ψ (x, y ^^^ H x, z) := rfl

/-- `bitVecXorOracle H` is involutive. -/
theorem bitVecXorOracle_involutive {X Z : Type*} {m : ℕ} (H : X → BitVec m) :
    (bitVecXorOracle (Z := Z) H).comp (bitVecXorOracle H) = LinearMap.id :=
  permOracle_involutive _ (fun x y => y ^^^ H x) (fun _ _ _ _ => rfl)
    fun x y => by simp [BitVec.xor_assoc]

/-- `bitVecXorOracle H` is unitary on `QState (X × BitVec m × Z)`. -/
theorem bitVecXorOracle_isUnitary {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] (H : X → BitVec m) :
    IsUnitary (bitVecXorOracle (Z := Z) H) :=
  permOracle_isUnitary _ (fun x => xorBVEquiv (H x)) (fun _ _ _ _ => rfl)

/-- On basis states, `bitVecXorOracle H |x, y, z⟩ = |x, y ^^^ H x, z⟩`. -/
theorem bitVecXorOracle_basis {X Z : Type*} {m : ℕ} [DecidableEq X] [DecidableEq Z]
    (H : X → BitVec m) (x : X) (y : BitVec m) (z : Z) :
    bitVecXorOracle H (QState.basis (x, y, z)) = QState.basis (x, y ^^^ H x, z) :=
  permOracle_basis _ (fun x' y' => y' ^^^ H x') (fun _ _ _ _ => rfl)
    (fun x' y' => by simp [BitVec.xor_assoc]) x y z

/-! ## Query register projectors -/

/-- Orthogonal projection onto query inputs in `S ⊆ X`. -/
def queryProj {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)] :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) :=
  coordProj {t : X × Y × Z | t.1 ∈ S}

/-- Coordinatewise evaluation of `queryProj S ψ`. -/
@[simp] theorem queryProj_apply {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)]
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    queryProj S ψ (x, y, z) = if x ∈ S then ψ (x, y, z) else 0 := rfl

/-- Complementary query projector `I - queryProj S`. -/
abbrev queryProjCompl {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)] :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) :=
  (LinearMap.id : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) - queryProj S

/-- Coordinatewise evaluation of `queryProjCompl S ψ`. -/
@[simp] theorem queryProjCompl_apply {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)]
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    queryProjCompl S ψ (x, y, z) = if x ∈ S then 0 else ψ (x, y, z) :=
  coordProj_compl_apply {t : X × Y × Z | t.1 ∈ S} ψ (x, y, z)

/-- Every `queryProj S` is an orthogonal projector. -/
theorem queryProj_isProj {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set X) [DecidablePred (· ∈ S)] : IsProj (queryProj (Y := Y) (Z := Z) S) :=
  coordProj_isProj _

/-- Every `queryProjCompl S` is an orthogonal projector. -/
theorem queryProjCompl_isProj {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set X) [DecidablePred (· ∈ S)] : IsProj (queryProjCompl (Y := Y) (Z := Z) S) :=
  (queryProj_isProj S).compl

/-- Squared norms of fiber query projections sum to `‖ψ‖ ^ 2`. -/
theorem sum_norm_sq_queryProj_fiber {X Y Z α : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype α] [DecidableEq α]
    (f : X → α) (ψ : QState (X × Y × Z)) :
    ∑ a : α, ‖queryProj {x : X | f x = a} ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simpa [queryProj] using sum_norm_sq_coordProj_fiber (fun t : X × Y × Z => f t.1) ψ

/-- Squared norms of singleton query projections sum to `‖ψ‖ ^ 2`. -/
theorem sum_norm_sq_queryProj_singleton {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] (ψ : QState (X × Y × Z)) :
    ∑ x : X, ‖queryProj ({x} : Set X) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (sum_norm_sq_queryProj_fiber id ψ)
  have hpt : queryProj ({x} : Set X) ψ = queryProj {y : X | id y = x} ψ := by
    ext ⟨x', y', z'⟩
    change (if x' ∈ ({x} : Set X) then ψ (x', y', z') else 0) =
      if id x' = x then ψ (x', y', z') else 0
    by_cases hx : x' = x <;> simp [hx]
  rw [hpt]

/-! ## Agreement outside `S` -/

/-- If `O_G` and `O_H` agree on the range of `queryProjCompl S`, their difference factors through
`queryProj S`. -/
theorem oracle_sub_eq_queryProj_of_agrees_outside {X Y Z : Type*}
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ))
    (ψ : QState (X × Y × Z)) :
    (O_G - O_H) ψ = (O_G - O_H) (queryProj S ψ) := by
  conv_lhs => rw [show ψ = queryProj S ψ + queryProjCompl S ψ by simp [queryProjCompl]]
  rw [map_add, show (O_G - O_H) (queryProjCompl S ψ) = 0 from
    by rw [LinearMap.sub_apply, hagree ψ, sub_self], add_zero]

/-- **One-step oracle difference bound.** If unitary oracles `O_G` and `O_H` agree outside `S`,
then `‖O_G ψ - O_H ψ‖ ≤ 2 * ‖queryProj S ψ‖`. -/
theorem norm_oracle_sub_le_of_agrees_outside {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ))
    (ψ : QState (X × Y × Z)) :
    ‖O_G ψ - O_H ψ‖ ≤ 2 * ‖queryProj S ψ‖ := by
  have hfac : O_G ψ - O_H ψ = O_G (queryProj S ψ) - O_H (queryProj S ψ) :=
    oracle_sub_eq_queryProj_of_agrees_outside hagree ψ
  rw [hfac]
  calc ‖O_G (queryProj S ψ) - O_H (queryProj S ψ)‖
      ≤ ‖O_G (queryProj S ψ)‖ + ‖O_H (queryProj S ψ)‖ := norm_sub_le _ _
    _ = 2 * ‖queryProj S ψ‖ := by rw [hG.norm_eq, hH.norm_eq]; ring

/-- When `G` and `H` agree outside `S`, `xorOracle G` and `xorOracle H` coincide on `queryProjCompl S`. -/
theorem xorOracle_agrees_outside {X Y Z : Type*} [AddCommGroup Y]
    {G H : X → Y} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x, x ∉ S → G x = H x) (ψ : QState (X × Y × Z)) :
    xorOracle G (queryProjCompl S ψ) = xorOracle H (queryProjCompl S ψ) := by
  ext ⟨x, y, z⟩; by_cases hx : x ∈ S <;> simp [hx, hagree]

/-- Difference factorization for `xorOracle` agreeing outside `S`. -/
theorem xorOracle_sub_eq_queryProj {X Y Z : Type*} [AddCommGroup Y]
    {G H : X → Y} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x, x ∉ S → G x = H x) (ψ : QState (X × Y × Z)) :
    (xorOracle (Z := Z) G - xorOracle (Z := Z) H) ψ =
      (xorOracle (Z := Z) G - xorOracle (Z := Z) H) (queryProj S ψ) :=
  oracle_sub_eq_queryProj_of_agrees_outside (xorOracle_agrees_outside hagree) ψ

/-- One-step difference bound for `xorOracle` agreeing outside `S`. -/
theorem norm_xorOracle_sub_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {G H : X → Y} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x, x ∉ S → G x = H x) (ψ : QState (X × Y × Z)) :
    ‖xorOracle G ψ - xorOracle H ψ‖ ≤ 2 * ‖queryProj S ψ‖ :=
  norm_oracle_sub_le_of_agrees_outside (xorOracle_isUnitary G) (xorOracle_isUnitary H)
    (xorOracle_agrees_outside hagree) ψ

/-- When `G` and `H` agree outside `S`, `bitVecXorOracle G` and `bitVecXorOracle H` coincide on
`queryProjCompl S`. -/
theorem bitVecXorOracle_agrees_outside {X Z : Type*} {m : ℕ}
    {G H : X → BitVec m} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x, x ∉ S → G x = H x) (ψ : QState (X × BitVec m × Z)) :
    bitVecXorOracle G (queryProjCompl S ψ) = bitVecXorOracle H (queryProjCompl S ψ) := by
  ext ⟨x, y, z⟩; by_cases hx : x ∈ S <;> simp [hx, hagree]

/-- Difference factorization for `bitVecXorOracle` agreeing outside `S`. -/
theorem bitVecXorOracle_sub_eq_queryProj {X Z : Type*} {m : ℕ}
    {G H : X → BitVec m} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x, x ∉ S → G x = H x) (ψ : QState (X × BitVec m × Z)) :
    (bitVecXorOracle (Z := Z) G - bitVecXorOracle (Z := Z) H) ψ =
      (bitVecXorOracle (Z := Z) G - bitVecXorOracle (Z := Z) H) (queryProj S ψ) :=
  oracle_sub_eq_queryProj_of_agrees_outside (bitVecXorOracle_agrees_outside hagree) ψ

/-- One-step difference bound for `bitVecXorOracle` agreeing outside `S`. -/
theorem norm_bitVecXorOracle_sub_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z]
    {G H : X → BitVec m} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x, x ∉ S → G x = H x) (ψ : QState (X × BitVec m × Z)) :
    ‖bitVecXorOracle G ψ - bitVecXorOracle H ψ‖ ≤ 2 * ‖queryProj S ψ‖ :=
  norm_oracle_sub_le_of_agrees_outside (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H)
    (bitVecXorOracle_agrees_outside hagree) ψ

/-! ## Quantum oracle algorithms -/

/-- A `q`-query quantum oracle algorithm alternating `q + 1` unitary transitions with `q` calls
to an oracle operator on `QState (X × Y × Z)`. -/
structure QAlg (X Y Z : Type*) [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ) where
  /-- Initial quantum state before `step 0`. -/
  initState : QState (X × Y × Z)
  /-- Unit-norm certificate for `initState`. -/
  initState_norm : ‖initState‖ = 1
  /-- Unitary transitions `U_0, …, U_q` interleaved with the `q` oracle calls. -/
  step : Fin (q + 1) → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
  /-- Every transition operator `step k` is unitary. -/
  step_unitary : ∀ k : Fin (q + 1), IsUnitary (step k)

/-- Non-vacuity witness: a trivial `q`-query algorithm using basis state `(x₀, y₀, z₀)` and
identity transitions. -/
noncomputable def QAlg.trivial {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (x₀ : X) (y₀ : Y) (z₀ : Z) (q : ℕ) :
    QAlg X Y Z q where
  initState := QState.basis (x₀, y₀, z₀)
  initState_norm := QState.norm_basis (x₀, y₀, z₀)
  step _ := LinearMap.id
  step_unitary _ := IsUnitary.id

/-- Auxiliary recursion computing the state of `A` after `n ≤ q` calls to oracle `O`. -/
def stateBeforeQueryWithAux {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    (n : ℕ) → n ≤ q → QState (X × Y × Z)
  | 0, _ => A.step ⟨0, Nat.zero_lt_succ q⟩ A.initState
  | n + 1, hn =>
      A.step ⟨n + 1, Nat.lt_succ_of_le hn⟩ (O (stateBeforeQueryWithAux A O n (Nat.le_of_succ_le hn)))

/-- State of `A` after `k` calls to oracle `O` and unitary `A.step k`. -/
def stateBeforeQueryWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (k : Fin (q + 1)) : QState (X × Y × Z) :=
  stateBeforeQueryWithAux A O k.val (Nat.le_of_lt_succ k.isLt)

/-- Initial step unfolding for `stateBeforeQueryWith`. -/
@[simp] theorem stateBeforeQueryWith_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    stateBeforeQueryWith A O 0 = A.step 0 A.initState := rfl

/-- Successor step unfolding for `stateBeforeQueryWith`. -/
@[simp] theorem stateBeforeQueryWith_succ {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (k : Fin q) :
    stateBeforeQueryWith A O k.succ =
      A.step k.succ (O (stateBeforeQueryWith A O k.castSucc)) := rfl

/-- Final output state of `A` after all `q` calls to oracle `O`. -/
def runQAlgWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    QState (X × Y × Z) :=
  stateBeforeQueryWith A O (Fin.last q)

/-- Every intermediate state of `A` against a unitary oracle has unit norm. -/
theorem norm_stateBeforeQueryWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hO : IsUnitary O) (k : Fin (q + 1)) : ‖stateBeforeQueryWith A O k‖ = 1 := by
  refine Fin.induction ?_ (fun i ih => ?_) k
  · rw [stateBeforeQueryWith_zero, (A.step_unitary 0).norm_eq, A.initState_norm]
  · rw [stateBeforeQueryWith_succ, (A.step_unitary i.succ).norm_eq, hO.norm_eq, ih]

/-- The final output state of `A` against a unitary oracle has unit norm. -/
theorem norm_runQAlgWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hO : IsUnitary O) : ‖runQAlgWith A O‖ = 1 :=
  norm_stateBeforeQueryWith A hO (Fin.last q)

/-- State of `A` after `k` calls to `xorOracle H`. -/
def stateBeforeQuery {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y]
    {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) (k : Fin (q + 1)) : QState (X × Y × Z) :=
  stateBeforeQueryWith A (xorOracle H) k

/-- Initial step unfolding for `stateBeforeQuery`. -/
@[simp] theorem stateBeforeQuery_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) :
    stateBeforeQuery A H 0 = A.step 0 A.initState := rfl

/-- Successor step unfolding for `stateBeforeQuery`. -/
@[simp] theorem stateBeforeQuery_succ {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) (k : Fin q) :
    stateBeforeQuery A H k.succ = A.step k.succ (xorOracle H (stateBeforeQuery A H k.castSucc)) :=
  rfl

/-- Final output state of `A` running with `xorOracle H`. -/
def runQAlg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup Y]
    {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) : QState (X × Y × Z) :=
  runQAlgWith A (xorOracle H)

/-- Every intermediate state `stateBeforeQuery A H k` has unit norm. -/
theorem norm_stateBeforeQuery {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) (k : Fin (q + 1)) :
    ‖stateBeforeQuery A H k‖ = 1 :=
  norm_stateBeforeQueryWith A (xorOracle_isUnitary H) k

/-- The final state `runQAlg A H` has unit norm. -/
theorem norm_runQAlg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) : ‖runQAlg A H‖ = 1 :=
  norm_runQAlgWith A (xorOracle_isUnitary H)

/-- State of `A` after `k` calls to `bitVecXorOracle H`. -/
def stateBeforeQueryBitVec {X Z : Type*} {m : ℕ} [Fintype X] [Fintype (BitVec m)] [Fintype Z]
    {q : ℕ} (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) (k : Fin (q + 1)) :
    QState (X × BitVec m × Z) :=
  stateBeforeQueryWith A (bitVecXorOracle H) k

/-- Initial step unfolding for `stateBeforeQueryBitVec`. -/
@[simp] theorem stateBeforeQueryBitVec_zero {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) :
    stateBeforeQueryBitVec A H 0 = A.step 0 A.initState := rfl

/-- Successor step unfolding for `stateBeforeQueryBitVec`. -/
@[simp] theorem stateBeforeQueryBitVec_succ {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) (k : Fin q) :
    stateBeforeQueryBitVec A H k.succ =
      A.step k.succ (bitVecXorOracle H (stateBeforeQueryBitVec A H k.castSucc)) := rfl

/-- Final output state of `A` running with `bitVecXorOracle H`. -/
def runQAlgBitVec {X Z : Type*} {m : ℕ} [Fintype X] [Fintype (BitVec m)] [Fintype Z]
    {q : ℕ} (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) :
    QState (X × BitVec m × Z) :=
  runQAlgWith A (bitVecXorOracle H)

/-- Every intermediate state `stateBeforeQueryBitVec A H k` has unit norm. -/
theorem norm_stateBeforeQueryBitVec {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) (k : Fin (q + 1)) :
    ‖stateBeforeQueryBitVec A H k‖ = 1 :=
  norm_stateBeforeQueryWith A (bitVecXorOracle_isUnitary H) k

/-- The final state `runQAlgBitVec A H` has unit norm. -/
theorem norm_runQAlgBitVec {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] {q : ℕ}
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) : ‖runQAlgBitVec A H‖ = 1 :=
  norm_runQAlgWith A (bitVecXorOracle_isUnitary H)

end Xiphos.QROM
