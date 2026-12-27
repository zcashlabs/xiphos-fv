module

public import Xiphos.QROM.Hilbert
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Superposition quantum oracles and query algorithms

This module defines superposition XOR oracles on a three-register Hilbert space
`QState (X × Y × Z)` (query input `X`, oracle response `Y`, adversary workspace `Z`), query
register projectors, agreement-outside-`S` norm bounds, and `q`-query quantum oracle algorithms.

## What is here

* `xorOracle` implements `|x, y, z⟩ ↦ |x, y + H x, z⟩` for any `[AddCommGroup Y]`, with
  `xorOracle_isUnitary`, `xorOracle_involutive` (under `∀ y, y + y = 0`, instantiated for
  `Fin m → ZMod 2` by `zmod2_vec_add_self`), and `bitVecXorOracle` providing the direct
  `BitVec m` bitwise-XOR instantiation (`|x, y, z⟩ ↦ |x, y ^^^ H x, z⟩`) without conflicting
  with `BitVec`'s modular addition instance.
* `queryProj` projects onto query inputs in `S ⊆ X`, with `queryProj_isProj` and squared-norm
  decompositions across fibers and singletons (`sum_norm_sq_queryProj_singleton`).
* Agreement outside `S` (`norm_oracle_sub_le_of_agrees_outside`, `norm_xorOracle_sub_le`,
  `norm_bitVecXorOracle_sub_le`): when two oracles agree off `S`, their difference factors through
  `queryProj S` and has norm bounded by `2 * ‖queryProj S ψ‖`.
* `QAlg` packages a normalized initial state and `q + 1` unitary transition steps interleaved with
  `q` oracle calls, executed via `stateBeforeQueryWith` / `runQAlgWith` (for arbitrary unitary
  oracles) and specialized to `stateBeforeQuery` / `runQAlg` (additive groups) and
  `stateBeforeQueryBitVec` / `runQAlgBitVec` (`BitVec m`).
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Superposition XOR oracles -/

/-- Superposition additive oracle `O_H` on `QState (X × Y × Z)`, mapping coordinate `(x, y, z)` to
amplitude `ψ (x, y + H x, z)`. When `∀ y : Y, y + y = 0` (elementary abelian 2-groups such as
`Fin m → ZMod 2`), this is the involutive XOR oracle `|x, y, z⟩ ↦ |x, y + H x, z⟩`. -/
def xorOracle {X Y Z : Type*} [AddCommGroup Y] (H : X → Y) :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) where
  toFun ψ := WithLp.toLp 2 (fun t => ψ (t.1, t.2.1 + H t.1, t.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `xorOracle H ψ` at `(x, y, z)`. -/
@[simp] theorem xorOracle_apply {X Y Z : Type*} [AddCommGroup Y] (H : X → Y)
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    xorOracle H ψ (x, y, z) = ψ (x, y + H x, z) := rfl

/-- `xorOracle H` is unitary on `QState (X × Y × Z)`: for each fixed `(x, z)`, shifting `y` by
`H x` permutes the finite coordinate type `Y`. -/
theorem xorOracle_isUnitary {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] (H : X → Y) :
    IsUnitary (xorOracle (Z := Z) H) := by
  intro ψ φ
  let e : X × Y × Z ≃ X × Y × Z :=
    { toFun := fun t => (t.1, t.2.1 + H t.1, t.2.2)
      invFun := fun t => (t.1, t.2.1 - H t.1, t.2.2)
      left_inv := fun ⟨x, y, z⟩ => by simp
      right_inv := fun ⟨x, y, z⟩ => by simp }
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e
    (fun t => starRingEnd ℂ (xorOracle H ψ t) * xorOracle H φ t)
    (fun t => starRingEnd ℂ (ψ t) * φ t)
    (fun _ => rfl)

/-- Under the characteristic-2 identity `∀ y : Y, y + y = 0`, `xorOracle H` is involutive:
`O_H ∘ O_H = I`. -/
theorem xorOracle_involutive {X Y Z : Type*} [AddCommGroup Y]
    (h2 : ∀ y : Y, y + y = 0) (H : X → Y) :
    (xorOracle (Z := Z) H).comp (xorOracle H) = LinearMap.id := by
  ext ψ ⟨x, y, z⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, xorOracle_apply]
  have hcancel : y + H x + H x = y := by
    rw [add_assoc, h2 (H x), add_zero]
  rw [hcancel]

/-- On computational basis states under `∀ y : Y, y + y = 0`, `xorOracle H` sends
`|x, y, z⟩` to `|x, y + H x, z⟩`. -/
theorem xorOracle_basis {X Y Z : Type*} [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (h2 : ∀ y : Y, y + y = 0) (H : X → Y) (x : X) (y : Y) (z : Z) :
    xorOracle H (QState.basis (x, y, z)) = QState.basis (x, y + H x, z) := by
  ext ⟨x', y', z'⟩
  simp only [xorOracle_apply, QState.basis, EuclideanSpace.single, PiLp.single_apply]
  have hiff : (x', y' + H x', z') = (x, y, z) ↔ (x', y', z') = (x, y + H x, z) := by
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, hyz⟩
      rcases Prod.mk.inj hyz with ⟨hy, rfl⟩
      have hy' : y' = y + H x' := by
        calc
          y' = y' + H x' + H x' := by rw [add_assoc, h2 (H x'), add_zero]
          _ = y + H x' := by rw [hy]
      simp [hy']
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, hyz⟩
      rcases Prod.mk.inj hyz with ⟨rfl, rfl⟩
      have hy' : y + H x' + H x' = y := by rw [add_assoc, h2 (H x'), add_zero]
      simp [hy']
  by_cases h : (x', y' + H x', z') = (x, y, z)
  · simp [h, hiff.mp h]
  · have h' : (x', y', z') ≠ (x, y + H x, z) := fun hc => h (hiff.mpr hc)
    simp [h, h']

/-- Characteristic-2 instantiation helper: every vector `y : Fin m → ZMod 2` satisfies `y + y = 0`,
so `xorOracle` is an involutive XOR oracle on `Fin m → ZMod 2`. -/
theorem zmod2_vec_add_self {m : ℕ} (y : Fin m → ZMod 2) : y + y = 0 := by
  funext i
  change y i + y i = 0
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← two_mul, h2, zero_mul]

/-! ## Direct `BitVec m` bitwise-XOR oracle -/

/-- Superposition bitwise-XOR oracle `O_H` on `QState (X × BitVec m × Z)`, mapping coordinate
`(x, y, z)` to amplitude `ψ (x, y ^^^ H x, z)`. Provided alongside `xorOracle` because `BitVec m`
uses `+` for modular addition rather than bitwise XOR. -/
def bitVecXorOracle {X Z : Type*} {m : ℕ} (H : X → BitVec m) :
    QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z) where
  toFun ψ := WithLp.toLp 2 (fun t => ψ (t.1, t.2.1 ^^^ H t.1, t.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `bitVecXorOracle H ψ` at `(x, y, z)`. -/
@[simp] theorem bitVecXorOracle_apply {X Z : Type*} {m : ℕ} (H : X → BitVec m)
    (ψ : QState (X × BitVec m × Z)) (x : X) (y : BitVec m) (z : Z) :
    bitVecXorOracle H ψ (x, y, z) = ψ (x, y ^^^ H x, z) := rfl

/-- `bitVecXorOracle H` is involutive: `O_H ∘ O_H = I`, because `(y ^^^ H x) ^^^ H x = y`. -/
theorem bitVecXorOracle_involutive {X Z : Type*} {m : ℕ} (H : X → BitVec m) :
    (bitVecXorOracle (Z := Z) H).comp (bitVecXorOracle H) = LinearMap.id := by
  ext ψ ⟨x, y, z⟩
  simp [LinearMap.comp_apply, BitVec.xor_assoc]

/-- `bitVecXorOracle H` is unitary on `QState (X × BitVec m × Z)`. -/
theorem bitVecXorOracle_isUnitary {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z] (H : X → BitVec m) :
    IsUnitary (bitVecXorOracle (Z := Z) H) := by
  intro ψ φ
  let e : X × BitVec m × Z ≃ X × BitVec m × Z :=
    { toFun := fun t => (t.1, t.2.1 ^^^ H t.1, t.2.2)
      invFun := fun t => (t.1, t.2.1 ^^^ H t.1, t.2.2)
      left_inv := fun ⟨x, y, z⟩ => by simp [BitVec.xor_assoc]
      right_inv := fun ⟨x, y, z⟩ => by simp [BitVec.xor_assoc] }
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e
    (fun t => starRingEnd ℂ (bitVecXorOracle H ψ t) * bitVecXorOracle H φ t)
    (fun t => starRingEnd ℂ (ψ t) * φ t)
    (fun _ => rfl)

/-- On computational basis states, `bitVecXorOracle H` sends `|x, y, z⟩` to
`|x, y ^^^ H x, z⟩`. -/
theorem bitVecXorOracle_basis {X Z : Type*} {m : ℕ} [DecidableEq X] [DecidableEq Z]
    (H : X → BitVec m) (x : X) (y : BitVec m) (z : Z) :
    bitVecXorOracle H (QState.basis (x, y, z)) = QState.basis (x, y ^^^ H x, z) := by
  ext ⟨x', y', z'⟩
  simp only [bitVecXorOracle_apply, QState.basis, EuclideanSpace.single, PiLp.single_apply]
  have hiff : (x', y' ^^^ H x', z') = (x, y, z) ↔ (x', y', z') = (x, y ^^^ H x, z) := by
    constructor
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, hyz⟩
      rcases Prod.mk.inj hyz with ⟨hy, rfl⟩
      have hy' : y' = y ^^^ H x' := by
        calc
          y' = (y' ^^^ H x') ^^^ H x' := by simp [BitVec.xor_assoc]
          _ = y ^^^ H x' := by rw [hy]
      simp [hy']
    · intro h
      rcases Prod.mk.inj h with ⟨rfl, hyz⟩
      rcases Prod.mk.inj hyz with ⟨rfl, rfl⟩
      simp [BitVec.xor_assoc]
  by_cases h : (x', y' ^^^ H x', z') = (x, y, z)
  · simp [h, hiff.mp h]
  · have h' : (x', y', z') ≠ (x, y ^^^ H x, z) := fun hc => h (hiff.mpr hc)
    simp [h, h']

/-! ## Query register projectors -/

/-- Orthogonal projection onto the query-input subset `S ⊆ X`, retaining amplitudes on
`{(x, y, z) | x ∈ S}` and zeroing coordinates with `x ∉ S`. -/
def queryProj {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)] :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) :=
  coordProj {t : X × Y × Z | t.1 ∈ S}

/-- Coordinatewise evaluation of `queryProj S ψ` at `(x, y, z)`. -/
@[simp] theorem queryProj_apply {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)]
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    queryProj S ψ (x, y, z) = if x ∈ S then ψ (x, y, z) else 0 := rfl

/-- Complementary query projector `I - queryProj S`, zeroing amplitudes on `S` and keeping
amplitudes outside `S`. -/
abbrev queryProjCompl {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)] :
    QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z) :=
  (LinearMap.id : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) - queryProj S

/-- Coordinatewise evaluation of the complementary query projector `queryProjCompl S ψ`. -/
@[simp] theorem queryProjCompl_apply {X Y Z : Type*} (S : Set X) [DecidablePred (· ∈ S)]
    (ψ : QState (X × Y × Z)) (x : X) (y : Y) (z : Z) :
    queryProjCompl S ψ (x, y, z) = if x ∈ S then 0 else ψ (x, y, z) :=
  coordProj_compl_apply {t : X × Y × Z | t.1 ∈ S} ψ (x, y, z)

/-- Every query-register projection `queryProj S` is an orthogonal projector. -/
theorem queryProj_isProj {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set X) [DecidablePred (· ∈ S)] :
    IsProj (queryProj (Y := Y) (Z := Z) S) :=
  coordProj_isProj {t : X × Y × Z | t.1 ∈ S}

/-- The complementary query projector `queryProjCompl S` is an orthogonal projector. -/
theorem queryProjCompl_isProj {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (S : Set X) [DecidablePred (· ∈ S)] :
    IsProj (queryProjCompl (Y := Y) (Z := Z) S) :=
  (queryProj_isProj S).compl

/-- The squared norms of `queryProj {x | f x = a} ψ` summed over all fibers `a : α` equal
`‖ψ‖ ^ 2`. Used to aggregate query weight over prefixes or partitions of the oracle domain. -/
theorem sum_norm_sq_queryProj_fiber {X Y Z α : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype α] [DecidableEq α]
    (f : X → α) (ψ : QState (X × Y × Z)) :
    ∑ a : α, ‖queryProj {x : X | f x = a} ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simpa [queryProj] using
    sum_norm_sq_coordProj_fiber (fun t : X × Y × Z => f t.1) ψ

/-- The squared norms of singleton query projections `queryProj {x} ψ` summed over all `x : X`
equal `‖ψ‖ ^ 2`. -/
theorem sum_norm_sq_queryProj_singleton {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    (ψ : QState (X × Y × Z)) :
    ∑ x : X, ‖queryProj ({x} : Set X) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h := sum_norm_sq_queryProj_fiber (fun x : X => x) ψ
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpt : queryProj ({x} : Set X) ψ = queryProj {y : X | y = x} ψ := by
    ext ⟨x', y', z'⟩
    change queryProj ({x} : Set X) ψ (x', y', z') = queryProj {y : X | y = x} ψ (x', y', z')
    rw [queryProj_apply, queryProj_apply]
    by_cases hx : x' = x <;> simp [hx]
  rw [hpt]

/-! ## Agreement outside `S` -/

/-- If two linear oracles `O_G` and `O_H` agree on the complement of `queryProj S`, then their
difference factors through `queryProj S`: `(O_G - O_H) ψ = (O_G - O_H) (queryProj S ψ)`. -/
theorem oracle_sub_eq_queryProj_of_agrees_outside {X Y Z : Type*}
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ))
    (ψ : QState (X × Y × Z)) :
    (O_G - O_H) ψ = (O_G - O_H) (queryProj S ψ) := by
  have hsplit : ψ = queryProj S ψ + queryProjCompl S ψ := by
    simp [queryProjCompl, LinearMap.sub_apply]
  conv_lhs => rw [hsplit]
  rw [map_add]
  have hzero : (O_G - O_H) (queryProjCompl S ψ) = 0 := by
    rw [LinearMap.sub_apply, hagree ψ, sub_self]
  rw [hzero, add_zero]

/-- **One-step oracle difference bound.** If two unitary oracles `O_G` and `O_H` agree outside
`S`, then `‖O_G ψ - O_H ψ‖ ≤ 2 * ‖queryProj S ψ‖`. -/
theorem norm_oracle_sub_le_of_agrees_outside {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)]
    (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ : QState (X × Y × Z),
      O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ))
    (ψ : QState (X × Y × Z)) :
    ‖O_G ψ - O_H ψ‖ ≤ 2 * ‖queryProj S ψ‖ := by
  have hfac : O_G ψ - O_H ψ = O_G (queryProj S ψ) - O_H (queryProj S ψ) :=
    oracle_sub_eq_queryProj_of_agrees_outside hagree ψ
  rw [hfac]
  calc
    ‖O_G (queryProj S ψ) - O_H (queryProj S ψ)‖
        ≤ ‖O_G (queryProj S ψ)‖ + ‖O_H (queryProj S ψ)‖ := norm_sub_le _ _
    _ = ‖queryProj S ψ‖ + ‖queryProj S ψ‖ := by rw [hG.norm_eq, hH.norm_eq]
    _ = 2 * ‖queryProj S ψ‖ := by ring

/-- When `G` and `H` agree outside `S`, `xorOracle G` and `xorOracle H` coincide on the range of
`queryProjCompl S`. -/
theorem xorOracle_agrees_outside {X Y Z : Type*} [AddCommGroup Y]
    {G H : X → Y} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) (ψ : QState (X × Y × Z)) :
    xorOracle G (queryProjCompl S ψ) = xorOracle H (queryProjCompl S ψ) := by
  ext ⟨x, y, z⟩
  simp only [xorOracle_apply, queryProjCompl_apply]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, hagree x hx]

/-- When `G` and `H` agree outside `S`, `(xorOracle G - xorOracle H) ψ` equals
`(xorOracle G - xorOracle H) (queryProj S ψ)`. -/
theorem xorOracle_sub_eq_queryProj {X Y Z : Type*} [AddCommGroup Y]
    {G H : X → Y} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) (ψ : QState (X × Y × Z)) :
    (xorOracle (Z := Z) G - xorOracle (Z := Z) H) ψ =
      (xorOracle (Z := Z) G - xorOracle (Z := Z) H) (queryProj S ψ) :=
  oracle_sub_eq_queryProj_of_agrees_outside (xorOracle_agrees_outside hagree) ψ

/-- When `G` and `H` agree outside `S`, `‖xorOracle G ψ - xorOracle H ψ‖ ≤ 2 * ‖queryProj S ψ‖`. -/
theorem norm_xorOracle_sub_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Y] {G H : X → Y} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) (ψ : QState (X × Y × Z)) :
    ‖xorOracle G ψ - xorOracle H ψ‖ ≤ 2 * ‖queryProj S ψ‖ :=
  norm_oracle_sub_le_of_agrees_outside
    (xorOracle_isUnitary G) (xorOracle_isUnitary H)
    (xorOracle_agrees_outside hagree) ψ

/-- When `G` and `H` agree outside `S`, `bitVecXorOracle G` and `bitVecXorOracle H` coincide on
the range of `queryProjCompl S`. -/
theorem bitVecXorOracle_agrees_outside {X Z : Type*} {m : ℕ}
    {G H : X → BitVec m} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) (ψ : QState (X × BitVec m × Z)) :
    bitVecXorOracle G (queryProjCompl S ψ) = bitVecXorOracle H (queryProjCompl S ψ) := by
  ext ⟨x, y, z⟩
  simp only [bitVecXorOracle_apply, queryProjCompl_apply]
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx, hagree x hx]

/-- When `G` and `H` agree outside `S`, `(bitVecXorOracle G - bitVecXorOracle H) ψ` factors
through `queryProj S`. -/
theorem bitVecXorOracle_sub_eq_queryProj {X Z : Type*} {m : ℕ}
    {G H : X → BitVec m} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) (ψ : QState (X × BitVec m × Z)) :
    (bitVecXorOracle (Z := Z) G - bitVecXorOracle (Z := Z) H) ψ =
      (bitVecXorOracle (Z := Z) G - bitVecXorOracle (Z := Z) H) (queryProj S ψ) :=
  oracle_sub_eq_queryProj_of_agrees_outside (bitVecXorOracle_agrees_outside hagree) ψ

/-- When `G` and `H` agree outside `S`,
`‖bitVecXorOracle G ψ - bitVecXorOracle H ψ‖ ≤ 2 * ‖queryProj S ψ‖`. -/
theorem norm_bitVecXorOracle_sub_le {X Z : Type*} {m : ℕ}
    [Fintype X] [Fintype (BitVec m)] [Fintype Z]
    {G H : X → BitVec m} {S : Set X} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : X, x ∉ S → G x = H x) (ψ : QState (X × BitVec m × Z)) :
    ‖bitVecXorOracle G ψ - bitVecXorOracle H ψ‖ ≤ 2 * ‖queryProj S ψ‖ :=
  norm_oracle_sub_le_of_agrees_outside
    (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H)
    (bitVecXorOracle_agrees_outside hagree) ψ

/-! ## Quantum oracle algorithms -/

/-- A `q`-query quantum oracle algorithm acting on `QState (X × Y × Z)`. It starts from a
unit-norm state `initState` and alternates `q + 1` unitary transitions `step 0, …, step q` with
`q` oracle calls: `U_0`, then `O`, `U_1`, …, `O`, `U_q`. -/
structure QAlg (X Y Z : Type*) [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ) where
  /-- Initial quantum state before `step 0`. -/
  initState : QState (X × Y × Z)
  /-- Unit-norm certificate for `initState`. -/
  initState_norm : ‖initState‖ = 1
  /-- Unitary transitions `U_0, …, U_q` interleaved with the `q` oracle calls. -/
  step : Fin (q + 1) → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
  /-- Every transition operator `step k` is unitary. -/
  step_unitary : ∀ k : Fin (q + 1), IsUnitary (step k)

/-- Non-vacuity witness: on any nonempty finite registers `(X, Y, Z)` and any query count `q`, a
trivial `q`-query algorithm exists using `QState.basis (x₀, y₀, z₀)` and identity transitions. -/
noncomputable def QAlg.trivial {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (x₀ : X) (y₀ : Y) (z₀ : Z) (q : ℕ) :
    QAlg X Y Z q where
  initState := QState.basis (x₀, y₀, z₀)
  initState_norm := QState.norm_basis (x₀, y₀, z₀)
  step _ := LinearMap.id
  step_unitary _ := IsUnitary.id

/-- Auxiliary recursion computing the state of `A` after `n` calls to oracle operator `O` (with
`n ≤ q`). Used to define `stateBeforeQueryWith` with definitional base and successor equations. -/
def stateBeforeQueryWithAux {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    (n : ℕ) → n ≤ q → QState (X × Y × Z)
  | 0, _ => A.step ⟨0, Nat.zero_lt_succ q⟩ A.initState
  | n + 1, hn =>
      A.step ⟨n + 1, Nat.lt_succ_of_le hn⟩ (O (stateBeforeQueryWithAux A O n (Nat.le_of_succ_le hn)))

/-- The state of `A` after `k` calls to oracle operator `O` and unitary `A.step k`. For
`k : Fin q`, `stateBeforeQueryWith A O k.castSucc` is the state immediately before the `k`-th
oracle call; at `Fin.last q` it is the final state after all `q` oracle calls and `A.step q`. -/
def stateBeforeQueryWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (k : Fin (q + 1)) : QState (X × Y × Z) :=
  stateBeforeQueryWithAux A O k.val (Nat.le_of_lt_succ k.isLt)

/-- Before the first oracle call (`k = 0`), the state is `A.step 0 A.initState`. -/
@[simp] theorem stateBeforeQueryWith_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    stateBeforeQueryWith A O 0 = A.step 0 A.initState := rfl

/-- Advancing one query applies oracle `O` followed by unitary `A.step k.succ`. -/
@[simp] theorem stateBeforeQueryWith_succ {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (k : Fin q) :
    stateBeforeQueryWith A O k.succ =
      A.step k.succ (O (stateBeforeQueryWith A O k.castSucc)) := rfl

/-- Final output state of `A` after all `q` calls to oracle operator `O` and the final unitary
`A.step (Fin.last q)`. -/
def runQAlgWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    QState (X × Y × Z) :=
  stateBeforeQueryWith A O (Fin.last q)

/-- Every intermediate state `stateBeforeQueryWith A O k` has unit norm whenever `O` is
unitary. -/
theorem norm_stateBeforeQueryWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hO : IsUnitary O) (k : Fin (q + 1)) :
    ‖stateBeforeQueryWith A O k‖ = 1 := by
  refine Fin.induction ?_ ?_ k
  · rw [stateBeforeQueryWith_zero, (A.step_unitary 0).norm_eq, A.initState_norm]
  · intro i ih
    rw [stateBeforeQueryWith_succ, (A.step_unitary i.succ).norm_eq, hO.norm_eq, ih]

/-- The final output state `runQAlgWith A O` has unit norm whenever `O` is unitary. -/
theorem norm_runQAlgWith {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
    (A : QAlg X Y Z q) {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hO : IsUnitary O) :
    ‖runQAlgWith A O‖ = 1 :=
  norm_stateBeforeQueryWith A hO (Fin.last q)

/-- The state of `A` after `k` calls to `xorOracle H`. -/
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

/-- Final output state of `A` running with the superposition oracle `xorOracle H`. -/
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
    [AddCommGroup Y] {q : ℕ} (A : QAlg X Y Z q) (H : X → Y) :
    ‖runQAlg A H‖ = 1 :=
  norm_runQAlgWith A (xorOracle_isUnitary H)

/-- The state of `A` after `k` calls to `bitVecXorOracle H`. -/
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

/-- Final output state of `A` running with the `BitVec m` bitwise-XOR oracle
`bitVecXorOracle H`. -/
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
    (A : QAlg X (BitVec m) Z q) (H : X → BitVec m) :
    ‖runQAlgBitVec A H‖ = 1 :=
  norm_runQAlgWith A (bitVecXorOracle_isUnitary H)

end Xiphos.QROM
