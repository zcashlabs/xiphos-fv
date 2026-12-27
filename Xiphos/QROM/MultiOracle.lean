module

public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.Oracle
public import Xiphos.QROM.O2H
public import Xiphos.QROM.CompressedOracle
public import Xiphos.Security.Model
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interactive Multi-Oracle Quantum-Classical Execution and QROM Lifting

This module formalizes finite-dimensional multi-oracle quantum-classical adversaries that interleave
superposition XOR queries across a finite oracle family (specialized to Xiphos's seven
domain-separated random oracles `XiphosOracleId`) with `qD` adaptive classical decryption-oracle
rounds, and lifts the single-oracle QROM theorems of `O2H` and `CompressedOracle` directly to this
interactive setting.

## What is here

* **Multi-oracle registers and superposition XOR family**: `MultiReg`, `MultiTables`,
  `OtherTables`, `multiXorOracle`, and `splitRegEquiv` define the finite-dimensional product
  register space and exact coordinate-splitting unitary isomorphism isolating any oracle `i`.
* **Interactive quantum-classical adversaries (`InteractiveQAlg`)**: concrete round-by-round
  quantum query schedules (`sched`), classically-controlled block unitaries (`blockUnitaries`)
  conditioned on the full classical `(query, response)` transcript `Transcript Q Resp r`,
  projective query readouts (`queryExtract`), and exact transcript-summed execution semantics
  (`runInteractiveQAlg`, `interactiveProb`, `interactiveProb_nonneg`, `interactiveProb_le_one`).
* **Deferred-measurement purification and single/two-oracle folding**: `recordQueryUnitary`,
  `ctrlBlockUnitary`, `FlatStep`, `foldUnitaries`, `projectToSingleOracle`, and `projectToTwoOracles`
  purify the `qD` classical query measurements into a unitary record register and fold all
  non-target oracle unitaries and classically-controlled steps into a genuine `Xiphos.QROM.QAlg`
  whose output state and Born-rule probability match `interactiveProb` identically.
* **Multi-oracle O2H and compressed-oracle lifting**: `multi_o2h_lift_prob_le`,
  `multi_semiclassical_o2h_lift_prob_le`, `multi_hidden_fiber_lift_prob_le`,
  `multi_hidden_prefix_lift_prob_le` (plus averaged variants), `multi_comp_equiv_uniform`,
  `multi_comp_collision_lift_prob_le`, `multi_comp_noColl_proj_prob_le`,
  `multi_comp_dbRel_hit_lift_prob_le`, and `multi_comp_extract_lift_prob_le`.
* **Adaptive `qD`-round classical-oracle hybrid telescoping**: `hybridClassicalOracle`,
  `multi_round_hybrid_telescope_prob_le`, `roundDisagreeProb`, `hybrid_step_le_roundDisagreeProb`,
  `multi_round_disagree_prob_le`, `multi_round_bad_event_prob_le`, and
  `multi_round_uniform_bound_prob_le`.
* **Xiphos 7-oracle specialization**: `xiphosQDom`, `XiphosOracleCodec`, `decapQueryEquiv`, and
  `u12OutcomeEquiv`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security
open scoped InnerProductSpace

/-! ## Elementary finite-type, averaging, and Hilbert-space isomorphism utilities -/

/-- Swap two elements `a` and `b` in a type with decidable equality, fixing all other elements.
Used to construct involutive unitary query-recording and two-oracle routing gates without extra
permutation imports. -/
def swapVal {α : Type*} [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

/-- `swapVal a b` maps `a` to `b`. -/
@[simp] theorem swapVal_left {α : Type*} [DecidableEq α] (a b : α) : swapVal a b a = b := by
  simp [swapVal]

/-- `swapVal a b` maps `b` to `a`. -/
@[simp] theorem swapVal_right {α : Type*} [DecidableEq α] (a b : α) : swapVal a b b = a := by
  by_cases h : b = a
  · subst h; simp [swapVal]
  · simp [swapVal, h]

/-- `swapVal a b` is an involution on every element `x`. -/
theorem swapVal_involutive {α : Type*} [DecidableEq α] (a b x : α) :
    swapVal a b (swapVal a b x) = x := by
  unfold swapVal
  by_cases hxa : x = a
  · subst hxa; by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

/-- Append one element `a` to the end of a `Fin n`-indexed tuple, yielding a `Fin (n + 1)`-indexed
tuple. Defined explicitly so `castSucc` and `last` simplify without extra tuple imports. -/
def snocFin {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun k => if h : k.val < n then f ⟨k.val, h⟩ else a

/-- Evaluating `snocFin f a` at `k.castSucc` recovers `f k`. -/
@[simp] theorem snocFin_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (k : Fin n) :
    snocFin f a k.castSucc = f k := by
  simp [snocFin, k.isLt]

/-- Evaluating `snocFin f a` at `Fin.last n` recovers `a`. -/
@[simp] theorem snocFin_last {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    snocFin f a (Fin.last n) = a := by
  simp [snocFin]

/-- Explicit bijection splitting `Fin (n + 1) → α` into its `Fin n` prefix and last entry. -/
def finSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun g := (fun k => g k.castSucc, g (Fin.last n))
  invFun p := snocFin p.1 p.2
  left_inv g := by
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp [snocFin]
    · intro i; simp [snocFin, i.isLt]
  right_inv p := by
    rcases p with ⟨f, a⟩
    refine Prod.ext ?_ (by simp)
    funext k; simp

/-- The average of a function bounded above by `B` over a nonempty finite type is at most `B`. -/
theorem avg_le_of_forall_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (B : ℝ)
    (hf : ∀ a : α, f a ≤ B) :
    (∑ a : α, f a) / (Fintype.card α : ℝ) ≤ B := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ a : α, f a ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => hf a
    _ = B * (Fintype.card α : ℝ) := by simp [Finset.sum_const, mul_comm]

/-- If every `|f a| ≤ B` on a nonempty finite type, then the absolute value of the average of `f`
is at most `B`. -/
theorem abs_avg_le_of_forall_abs_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (B : ℝ)
    (hf : ∀ a : α, |f a| ≤ B) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ)| ≤ B := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hpos]
  calc
    |∑ a : α, f a| / (Fintype.card α : ℝ)
        ≤ (∑ a : α, |f a|) / (Fintype.card α : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hpos)
    _ ≤ B := avg_le_of_forall_le (fun a => |f a|) B hf

/-- Averaging argument: for any real-valued function on a nonempty finite type, some witness
element `a*` achieves value at least the average. -/
theorem avg_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, (∑ x : α, f x) / (Fintype.card α : ℝ) ≤ f a := by
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset α) f Finset.univ_nonempty
  exact ⟨a, avg_le_of_forall_le f (f a) fun x => hmax x (Finset.mem_univ x)⟩

/-- Absolute-value averaging argument: for any real-valued function on a nonempty finite type,
some witness element `a*` bounds `|(∑ x, f x) / |α|| ≤ |f a*|`. -/
theorem abs_avg_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, |(∑ x : α, f x) / (Fintype.card α : ℝ)| ≤ |f a| := by
  obtain ⟨a, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset α) (fun x => |f x|) Finset.univ_nonempty
  exact ⟨a, abs_avg_le_of_forall_abs_le f |f a| fun x => hmax x (Finset.mem_univ x)⟩

/-- Unitary coordinate-reindexing linear map induced by a bijection `e : α ≃ β` between finite
bases, mapping `ψ : QState α` to `fun b => ψ (e.symm b)`. -/
def equivUnitary {α β : Type*} (e : α ≃ β) : QState α →ₗ[ℂ] QState β where
  toFun ψ := WithLp.toLp 2 (fun b => ψ (e.symm b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `equivUnitary e`. -/
@[simp] theorem equivUnitary_apply {α β : Type*} (e : α ≃ β) (ψ : QState α) (b : β) :
    equivUnitary e ψ b = ψ (e.symm b) := rfl

/-- `equivUnitary e.symm` is the left inverse of `equivUnitary e`. -/
@[simp] theorem equivUnitary_symm_apply {α β : Type*} (e : α ≃ β) (ψ : QState α) :
    equivUnitary e.symm (equivUnitary e ψ) = ψ := by
  ext a
  simp [equivUnitary_apply]

/-- `equivUnitary e` is the left inverse of `equivUnitary e.symm`. -/
@[simp] theorem equivUnitary_apply_symm {α β : Type*} (e : α ≃ β) (φ : QState β) :
    equivUnitary e (equivUnitary e.symm φ) = φ := by
  ext b
  simp [equivUnitary_apply]

/-- `equivUnitary e` preserves all complex inner products. -/
theorem equivUnitary_inner {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ φ : QState α) :
    ⟪equivUnitary e ψ, equivUnitary e φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e.symm
    (fun b => starRingEnd ℂ (equivUnitary e ψ b) * equivUnitary e φ b)
    (fun a => starRingEnd ℂ (ψ a) * φ a)
    (fun _ => rfl)

/-- `equivUnitary e` preserves norms. -/
theorem equivUnitary_norm_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (ψ : QState α) :
    ‖equivUnitary e ψ‖ = ‖ψ‖ := by
  have hsq : ‖equivUnitary e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), equivUnitary_inner]
  have h1 : 0 ≤ ‖equivUnitary e ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

/-- Conjugate a linear operator `U` on `QState α` to `QState β` along a basis equivalence
`e : α ≃ β`. -/
def conjUnitary {α β : Type*} (e : α ≃ β) (U : QState α →ₗ[ℂ] QState α) :
    QState β →ₗ[ℂ] QState β :=
  (equivUnitary e).comp (U.comp (equivUnitary e.symm))

/-- Conjugating a unitary operator along `e : α ≃ β` preserves unitarity. -/
theorem conjUnitary_isUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {U : QState α →ₗ[ℂ] QState α} (hU : IsUnitary U) :
    IsUnitary (conjUnitary e U) := by
  intro ψ φ
  show ⟪equivUnitary e (U (equivUnitary e.symm ψ)),
        equivUnitary e (U (equivUnitary e.symm φ))⟫_ℂ = ⟪ψ, φ⟫_ℂ
  rw [equivUnitary_inner, hU, equivUnitary_inner]

/-- Conjugating an orthogonal projector along `e : α ≃ β` yields an orthogonal projector. -/
theorem conjUnitary_isProj {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {P : QState α →ₗ[ℂ] QState α} (hP : IsProj P) :
    IsProj (conjUnitary e P) := by
  refine ⟨?_, ?_⟩
  · ext φ b
    change equivUnitary e (P (equivUnitary e.symm (equivUnitary e (P (equivUnitary e.symm φ))))) b =
      equivUnitary e (P (equivUnitary e.symm φ)) b
    rw [equivUnitary_symm_apply, hP.idem]
  · intro ψ φ
    show ⟪equivUnitary e (P (equivUnitary e.symm ψ)), φ⟫_ℂ =
      ⟪ψ, equivUnitary e (P (equivUnitary e.symm φ))⟫_ℂ
    calc
      ⟪equivUnitary e (P (equivUnitary e.symm ψ)), φ⟫_ℂ
          = ⟪equivUnitary e (P (equivUnitary e.symm ψ)),
              equivUnitary e (equivUnitary e.symm φ)⟫_ℂ := by rw [equivUnitary_apply_symm]
      _ = ⟪P (equivUnitary e.symm ψ), equivUnitary e.symm φ⟫_ℂ := equivUnitary_inner e _ _
      _ = ⟪equivUnitary e.symm ψ, P (equivUnitary e.symm φ)⟫_ℂ := hP.selfAdjoint _ _
      _ = ⟪equivUnitary e (equivUnitary e.symm ψ),
            equivUnitary e (P (equivUnitary e.symm φ))⟫_ℂ := (equivUnitary_inner e _ _).symm
      _ = ⟪ψ, equivUnitary e (P (equivUnitary e.symm φ))⟫_ℂ := by rw [equivUnitary_apply_symm]

/-- Conjugating both projector `P` and state `ψ` by `equivUnitary e` preserves `measProb`. -/
theorem measProb_conjUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : QState α →ₗ[ℂ] QState α) (ψ : QState α) :
    measProb (conjUnitary e P) (equivUnitary e ψ) = measProb P ψ := by
  unfold measProb conjUnitary
  simp only [LinearMap.comp_apply, equivUnitary_symm_apply]
  rw [equivUnitary_norm_eq]

/-! ## Multi-oracle register space and superposition XOR oracle family -/

/-- Product basis of a multi-oracle quantum adversary: one `(query, answer)` register pair
`dom i × BitVec (outBits i)` per oracle `i : ι`, plus an adversary workspace register `W`. -/
abbrev MultiReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W : Type) :=
  ((i : ι) → dom i × BitVec (outBits i)) × W

/-- Complement of oracle `i`'s register inside `MultiReg`: all other oracles' query/answer
registers together with the adversary workspace `W`. -/
abbrev RestReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W : Type) (i : ι) :=
  ((j : {j : ι // j ≠ i}) → dom j.1 × BitVec (outBits j.1)) × W

/-- Full assignment of bit-vector random-oracle tables across all oracles `i : ι`. -/
abbrev MultiTables (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) :=
  (i : ι) → (dom i → BitVec (outBits i))

/-- Assignment of all random-oracle tables except target oracle `i`. -/
abbrev OtherTables (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) (i : ι) :=
  (j : {j : ι // j ≠ i}) → (dom j.1 → BitVec (outBits j.1))

/-- Drop oracle `i` from a full multi-oracle table family `H`. -/
def dropOracle {ι : Type} {dom : ι → Type} {outBits : ι → ℕ}
    (H : MultiTables ι dom outBits) (i : ι) : OtherTables ι dom outBits i :=
  fun j => H j.1

/-- Merge an assignment `H_rest` of the other oracles with a table `H_i` for oracle `i`. -/
def mergeTables {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i)) :
    MultiTables ι dom outBits :=
  fun j => if h : j = i then h ▸ H_i else H_rest ⟨j, h⟩

/-- Evaluating `mergeTables i H_rest H_i` at `i` returns `H_i`. -/
@[simp] theorem mergeTables_self {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i)) :
    mergeTables i H_rest H_i i = H_i := by
  simp [mergeTables]

/-- Evaluating `mergeTables i H_rest H_i` at `j ≠ i` returns `H_rest ⟨j, h⟩`. -/
@[simp] theorem mergeTables_ne {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i j : ι} (h : j ≠ i) (H_rest : OtherTables ι dom outBits i)
    (H_i : dom i → BitVec (outBits i)) :
    mergeTables i H_rest H_i j = H_rest ⟨j, h⟩ := by
  simp [mergeTables, h]

/-- Merging `dropOracle H i` back with `H i` recovers `H`. -/
@[simp] theorem mergeTables_dropOracle {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} (H : MultiTables ι dom outBits) (i : ι) :
    mergeTables i (dropOracle H i) (H i) = H := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, dropOracle]

/-- Dropping `i` from `mergeTables i H_rest H_i` recovers `H_rest`. -/
@[simp] theorem dropOracle_mergeTables {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} (i : ι) (H_rest : OtherTables ι dom outBits i)
    (H_i : dom i → BitVec (outBits i)) :
    dropOracle (mergeTables i H_rest H_i) i = H_rest := by
  funext ⟨j, hne⟩
  simp [dropOracle, hne]

/-- Bijection splitting `MultiTables ι dom outBits` into `OtherTables` and oracle `i`'s table. -/
def tablesSplitEquiv {ι : Type} [DecidableEq ι] (dom : ι → Type) (outBits : ι → ℕ) (i : ι) :
    MultiTables ι dom outBits ≃ OtherTables ι dom outBits i × (dom i → BitVec (outBits i)) where
  toFun H := (dropOracle H i, H i)
  invFun p := mergeTables i p.1 p.2
  left_inv H := mergeTables_dropOracle H i
  right_inv p := Prod.ext (dropOracle_mergeTables i p.1 p.2) (mergeTables_self i p.1 p.2)

/-- Superposition bitwise-XOR oracle `O_{H_i}` for oracle `i : ι` acting on `MultiReg`:
on basis coordinate `(reg, w)`, XORs `H_i (reg i).1` into `(reg i).2` and fixes all other oracle
registers `j ≠ i` and the workspace `w`. -/
def multiXorOracle {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (H_i : dom i → BitVec (outBits i)) :
    QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W) where
  toFun ψ := WithLp.toLp 2 fun t =>
    ψ (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H_i (t.1 i).1), t.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `multiXorOracle i H_i`. -/
@[simp] theorem multiXorOracle_apply {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} {W : Type} (i : ι) (H_i : dom i → BitVec (outBits i))
    (ψ : QState (MultiReg dom outBits W))
    (reg : (j : ι) → dom j × BitVec (outBits j)) (w : W) :
    multiXorOracle i H_i ψ (reg, w) =
      ψ (Function.update reg i ((reg i).1, (reg i).2 ^^^ H_i (reg i).1), w) := rfl

/-- `multiXorOracle i H_i` is involutive because bitwise XOR cancels itself. -/
theorem multiXorOracle_involutive {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} {W : Type} (i : ι) (H_i : dom i → BitVec (outBits i)) :
    (multiXorOracle (W := W) i H_i).comp (multiXorOracle i H_i) = LinearMap.id := by
  ext ψ ⟨reg, w⟩
  simp only [LinearMap.comp_apply, LinearMap.id_apply, multiXorOracle_apply,
    Function.update_self, Function.update_idem, BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero, Prod.mk.eta, Function.update_eq_self]

/-- `multiXorOracle i H_i` is unitary on `QState (MultiReg dom outBits W)`. -/
theorem multiXorOracle_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (i : ι) (H_i : dom i → BitVec (outBits i)) :
    IsUnitary (multiXorOracle (W := W) i H_i) := by
  intro ψ φ
  let e : MultiReg dom outBits W ≃ MultiReg dom outBits W :=
    { toFun := fun t => (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H_i (t.1 i).1), t.2)
      invFun := fun t => (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H_i (t.1 i).1), t.2)
      left_inv := fun ⟨reg, w⟩ => by
        simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]
      right_inv := fun ⟨reg, w⟩ => by
        simp [Function.update_self, Function.update_idem, BitVec.xor_assoc] }
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e
    (fun t => starRingEnd ℂ (multiXorOracle i H_i ψ t) * multiXorOracle i H_i φ t)
    (fun t => starRingEnd ℂ (ψ t) * φ t)
    (fun _ => rfl)

/-- Bijection splitting `MultiReg dom outBits W` into oracle `i`'s `(query, answer)` pair and the
residual register `RestReg dom outBits W i`. -/
def splitRegEquiv {ι : Type} [DecidableEq ι] (dom : ι → Type) (outBits : ι → ℕ) (W : Type)
    (i : ι) :
    MultiReg dom outBits W ≃ dom i × BitVec (outBits i) × RestReg dom outBits W i where
  toFun t := ((t.1 i).1, (t.1 i).2, (fun j => t.1 j.1, t.2))
  invFun p := (fun j => if h : j = i then h ▸ (p.1, p.2.1) else p.2.2.1 ⟨j, h⟩, p.2.2.2)
  left_inv t := by
    rcases t with ⟨reg, w⟩
    refine Prod.ext ?_ rfl
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, y, rest, w⟩
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl))
    funext ⟨j, hne⟩
    simp [hne]

/-- Conjugating `multiXorOracle i H_i` by `equivUnitary (splitRegEquiv ... i)` yields the exact
single-oracle `bitVecXorOracle H_i` from `Xiphos.QROM.Oracle`. -/
theorem equivUnitary_splitReg_multiXorOracle {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type} (i : ι) (H_i : dom i → BitVec (outBits i))
    (ψ : QState (MultiReg dom outBits W)) :
    equivUnitary (splitRegEquiv dom outBits W i) (multiXorOracle i H_i ψ) =
      bitVecXorOracle H_i (equivUnitary (splitRegEquiv dom outBits W i) ψ) := by
  ext ⟨x, y, rest, w⟩
  simp only [equivUnitary_apply, multiXorOracle_apply, bitVecXorOracle_apply, splitRegEquiv,
    Equiv.coe_fn_symm_mk, ↓reduceDIte]
  refine congrArg ψ (Prod.ext ?_ rfl)
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-! ## Interactive multi-oracle quantum-classical adversaries (`InteractiveQAlg`) -/

/-- Classical transcript of the first `r` adaptive decryption-oracle `(query, response)` pairs. -/
abbrev Transcript (Q Resp : Type) (r : ℕ) := Fin r → Q × Resp

/-- Realize a sequence of classical queries `qs : Fin r → Q` against round-indexed classical
oracle `O_dec : Fin qD → Q → Resp` (for `r ≤ qD`) into a full `(query, response)` transcript. -/
def realizeTranscript {Q Resp : Type} {qD r : ℕ} (hr : r ≤ qD)
    (O_dec : Fin qD → Q → Resp) (qs : Fin r → Q) : Transcript Q Resp r :=
  fun k => (qs k, O_dec ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ (qs k))

/-- Total number of superposition queries made to oracle `i` across all `qD + 1` quantum blocks of
a concrete schedule `sched : Fin (qD + 1) → List ι`. -/
def totalQueryCount {ι : Type} [DecidableEq ι] {qD : ℕ}
    (sched : Fin (qD + 1) → List ι) (i : ι) : ℕ :=
  ∑ r : Fin (qD + 1), (sched r).count i

/-- An explicit interactive multi-oracle quantum-classical adversary making `qD` adaptive
classical decryption-oracle queries interleaved with `qD + 1` quantum query blocks over the
multi-oracle register `MultiReg dom outBits W`.

Each block `r : Fin (qD + 1)` follows a concrete oracle schedule `sched r : List ι`, applying
classically-controlled unitaries `blockUnitaries r τ` conditioned on the transcript `τ` of all
prior classical `(query, response)` pairs. Between block `r` and block `r + 1`, the adversary
projectively measures `queryExtract r`, submits the measured classical query to the classical
oracle, and continues conditioned on the response. -/
structure InteractiveQAlg (ι : Type) [Fintype ι] [DecidableEq ι]
    (dom : ι → Type) [∀ i, Fintype (dom i)] [∀ i, DecidableEq (dom i)]
    (outBits : ι → ℕ) (W Q Resp : Type)
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    (qD : ℕ) where
  /-- Initial quantum state before block `0`. -/
  initState : QState (MultiReg dom outBits W)
  /-- Unit-norm certificate for `initState`. -/
  initState_norm : ‖initState‖ = 1
  /-- Concrete multi-oracle query schedule for each of the `qD + 1` quantum blocks. -/
  sched : Fin (qD + 1) → List ι
  /-- Classically-controlled block unitaries conditioned on the transcript of prior classical
  rounds. -/
  blockUnitaries : (r : Fin (qD + 1)) → Transcript Q Resp r.val →
    Fin ((sched r).length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  /-- Every block transition operator is unitary. -/
  blockUnitaries_unitary : ∀ r τ k, IsUnitary (blockUnitaries r τ k)
  /-- Classical query register readout measured at the end of block `r < qD`. -/
  queryExtract : Fin qD → MultiReg dom outBits W → Q
  /-- Final output measurement projector conditioned on the full classical transcript. -/
  outProj : Transcript Q Resp qD →
    (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  /-- Every final output projector is an orthogonal projector. -/
  outProj_isProj : ∀ τ, IsProj (outProj τ)

/-- Non-vacuity witness: on any nonempty registers and classical query type, a trivial `0`-query
interactive adversary exists using a basis state and identity transitions. -/
noncomputable def InteractiveQAlg.trivial {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ i, Fintype (dom i)] [∀ i, DecidableEq (dom i)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    (s₀ : MultiReg dom outBits W) (q₀ : Q) (qD : ℕ) :
    InteractiveQAlg ι dom outBits W Q Resp qD where
  initState := QState.basis s₀
  initState_norm := QState.norm_basis s₀
  sched _ := []
  blockUnitaries _ _ _ := LinearMap.id
  blockUnitaries_unitary _ _ _ := IsUnitary.id
  queryExtract _ _ := q₀
  outProj _ := LinearMap.id
  outProj_isProj _ := ⟨rfl, fun _ _ => rfl⟩

/-- Auxiliary recursion building the linear evolution operator of one quantum query block along a
schedule prefix `n ≤ L.length`. -/
def runBlockOpAux {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    (n : ℕ) → n ≤ L.length →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  | 0, _ => U ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, hn =>
      let i := L[n]
      (U ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
        ((multiXorOracle i (H i)).comp (runBlockOpAux H L U n (Nat.le_of_succ_le hn)))

/-- Unitary evolution operator of a single quantum block `L : List ι` with transitions `U` against
multi-oracle tables `H`. -/
def runBlockOp {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W) :=
  runBlockOpAux H L U L.length (le_refl L.length)

/-- Every prefix of `runBlockOpAux` is unitary when all transitions `U k` are unitary. -/
theorem runBlockOpAux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (hU : ∀ k, IsUnitary (U k)) :
    ∀ (n : ℕ) (hn : n ≤ L.length), IsUnitary (runBlockOpAux H L U n hn) := by
  intro n
  induction n with
  | zero => intro _; exact hU _
  | succ n ih =>
    intro hn
    exact (hU _).comp ((multiXorOracle_isUnitary _ _).comp (ih (Nat.le_of_succ_le hn)))

/-- `runBlockOp H L U` is unitary whenever every block transition `U k` is unitary. -/
theorem runBlockOp_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (hU : ∀ k, IsUnitary (U k)) :
    IsUnitary (runBlockOp H L U) :=
  runBlockOpAux_isUnitary H L U hU L.length (le_refl L.length)

/-- Unnormalized post-measurement quantum state of `A` immediately after quantum block `r`
(`r ≤ qD`), conditioned on the classical query history `qs : Fin r → Q` answered by `O_dec`. -/
def branchStateAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    (r : ℕ) → (hr : r ≤ qD) → (Fin r → Q) → QState (MultiReg dom outBits W)
  | 0, _, _ =>
      runBlockOp H (A.sched ⟨0, Nat.zero_lt_succ qD⟩)
        (A.blockUnitaries ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0)
        A.initState
  | r + 1, hr, qs =>
      let prev := branchStateAux A H O_dec r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)
      let proj := coordProj {s : MultiReg dom outBits W | A.queryExtract ⟨r, hr⟩ s = qs (Fin.last r)} prev
      let τ := realizeTranscript hr O_dec qs
      runBlockOp H (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
        (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ τ)
        proj

/-- Final unnormalized branch state of `A` after all `qD` classical rounds and block `qD`,
indexed by the complete classical query history `qs : Fin qD → Q`. -/
def runInteractiveQAlg {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    (qs : Fin qD → Q) : QState (MultiReg dom outBits W) :=
  branchStateAux A H O_dec qD (le_refl qD) qs

/-- Conservation of total probability mass across all classical query histories after `r` rounds:
`∑ qs : Fin r → Q, ‖branchStateAux A H O_dec r hr qs‖ ^ 2 = 1`. -/
theorem sum_norm_sq_branchStateAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      ∑ qs : Fin r → Q, ‖branchStateAux A H O_dec r hr qs‖ ^ 2 = 1 := by
  intro r
  induction r with
  | zero =>
    intro hr
    have huniq : (Finset.univ : Finset (Fin 0 → Q)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext k; exact Fin.elim0 k
    rw [huniq, Finset.sum_singleton]
    have hU := runBlockOp_isUnitary H (A.sched ⟨0, Nat.zero_lt_succ qD⟩)
      (A.blockUnitaries ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) (A.blockUnitaries_unitary _ _)
    exact (hU.norm_sq_eq A.initState).trans (by rw [A.initState_norm, one_pow])
  | succ r ih =>
    intro hr
    have heq := Fintype.sum_equiv (finSuccEquiv Q r)
      (fun qs : Fin (r + 1) → Q => ‖branchStateAux A H O_dec (r + 1) hr qs‖ ^ 2)
      (fun p : (Fin r → Q) × Q =>
        ‖branchStateAux A H O_dec (r + 1) hr (snocFin p.1 p.2)‖ ^ 2)
      (fun qs => by
        have hsnoc : snocFin (fun k : Fin r => qs k.castSucc) (qs (Fin.last r)) = qs :=
          (finSuccEquiv Q r).left_inv qs
        simp only [finSuccEquiv, Equiv.coe_fn_mk, hsnoc])
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ qsPrev : Fin r → Q,
        ∑ qLast : Q, ‖branchStateAux A H O_dec (r + 1) hr (snocFin qsPrev qLast)‖ ^ 2 =
          ‖branchStateAux A H O_dec r (Nat.le_of_succ_le hr) qsPrev‖ ^ 2 := by
      intro qsPrev
      have hterm : ∀ qLast : Q,
          ‖branchStateAux A H O_dec (r + 1) hr (snocFin qsPrev qLast)‖ ^ 2 =
            ‖coordProj {s : MultiReg dom outBits W | A.queryExtract ⟨r, hr⟩ s = qLast}
              (branchStateAux A H O_dec r (Nat.le_of_succ_le hr) qsPrev)‖ ^ 2 := by
        intro qLast
        dsimp only [branchStateAux]
        rw [(runBlockOp_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq]
        have hprev : (fun k : Fin r => snocFin qsPrev qLast k.castSucc) = qsPrev := by
          funext k; simp
        rw [hprev, snocFin_last]
      simp_rw [hterm]
      exact sum_norm_sq_coordProj_fiber (A.queryExtract ⟨r, hr⟩) _
    simp_rw [hinner]
    exact ih (Nat.le_of_succ_le hr)

/-- Total acceptance probability of interactive adversary `A` against multi-oracle tables `H` and
classical decryption oracle `O_dec`, summed over all classical query transcripts. -/
noncomputable def interactiveProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) : ℝ :=
  ∑ qs : Fin qD → Q,
    measProb (A.outProj (realizeTranscript (le_refl qD) O_dec qs))
      (runInteractiveQAlg A H O_dec qs)

/-- `interactiveProb` is always nonnegative. -/
theorem interactiveProb_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    0 ≤ interactiveProb A H O_dec :=
  Finset.sum_nonneg fun _ _ => measProb_nonneg _ _

/-- `interactiveProb` never exceeds `1`. -/
theorem interactiveProb_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    interactiveProb A H O_dec ≤ 1 := by
  calc
    interactiveProb A H O_dec
        ≤ ∑ qs : Fin qD → Q, ‖runInteractiveQAlg A H O_dec qs‖ ^ 2 :=
          Finset.sum_le_sum fun qs _ => (A.outProj_isProj _).norm_sq_le _
    _ = 1 := sum_norm_sq_branchStateAux A H O_dec qD (le_refl qD)

/-! ## Deferred-measurement purification and exact unitary folding -/

/-- Enlarged Hilbert-space basis for deferred-measurement purification: the adversary's multi-oracle
registers paired with a `qD`-slot classical query record register `Fin qD → Option Q`. -/
abbrev PurifiedReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD : ℕ) :=
  MultiReg dom outBits W × (Fin qD → Option Q)

/-- Lift a linear operator `U` on `QState S` to act on the left factor of `QState (S × R)`. -/
def liftLeft {S R : Type*} (U : QState S →ₗ[ℂ] QState S) :
    QState (S × R) →ₗ[ℂ] QState (S × R) where
  toFun ψ := WithLp.toLp 2 fun p => U (WithLp.toLp 2 fun s => ψ (s, p.2)) p.1
  map_add' ψ φ := by
    ext ⟨s, r⟩
    change U (WithLp.toLp 2 fun s' => ψ (s', r) + φ (s', r)) s =
      U (WithLp.toLp 2 fun s' => ψ (s', r)) s + U (WithLp.toLp 2 fun s' => φ (s', r)) s
    have hadd : (WithLp.toLp 2 fun s' => ψ (s', r) + φ (s', r)) =
        (WithLp.toLp 2 fun s' => ψ (s', r)) + (WithLp.toLp 2 fun s' => φ (s', r)) := rfl
    rw [hadd, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨s, r⟩
    change U (WithLp.toLp 2 fun s' => c * ψ (s', r)) s =
      c * U (WithLp.toLp 2 fun s' => ψ (s', r)) s
    have hsmul : (WithLp.toLp 2 fun s' => c * ψ (s', r)) =
        c • (WithLp.toLp 2 fun s' => ψ (s', r)) := rfl
    rw [hsmul, map_smul]; rfl

/-- Coordinatewise formula for `liftLeft U`. -/
theorem liftLeft_apply {S R : Type*} (U : QState S →ₗ[ℂ] QState S) (ψ : QState (S × R))
    (s : S) (r : R) :
    liftLeft U ψ (s, r) = U (WithLp.toLp 2 fun s' => ψ (s', r)) s := rfl

/-- Lifting a unitary operator to `S × R` preserves unitarity. -/
theorem liftLeft_isUnitary {S R : Type*} [Fintype S] [Fintype R]
    {U : QState S →ₗ[ℂ] QState S} (hU : IsUnitary U) :
    IsUnitary (liftLeft (R := R) U) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  simpa [QState.inner_eq_sum, liftLeft_apply] using
    hU (WithLp.toLp 2 fun s => ψ (s, r)) (WithLp.toLp 2 fun s => φ (s, r))

/-- Block-diagonal controlled operator on `QState (S × R)` applying `U r` on each fiber `r : R`. -/
def ctrlFiberOp {S R : Type*} (U : R → (QState S →ₗ[ℂ] QState S)) :
    QState (S × R) →ₗ[ℂ] QState (S × R) where
  toFun ψ := WithLp.toLp 2 fun p => U p.2 (WithLp.toLp 2 fun s => ψ (s, p.2)) p.1
  map_add' ψ φ := by
    ext ⟨s, r⟩
    change U r (WithLp.toLp 2 fun s' => ψ (s', r) + φ (s', r)) s =
      U r (WithLp.toLp 2 fun s' => ψ (s', r)) s + U r (WithLp.toLp 2 fun s' => φ (s', r)) s
    have hadd : (WithLp.toLp 2 fun s' => ψ (s', r) + φ (s', r)) =
        (WithLp.toLp 2 fun s' => ψ (s', r)) + (WithLp.toLp 2 fun s' => φ (s', r)) := rfl
    rw [hadd, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨s, r⟩
    change U r (WithLp.toLp 2 fun s' => c * ψ (s', r)) s =
      c * U r (WithLp.toLp 2 fun s' => ψ (s', r)) s
    have hsmul : (WithLp.toLp 2 fun s' => c * ψ (s', r)) =
        c • (WithLp.toLp 2 fun s' => ψ (s', r)) := rfl
    rw [hsmul, map_smul]; rfl

/-- Coordinatewise formula for `ctrlFiberOp U`. -/
theorem ctrlFiberOp_apply {S R : Type*} (U : R → (QState S →ₗ[ℂ] QState S))
    (ψ : QState (S × R)) (s : S) (r : R) :
    ctrlFiberOp U ψ (s, r) = U r (WithLp.toLp 2 fun s' => ψ (s', r)) s := rfl

/-- `ctrlFiberOp U` is unitary when every fiber operator `U r` is unitary. -/
theorem ctrlFiberOp_isUnitary {S R : Type*} [Fintype S] [Fintype R]
    {U : R → (QState S →ₗ[ℂ] QState S)} (hU : ∀ r, IsUnitary (U r)) :
    IsUnitary (ctrlFiberOp U) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  simpa [QState.inner_eq_sum, ctrlFiberOp_apply] using
    hU r (WithLp.toLp 2 fun s => ψ (s, r)) (WithLp.toLp 2 fun s => φ (s, r))

/-- `ctrlFiberOp P` is an orthogonal projector when every fiber operator `P r` is an orthogonal
projector. -/
theorem ctrlFiberOp_isProj {S R : Type*} [Fintype S] [Fintype R]
    {P : R → (QState S →ₗ[ℂ] QState S)} (hP : ∀ r, IsProj (P r)) :
    IsProj (ctrlFiberOp P) := by
  refine ⟨?_, ?_⟩
  · ext ψ ⟨s, r⟩
    change P r (WithLp.toLp 2 fun s' => P r (WithLp.toLp 2 fun s'' => ψ (s'', r)) s') s =
      P r (WithLp.toLp 2 fun s'' => ψ (s'', r)) s
    have heq : (WithLp.toLp 2 fun s' => P r (WithLp.toLp 2 fun s'' => ψ (s'', r)) s') =
        P r (WithLp.toLp 2 fun s'' => ψ (s'', r)) := rfl
    rw [heq, (hP r).idem]
  · intro ψ φ
    simp only [QState.inner_eq_sum]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [QState.inner_eq_sum, ctrlFiberOp_apply] using
      (hP r).selfAdjoint (WithLp.toLp 2 fun s => ψ (s, r)) (WithLp.toLp 2 fun s => φ (s, r))

/-- Involutive unitary gate recording the classical query `extract s` into slot `r : Fin qD` of
the deferred-measurement record register `Fin qD → Option Q` by swapping `none ↔ some (extract s)`. -/
def recordQueryUnitary {S Q : Type*} [DecidableEq Q] {qD : ℕ}
    (extract : S → Q) (r : Fin qD) :
    QState (S × (Fin qD → Option Q)) →ₗ[ℂ] QState (S × (Fin qD → Option Q)) where
  toFun ψ := WithLp.toLp 2 fun p =>
    ψ (p.1, Function.update p.2 r (swapVal none (some (extract p.1)) (p.2 r)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise formula for `recordQueryUnitary`. -/
@[simp] theorem recordQueryUnitary_apply {S Q : Type*} [DecidableEq Q] {qD : ℕ}
    (extract : S → Q) (r : Fin qD) (ψ : QState (S × (Fin qD → Option Q)))
    (s : S) (rec : Fin qD → Option Q) :
    recordQueryUnitary extract r ψ (s, rec) =
      ψ (s, Function.update rec r (swapVal none (some (extract s)) (rec r))) := rfl

/-- `recordQueryUnitary` is unitary because `swapVal none (some (extract s))` permutes slot `r`
for every fixed `s`. -/
theorem recordQueryUnitary_isUnitary {S Q : Type*} [Fintype S] [Fintype Q] [DecidableEq Q]
    {qD : ℕ} (extract : S → Q) (r : Fin qD) :
    IsUnitary (recordQueryUnitary extract r) := by
  intro ψ φ
  let e : S × (Fin qD → Option Q) ≃ S × (Fin qD → Option Q) :=
    { toFun := fun p => (p.1, Function.update p.2 r (swapVal none (some (extract p.1)) (p.2 r)))
      invFun := fun p => (p.1, Function.update p.2 r (swapVal none (some (extract p.1)) (p.2 r)))
      left_inv := fun ⟨s, rec⟩ => by
        simp [Function.update_self, Function.update_idem, swapVal_involutive]
      right_inv := fun ⟨s, rec⟩ => by
        simp [Function.update_self, Function.update_idem, swapVal_involutive] }
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e
    (fun p => starRingEnd ℂ (recordQueryUnitary extract r ψ p) * recordQueryUnitary extract r φ p)
    (fun p => starRingEnd ℂ (ψ p) * φ p)
    (fun _ => rfl)

/-- Record register holding `some (qs k)` in slots `k < r` and `none` in slots `k ≥ r`. -/
def partialRecord {Q : Type*} {qD r : ℕ} (qs : Fin r → Q) : Fin qD → Option Q :=
  fun j => if h : j.val < r then some (qs ⟨j.val, h⟩) else none

/-- Read out the first `r` slots of a record register when all `k < r` are populated (`some`). -/
def readPrefix? {Q : Type*} {qD r : ℕ} (hr : r ≤ qD) (rec : Fin qD → Option Q) :
    Option (Fin r → Q) :=
  if h : ∀ k : Fin r, (rec ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome then
    some (fun k => Option.get _ (h k))
  else
    none

/-- Reading the `r`-prefix of `partialRecord qs` succeeds and recovers `qs`. -/
@[simp] theorem readPrefix_partialRecord {Q : Type*} {qD r : ℕ} (hr : r ≤ qD) (qs : Fin r → Q) :
    readPrefix? hr (partialRecord (qD := qD) qs) = some qs := by
  have hsome : ∀ k : Fin r, (partialRecord (qD := qD) qs ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome := by
    intro k; simp [partialRecord, k.isLt]
  unfold readPrefix?
  rw [dite_eq_left hsome]
  congr 1
  funext k
  simp [partialRecord, k.isLt]

/-- Purified initial state `A.initState ⊗ |fun _ => none⟩` on `PurifiedReg`. -/
def purifiedInit {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) :
    QState (PurifiedReg dom outBits W Q qD) :=
  WithLp.toLp 2 fun p => if p.2 = (fun _ => none) then A.initState p.1 else 0

/-- `purifiedInit A` has unit norm. -/
theorem norm_purifiedInit {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) :
    ‖purifiedInit A‖ = 1 := by
  have hsq : ‖purifiedInit A‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (fun _ : Fin qD => (none : Option Q))]
    · simp only [purifiedInit, ↓reduceIte]
      rw [← QState.norm_sq_eq, A.initState_norm, one_pow]
    · intro rec _ hne
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [purifiedInit, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hnn : 0 ≤ ‖purifiedInit A‖ := norm_nonneg _
  nlinarith

/-- Classically-controlled unitary for transition `k` of block `r`, conditioned on the first `r`
slots of the deferred-measurement record register and classical oracle `O_dec`. -/
def ctrlBlockUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (O_dec : Fin qD → Q → Resp) (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD) :=
  ctrlFiberOp fun rec =>
    match readPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => LinearMap.id
    | some qs => A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs) k

/-- Every `ctrlBlockUnitary` is unitary. -/
theorem ctrlBlockUnitary_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (O_dec : Fin qD → Q → Resp) (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    IsUnitary (ctrlBlockUnitary A O_dec r k) := by
  refine ctrlFiberOp_isUnitary fun rec => ?_
  cases readPrefix? (Nat.le_of_lt_succ r.isLt) rec with
  | none => exact IsUnitary.id
  | some qs => exact A.blockUnitaries_unitary r _ k

/-- Deferred-measurement final output projector on `PurifiedReg`: applies `A.outProj τ` on each
fully-populated classical query record `rec = fun r => some (qs r)` and `0` on incomplete records. -/
def purifiedOutProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) (O_dec : Fin qD → Q → Resp) :
    QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD) :=
  ctrlFiberOp fun rec =>
    match readPrefix? (le_refl qD) rec with
    | none => 0
    | some qs => A.outProj (realizeTranscript (le_refl qD) O_dec qs)

/-- `purifiedOutProj A O_dec` is an orthogonal projector. -/
theorem purifiedOutProj_isProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) (O_dec : Fin qD → Q → Resp) :
    IsProj (purifiedOutProj A O_dec) := by
  refine ctrlFiberOp_isProj fun rec => ?_
  cases readPrefix? (le_refl qD) rec with
  | none => exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩
  | some qs => exact A.outProj_isProj _

/-- Auxiliary recursion building the purified linear evolution operator of block `r` against `H`. -/
def purifiedBlockOpAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length →
      (QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD))
  | 0, _ => ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, hn =>
      let j := (A.sched r)[n]
      (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
        ((liftLeft (multiXorOracle j (H j))).comp
          (purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn)))

/-- Purified unitary evolution operator of quantum block `r` on `PurifiedReg`. -/
def purifiedBlockOp {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) (r : Fin (qD + 1)) :
    QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD) :=
  purifiedBlockOpAux A H O_dec r (A.sched r).length (le_refl _)

/-- On any fixed record `rec` with populated `r`-prefix `qs`, `purifiedBlockOp` acts fiberwise
identically to `runBlockOp`. -/
theorem purifiedBlockOpAux_apply_partial {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) (rec : Fin qD → Option Q) (qs : Fin r.val → Q)
    (hread : readPrefix? (Nat.le_of_lt_succ r.isLt) rec = some qs)
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (s : MultiReg dom outBits W),
      purifiedBlockOpAux A H O_dec r n hn ψ (s, rec) =
        runBlockOpAux H (A.sched r)
          (A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs)) n hn
          (WithLp.toLp 2 fun s' => ψ (s', rec)) s := by
  intro n
  induction n with
  | zero =>
    intro _ s
    simp [purifiedBlockOpAux, runBlockOpAux, ctrlBlockUnitary, ctrlFiberOp_apply, hread]
  | succ n ih =>
    intro hn s
    simp only [purifiedBlockOpAux, runBlockOpAux, LinearMap.comp_apply, ctrlBlockUnitary,
      ctrlFiberOp_apply, hread]
    refine congrArg (fun v : QState (MultiReg dom outBits W) =>
        A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs)
          ⟨n + 1, Nat.lt_succ_of_le hn⟩ v s) ?_
    ext s'
    change liftLeft (multiXorOracle ((A.sched r)[n]) (H ((A.sched r)[n])))
        (purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn) ψ) (s', rec) =
      multiXorOracle ((A.sched r)[n]) (H ((A.sched r)[n]))
        (runBlockOpAux H (A.sched r)
          (A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs))
          n (Nat.le_of_succ_le hn) (WithLp.toLp 2 fun s'' => ψ (s'', rec))) s'
    rw [liftLeft_apply]
    refine congrArg (fun v : QState (MultiReg dom outBits W) =>
        multiXorOracle ((A.sched r)[n]) (H ((A.sched r)[n])) v s') ?_
    ext s''
    exact ih (Nat.le_of_succ_le hn) s''

/-- `purifiedBlockOpAux` preserves zero fibers: if `ψ (·, rec) = 0` for a record `rec`, then
`purifiedBlockOpAux ... ψ (s, rec) = 0` for all `s`. -/
theorem purifiedBlockOpAux_apply_zero_fiber {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) (rec : Fin qD → Option Q)
    (ψ : QState (PurifiedReg dom outBits W Q qD))
    (hzero : ∀ s, ψ (s, rec) = 0) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (s : MultiReg dom outBits W),
      purifiedBlockOpAux A H O_dec r n hn ψ (s, rec) = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ s
    have hv : (WithLp.toLp 2 fun s' => ψ (s', rec)) = 0 := by ext s'; exact hzero s'
    simp only [purifiedBlockOpAux, ctrlBlockUnitary, ctrlFiberOp_apply, hv, map_zero]
    rfl
  | succ n ih =>
    intro hn s
    have hv1 : (WithLp.toLp 2 fun s' =>
        purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn) ψ (s', rec)) = 0 := by
      ext s'; exact ih (Nat.le_of_succ_le hn) s'
    have hv2 : (WithLp.toLp 2 fun s' =>
        liftLeft (multiXorOracle ((A.sched r)[n]) (H ((A.sched r)[n])))
          (purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn) ψ) (s', rec)) = 0 := by
      ext s'
      rw [liftLeft_apply, hv1, map_zero]
    simp only [purifiedBlockOpAux, LinearMap.comp_apply, ctrlBlockUnitary, ctrlFiberOp_apply, hv2,
      map_zero]
    rfl

/-- Purified state of `A` immediately after quantum block `r` (`r ≤ qD`) in the deferred-measurement
circuit. -/
def purifiedStateAt {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    (r : ℕ) → r ≤ qD → QState (PurifiedReg dom outBits W Q qD)
  | 0, _ =>
      purifiedBlockOp A H O_dec ⟨0, Nat.zero_lt_succ qD⟩ (purifiedInit A)
  | r + 1, hr =>
      purifiedBlockOp A H O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩
        (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩
          (purifiedStateAt A H O_dec r (Nat.le_of_succ_le hr)))

/-- Final purified state of `A` after all `qD` classical rounds and block `qD`. -/
def purifiedFinalState {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    QState (PurifiedReg dom outBits W Q qD) :=
  purifiedStateAt A H O_dec qD (le_refl qD)

/-- **Deferred-measurement fiber correspondence.** After `r` classical rounds, `purifiedStateAt`
is supported exclusively on partial records `partialRecord qs` (`qs : Fin r → Q`), where its
amplitude equals `branchStateAux A H O_dec r hr qs` identically. -/
theorem purifiedStateAt_eq_branchState {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      (∀ (qs : Fin r → Q) (s : MultiReg dom outBits W),
        purifiedStateAt A H O_dec r hr (s, partialRecord qs) =
          branchStateAux A H O_dec r hr qs s) ∧
      (∀ (rec : Fin qD → Option Q),
        (¬ ∃ qs : Fin r → Q, rec = partialRecord qs) →
        ∀ s : MultiReg dom outBits W, purifiedStateAt A H O_dec r hr (s, rec) = 0) := by
  intro r
  induction r with
  | zero =>
    intro hr
    have hnone : ∀ qs : Fin 0 → Q, partialRecord (qD := qD) qs = fun _ => none := by
      intro qs; funext j; simp [partialRecord]
    constructor
    · intro qs s
      have hrec : partialRecord (qD := qD) qs = fun _ => none := hnone qs
      have hread : readPrefix? (Nat.zero_le qD) (partialRecord (qD := qD) qs) = some qs :=
        readPrefix_partialRecord (Nat.zero_le qD) qs
      have hqs0 : qs = Fin.elim0 := by funext k; exact Fin.elim0 k
      subst hqs0
      dsimp only [purifiedStateAt, purifiedBlockOp, branchStateAux, runBlockOp]
      rw [purifiedBlockOpAux_apply_partial A H O_dec ⟨0, Nat.zero_lt_succ qD⟩
        (partialRecord Fin.elim0) Fin.elim0 hread (purifiedInit A)]
      have hinit : (WithLp.toLp 2 fun s' => purifiedInit A (s', partialRecord Fin.elim0)) =
          A.initState := by
        ext s'
        simp [purifiedInit, hrec]
      have hτ : realizeTranscript (Nat.zero_le qD) O_dec (Fin.elim0 : Fin 0 → Q) = Fin.elim0 := by
        funext k; exact Fin.elim0 k
      rw [hinit, hτ]
    · intro rec hnot s
      have hne : rec ≠ fun _ => none := by
        intro h; exact hnot ⟨Fin.elim0, by rw [h, hnone]⟩
      dsimp only [purifiedStateAt, purifiedBlockOp]
      exact purifiedBlockOpAux_apply_zero_fiber A H O_dec ⟨0, Nat.zero_lt_succ qD⟩ rec
        (purifiedInit A) (fun s' => by simp [purifiedInit, hne]) _ _ s
  | succ r ih =>
    intro hr
    obtain ⟨ih_eq, ih_zero⟩ := ih (Nat.le_of_succ_le hr)
    -- Helper: how `recordQueryUnitary` transforms `partialRecord (snocFin qsPrev qLast)`.
    have hupd_eq : ∀ (qsPrev : Fin r → Q) (qLast : Q) (s : MultiReg dom outBits W),
        recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩
          (purifiedStateAt A H O_dec r (Nat.le_of_succ_le hr))
          (s, partialRecord (snocFin qsPrev qLast)) =
        coordProj {s' : MultiReg dom outBits W | A.queryExtract ⟨r, hr⟩ s' = qLast}
          (branchStateAux A H O_dec r (Nat.le_of_succ_le hr) qsPrev) s := by
      intro qsPrev qLast s
      rw [recordQueryUnitary_apply]
      have hslot : partialRecord (qD := qD) (snocFin qsPrev qLast) ⟨r, hr⟩ = some qLast := by
        simp [partialRecord, snocFin]
      rw [hslot]
      by_cases hq : A.queryExtract ⟨r, hr⟩ s = qLast
      · rw [hq, swapVal_right]
        have hrec_prev :
            Function.update (partialRecord (qD := qD) (snocFin qsPrev qLast)) ⟨r, hr⟩ none =
              partialRecord qsPrev := by
          funext j
          by_cases hj : j = ⟨r, hr⟩
          · subst hj; simp [partialRecord]
          · rw [Function.update_of_ne hj]
            have hne : j.val ≠ r := fun heq => hj (Fin.ext heq)
            by_cases hlt : j.val < r
            · have hlt' : j.val < r + 1 := Nat.lt_succ_of_lt hlt
              simp [partialRecord, hlt, hlt', snocFin]
            · have hge : ¬ j.val < r + 1 := by omega
              simp [partialRecord, hlt, hge]
        rw [hrec_prev, ih_eq qsPrev s]
        simp [coordProj_apply, hq]
      · have hswap : swapVal none (some (A.queryExtract ⟨r, hr⟩ s)) (some qLast) = some qLast := by
          unfold swapVal
          have h1 : (some qLast : Option Q) ≠ none := by simp
          have h2 : (some qLast : Option Q) ≠ some (A.queryExtract ⟨r, hr⟩ s) :=
            fun h => hq (Option.some.inj h).symm
          simp [h1, h2]
        rw [hswap]
        simp only [coordProj_apply, Set.mem_ofPred_eq, hq, ↓reduceIte]
        refine ih_zero _ ?_ s
        rintro ⟨qs', hqs'⟩
        have hval := congrFun hqs' ⟨r, hr⟩
        simp [partialRecord] at hval
    constructor
    · intro qs s
      let qsPrev : Fin r → Q := fun k => qs k.castSucc
      let qLast : Q := qs (Fin.last r)
      have hqs_eq : qs = snocFin qsPrev qLast := ((finSuccEquiv Q r).left_inv qs).symm
      have hread : readPrefix? hr (partialRecord (qD := qD) qs) = some qs :=
        readPrefix_partialRecord hr qs
      dsimp only [purifiedStateAt, purifiedBlockOp, branchStateAux, runBlockOp]
      rw [purifiedBlockOpAux_apply_partial A H O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩
        (partialRecord qs) qs hread]
      refine congrArg (fun v : QState (MultiReg dom outBits W) =>
          runBlockOpAux H (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
            (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
            _ _ v s) ?_
      ext s'
      conv_lhs => rw [hqs_eq]
      exact hupd_eq qsPrev qLast s'
    · intro rec hnot s
      dsimp only [purifiedStateAt, purifiedBlockOp]
      refine purifiedBlockOpAux_apply_zero_fiber A H O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩ rec
        _ (fun s' => ?_) _ _ s
      rw [recordQueryUnitary_apply]
      refine ih_zero _ ?_ s'
      rintro ⟨qsPrev, hprev⟩
      -- If updating slot `r` produced `partialRecord qsPrev`, then `rec` agrees with
      -- `partialRecord qsPrev` off `r`, and slot `r` must be `some (A.queryExtract r s')`.
      have hslot_none :
          swapVal none (some (A.queryExtract ⟨r, hr⟩ s')) (rec ⟨r, hr⟩) = none := by
        have h := congrFun hprev ⟨r, hr⟩
        simpa [partialRecord] using h
      have hrec_r : rec ⟨r, hr⟩ = some (A.queryExtract ⟨r, hr⟩ s') := by
        have := congrArg (swapVal none (some (A.queryExtract ⟨r, hr⟩ s'))) hslot_none
        rwa [swapVal_involutive, swapVal_left] at this
      apply hnot
      refine ⟨snocFin qsPrev (A.queryExtract ⟨r, hr⟩ s'), ?_⟩
      funext j
      by_cases hj : j = ⟨r, hr⟩
      · subst hj
        simp [partialRecord, snocFin, hrec_r]
      · have hne : j.val ≠ r := fun heq => hj (Fin.ext heq)
        have h1 : rec j = partialRecord (qD := qD) qsPrev j := by
          have h := congrFun hprev j
          rwa [Function.update_of_ne hj] at h
        rw [h1]
        by_cases hlt : j.val < r
        · have hlt' : j.val < r + 1 := Nat.lt_succ_of_lt hlt
          simp [partialRecord, hlt, hlt', snocFin]
        · have hge : ¬ j.val < r + 1 := by omega
          simp [partialRecord, hlt, hge]

/-- **Deferred-measurement exact probability equivalence.** Measuring `purifiedOutProj A O_dec` on
`purifiedFinalState A H O_dec` yields `interactiveProb A H O_dec` identically. -/
theorem measProb_purified_eq_interactiveProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    measProb (purifiedOutProj A O_dec) (purifiedFinalState A H O_dec) =
      interactiveProb A H O_dec := by
  obtain ⟨h_eq, h_zero⟩ := purifiedStateAt_eq_branchState A H O_dec qD (le_refl qD)
  unfold measProb interactiveProb purifiedFinalState
  rw [QState.norm_sq_eq, Fintype.sum_prod_type_right]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun rec : Fin qD → Option Q => ∃ qs : Fin qD → Q, rec = partialRecord qs)]
  have hrest0 :
      ∑ rec ∈ Finset.univ.filter (fun rec : Fin qD → Option Q =>
          ¬ ∃ qs : Fin qD → Q, rec = partialRecord qs),
        ∑ s : MultiReg dom outBits W,
          ‖purifiedOutProj A O_dec (purifiedStateAt A H O_dec qD (le_refl qD)) (s, rec)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => ?_
    have hnot := (Finset.mem_filter.mp hrec).2
    have hfib : (WithLp.toLp 2 fun s' =>
        purifiedStateAt A H O_dec qD (le_refl qD) (s', rec)) = 0 := by
      ext s'; exact h_zero rec hnot s'
    simp only [purifiedOutProj, ctrlFiberOp_apply, hfib, map_zero]
    simp
  rw [hrest0, add_zero]
  symm
  refine Finset.sum_bij (fun qs _ => partialRecord (qD := qD) qs)
    (fun qs _ => by simp)
    (fun qs₁ _ qs₂ _ heq => by
      funext k
      have hk := congrFun heq k
      simp [partialRecord, k.isLt] at hk
      exact hk)
    (fun rec hrec => by
      rcases (Finset.mem_filter.mp hrec).2 with ⟨qs, rfl⟩
      exact ⟨qs, Finset.mem_univ _, rfl⟩)
    (fun qs _ => ?_)
  dsimp only [measProb, runInteractiveQAlg]
  rw [QState.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hread : readPrefix? (le_refl qD) (partialRecord (qD := qD) qs) = some qs :=
    readPrefix_partialRecord (le_refl qD) qs
  simp only [purifiedOutProj, ctrlFiberOp_apply, hread]
  have hfib : (WithLp.toLp 2 fun s' =>
      purifiedStateAt A H O_dec qD (le_refl qD) (s', partialRecord qs)) =
    branchStateAux A H O_dec qD (le_refl qD) qs := by
    ext s'; exact h_eq qs s'
  rw [hfib]

/-! ## Generic flat-circuit unitary folding into `QAlg` -/

/-- One step in a flat quantum circuit over basis `P`: either a fixed linear operator `fixedU`
(independent of the target oracle) or a call `targetOracle` to the target oracle. -/
inductive FlatStep (P : Type*) where
  /-- Fixed transition operator (adversary unitary, record gate, or non-target oracle). -/
  | fixedU (U : QState P →ₗ[ℂ] QState P)
  /-- Invocation of the target oracle operator. -/
  | targetOracle

/-- Number of `targetOracle` calls in a flat circuit. -/
def countTarget {P : Type*} : List (FlatStep P) → ℕ
  | [] => 0
  | .fixedU _ :: rest => countTarget rest
  | .targetOracle :: rest => countTarget rest + 1

/-- `countTarget` distributes over list concatenation. -/
@[simp] theorem countTarget_append {P : Type*} (l₁ l₂ : List (FlatStep P)) :
    countTarget (l₁ ++ l₂) = countTarget l₁ + countTarget l₂ := by
  induction l₁ with
  | nil => simp [countTarget]
  | cons s rest ih =>
    cases s with
    | fixedU _ => simp [countTarget, ih]
    | targetOracle => simp [countTarget, ih]; omega

/-- Sequential execution of a flat circuit against target oracle operator `O` (head step runs
first). -/
def runFlat {P : Type*} : List (FlatStep P) → (QState P →ₗ[ℂ] QState P) →
    (QState P →ₗ[ℂ] QState P)
  | [], _ => LinearMap.id
  | .fixedU U :: rest, O => (runFlat rest O).comp U
  | .targetOracle :: rest, O => (runFlat rest O).comp O

/-- Executing concatenated flat circuits composes their operators right-to-left. -/
@[simp] theorem runFlat_append {P : Type*} (l₁ l₂ : List (FlatStep P))
    (O : QState P →ₗ[ℂ] QState P) :
    runFlat (l₁ ++ l₂) O = (runFlat l₂ O).comp (runFlat l₁ O) := by
  induction l₁ with
  | nil => simp [runFlat]
  | cons s rest ih =>
    cases s with
    | fixedU U => simp [runFlat, ih, LinearMap.comp_assoc]
    | targetOracle => simp [runFlat, ih, LinearMap.comp_assoc]

/-- Fold all adjacent `fixedU` transitions in a flat circuit into `countTarget steps + 1`
transition operators suitable for `Xiphos.QROM.QAlg.step`. -/
def foldUnitaries {P : Type*} :
    (steps : List (FlatStep P)) → Fin (countTarget steps + 1) → (QState P →ₗ[ℂ] QState P)
  | [], _ => LinearMap.id
  | .fixedU U :: rest, k =>
      Fin.cases ((foldUnitaries rest 0).comp U) (fun k' => foldUnitaries rest k'.succ) k
  | .targetOracle :: rest, k =>
      Fin.cases LinearMap.id (fun k' => foldUnitaries rest k') k

/-- Folding preserves unitarity: if every `fixedU U` in `steps` is unitary, then every folded
step `foldUnitaries steps k` is unitary. -/
theorem foldUnitaries_isUnitary {P : Type*} [Fintype P] :
    ∀ (steps : List (FlatStep P)),
      (∀ U, FlatStep.fixedU U ∈ steps → IsUnitary U) →
      ∀ k : Fin (countTarget steps + 1), IsUnitary (foldUnitaries steps k)
  | [], _, _ => IsUnitary.id
  | .fixedU U :: rest, hU, k => by
    have hU0 : IsUnitary U := hU U List.mem_cons_self
    have hrest := foldUnitaries_isUnitary rest fun V hV => hU V (List.mem_cons_of_mem _ hV)
    refine Fin.cases ?_ ?_ k
    · exact (hrest 0).comp hU0
    · intro k'; exact hrest k'.succ
  | .targetOracle :: rest, hU, k => by
    have hrest := foldUnitaries_isUnitary rest fun V hV => hU V (List.mem_cons_of_mem _ hV)
    refine Fin.cases IsUnitary.id (fun k' => hrest k') k

/-- Generic step-by-step evaluation matching `stateBeforeQueryWithAux` for arbitrary state space
`P` and arbitrary initial state `ψ`. -/
def runSeqAux {P : Type*} {q : ℕ} (V : Fin (q + 1) → (QState P →ₗ[ℂ] QState P))
    (O : QState P →ₗ[ℂ] QState P) : (n : ℕ) → n ≤ q → QState P → QState P
  | 0, _, ψ => V ⟨0, Nat.zero_lt_succ q⟩ ψ
  | n + 1, hn, ψ => V ⟨n + 1, Nat.lt_succ_of_le hn⟩ (O (runSeqAux V O n (Nat.le_of_succ_le hn) ψ))

/-- Absorbing a pre-composition `U` into `V 0` shifts the initial state to `U ψ`. -/
private theorem runSeqAux_precomp {P : Type*} {q : ℕ}
    (V : Fin (q + 1) → (QState P →ₗ[ℂ] QState P)) (U O : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    ∀ (n : ℕ) (hn : n ≤ q),
      runSeqAux (Fin.cases ((V 0).comp U) (fun k' => V k'.succ)) O n hn ψ =
        runSeqAux V O n hn (U ψ) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change Fin.cases ((V 0).comp U) (fun k' => V k'.succ) (Fin.succ ⟨n, hn⟩)
        (O (runSeqAux _ O n (Nat.le_of_succ_le hn) ψ)) =
      V ⟨n + 1, Nat.lt_succ_of_le hn⟩ (O (runSeqAux V O n (Nat.le_of_succ_le hn) (U ψ)))
    rw [Fin.cases_succ, ih (Nat.le_of_succ_le hn)]
    rfl

/-- Prepending `LinearMap.id` before `V` evaluates one initial `O` step followed by `V`. -/
private theorem runSeqAux_prepend_id {P : Type*} {q : ℕ}
    (V : Fin (q + 1) → (QState P →ₗ[ℂ] QState P)) (O : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    ∀ (n : ℕ) (hn : n ≤ q),
      runSeqAux (Fin.cases LinearMap.id V) O (n + 1) (Nat.succ_le_succ hn) ψ =
        runSeqAux V O n hn (O ψ) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change Fin.cases (motive := fun _ => QState P →ₗ[ℂ] QState P) LinearMap.id V
        (Fin.succ ⟨n + 1, Nat.succ_le_succ hn⟩)
        (O (runSeqAux _ O (n + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hn)) ψ)) =
      V ⟨n + 1, Nat.lt_succ_of_le hn⟩ (O (runSeqAux V O n (Nat.le_of_succ_le hn) (O ψ)))
    rw [Fin.cases_succ, ih (Nat.le_of_succ_le hn)]

/-- **Exact folding theorem.** Evaluating `foldUnitaries steps` via `runSeqAux` produces the
identical output state to `runFlat steps O ψ`. -/
theorem runSeqAux_foldUnitaries_eq_runFlat {P : Type*} (steps : List (FlatStep P))
    (O : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    runSeqAux (foldUnitaries steps) O (countTarget steps) (le_refl _) ψ = runFlat steps O ψ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | fixedU U =>
      change runSeqAux (Fin.cases ((foldUnitaries rest 0).comp U)
          (fun k' => foldUnitaries rest k'.succ)) O (countTarget rest) (le_refl _) ψ =
        runFlat rest O (U ψ)
      rw [runSeqAux_precomp, ih (U ψ)]
    | targetOracle =>
      change runSeqAux (Fin.cases (LinearMap.id : QState P →ₗ[ℂ] QState P)
          (fun k' => foldUnitaries rest k')) O (countTarget rest + 1) (le_refl _) ψ =
        runFlat rest O (O ψ)
      rw [runSeqAux_prepend_id (foldUnitaries rest) O ψ (countTarget rest) (le_refl _), ih (O ψ)]

/-- `runSeqAux` coincides identically with `stateBeforeQueryWithAux` for any `QAlg`. -/
theorem runSeqAux_eq_stateBeforeQueryWithAux {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    ∀ (n : ℕ) (hn : n ≤ q),
      runSeqAux A.step O n hn A.initState = stateBeforeQueryWithAux A O n hn := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    dsimp only [runSeqAux, stateBeforeQueryWithAux]
    rw [ih (Nat.le_of_succ_le hn)]

/-- `runSeqAux` on conjugated unitaries `conjUnitary e (V k)` equals conjugating `runSeqAux V`
by `equivUnitary e`. -/
theorem runSeqAux_conjUnitary {α β : Type*} (e : α ≃ β) {q : ℕ}
    (V : Fin (q + 1) → (QState α →ₗ[ℂ] QState α)) (O : QState α →ₗ[ℂ] QState α)
    (ψ : QState α) :
    ∀ (n : ℕ) (hn : n ≤ q),
      runSeqAux (fun k => conjUnitary e (V k)) (conjUnitary e O) n hn (equivUnitary e ψ) =
        equivUnitary e (runSeqAux V O n hn ψ) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [runSeqAux, conjUnitary]
  | succ n ih =>
    intro hn
    dsimp only [runSeqAux]
    rw [ih (Nat.le_of_succ_le hn)]
    simp [conjUnitary]

/-! ## Single-oracle projection (`projectToSingleOracle`) -/

/-- Workspace register of the single-oracle `QAlg` obtained by projecting `InteractiveQAlg` onto
oracle `i`: all other oracles' query/answer registers, the adversary workspace `W`, and the
deferred-measurement classical query record register `Fin qD → Option Q`. -/
abbrev ProjWorkspace {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD : ℕ)
    (i : ι) :=
  RestReg dom outBits W i × (Fin qD → Option Q)

/-- Basis equivalence splitting `PurifiedReg` into `(dom i, BitVec (outBits i), ProjWorkspace)`. -/
def splitPurifiedEquiv {ι : Type} [DecidableEq ι] (dom : ι → Type) (outBits : ι → ℕ)
    (W Q : Type) (qD : ℕ) (i : ι) :
    PurifiedReg dom outBits W Q qD ≃
      dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i where
  toFun p :=
    let s := splitRegEquiv dom outBits W i p.1
    (s.1, s.2.1, (s.2.2, p.2))
  invFun t :=
    ((splitRegEquiv dom outBits W i).symm (t.1, t.2.1, t.2.2.1), t.2.2.2)
  left_inv p := by
    rcases p with ⟨regw, rec⟩
    exact Prod.ext ((splitRegEquiv dom outBits W i).left_inv regw) rfl
  right_inv t := by
    rcases t with ⟨x, y, rest, rc⟩
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- Conjugating `liftLeft (multiXorOracle i H_i)` along `splitPurifiedEquiv` yields the exact
single-oracle `bitVecXorOracle H_i`. -/
theorem conjUnitary_splitPurified_multiXorOracle {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W Q : Type} {qD : ℕ}
    (i : ι) (H_i : dom i → BitVec (outBits i)) :
    conjUnitary (splitPurifiedEquiv dom outBits W Q qD i)
      (liftLeft (R := Fin qD → Option Q) (multiXorOracle i H_i)) =
      bitVecXorOracle (Z := ProjWorkspace dom outBits W Q qD i) H_i := by
  ext ψ ⟨x, y, rest, rec⟩
  change liftLeft (multiXorOracle i H_i)
      (equivUnitary (splitPurifiedEquiv dom outBits W Q qD i).symm ψ)
      ((splitRegEquiv dom outBits W i).symm (x, y, rest), rec) =
    ψ (x, y ^^^ H_i x, rest, rec)
  rw [liftLeft_apply]
  have h := congrArg (fun v : QState (dom i × BitVec (outBits i) × RestReg dom outBits W i) =>
      v (x, y, rest))
    (equivUnitary_splitReg_multiXorOracle i H_i
      (WithLp.toLp 2 fun s' =>
        equivUnitary (splitPurifiedEquiv dom outBits W Q qD i).symm ψ (s', rec)))
  simpa [equivUnitary_apply, bitVecXorOracle_apply, splitPurifiedEquiv] using h

/-- Compile a prefix `n ≤ (A.sched r).length` of block `r` into a flat list of `FlatStep`s,
marking calls to `i` as `.targetOracle` and folding all non-`i` oracles `H_rest` as `.fixedU`. -/
def compileBlockToFlatAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length → List (FlatStep (PurifiedReg dom outBits W Q qD))
  | 0, _ => [.fixedU (ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩)]
  | n + 1, hn =>
      let j := (A.sched r)[n]
      let oStep : FlatStep (PurifiedReg dom outBits W Q qD) :=
        if h : j = i then .targetOracle
        else .fixedU (liftLeft (multiXorOracle j (H_rest ⟨j, h⟩)))
      compileBlockToFlatAux A i H_rest O_dec r n (Nat.le_of_succ_le hn) ++
        [oStep, .fixedU (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)]

/-- Compile the entire block `r` into a flat step list. -/
def compileBlockToFlat {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) : List (FlatStep (PurifiedReg dom outBits W Q qD)) :=
  compileBlockToFlatAux A i H_rest O_dec r (A.sched r).length (le_refl _)

/-- Every `.fixedU` emitted by `compileBlockToFlatAux` is unitary. -/
theorem compileBlockToFlatAux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (U : _),
      FlatStep.fixedU U ∈ compileBlockToFlatAux A i H_rest O_dec r n hn → IsUnitary U := by
  intro n
  induction n with
  | zero =>
    intro _ U hU
    simp only [compileBlockToFlatAux, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    subst hU
    exact ctrlBlockUnitary_isUnitary A O_dec r _
  | succ n ih =>
    intro hn U hU
    simp only [compileBlockToFlatAux, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hU
    rcases hU with hpre | ho | hpost
    · exact ih (Nat.le_of_succ_le hn) U hpre
    · by_cases hji : (A.sched r)[n] = i
      · simp [hji] at ho
      · simp only [hji, ↓reduceDIte, FlatStep.fixedU.injEq] at ho
        subst ho
        exact liftLeft_isUnitary (multiXorOracle_isUnitary _ _)
    · simp only [FlatStep.fixedU.injEq] at hpost
      subst hpost
      exact ctrlBlockUnitary_isUnitary A O_dec r _

/-- Executing `compileBlockToFlatAux` against `liftLeft (multiXorOracle i H_i)` equals
`purifiedBlockOpAux` against `mergeTables i H_rest H_i`. -/
theorem runFlat_compileBlockToFlatAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp) (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
      runFlat (compileBlockToFlatAux A i H_rest O_dec r n hn)
          (liftLeft (multiXorOracle i H_i)) =
        purifiedBlockOpAux A (mergeTables i H_rest H_i) O_dec r n hn := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [compileBlockToFlatAux, runFlat, purifiedBlockOpAux]
  | succ n ih =>
    intro hn
    simp only [compileBlockToFlatAux, runFlat_append, ih (Nat.le_of_succ_le hn), purifiedBlockOpAux]
    generalize (A.sched r)[n] = j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceDIte, runFlat, LinearMap.id_comp, LinearMap.comp_assoc, mergeTables_self]
    · simp only [hji, ↓reduceDIte, runFlat, LinearMap.id_comp, LinearMap.comp_assoc,
        mergeTables_ne hji]

/-- Counting `.targetOracle` steps in `compileBlockToFlatAux` equals counting occurrences of `i` in
`(A.sched r).take n`. -/
theorem countTarget_compileBlockToFlatAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
      countTarget (compileBlockToFlatAux A i H_rest O_dec r n hn) =
        ((A.sched r).take n).count i := by
  intro n
  induction n with
  | zero => intro _; simp [compileBlockToFlatAux, countTarget]
  | succ n ih =>
    intro hn
    have htake : (A.sched r).take (n + 1) = (A.sched r).take n ++ [(A.sched r)[n]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn]
      rfl
    rw [htake, List.count_append, List.count_singleton]
    simp only [compileBlockToFlatAux, countTarget_append, ih (Nat.le_of_succ_le hn)]
    by_cases hji : (A.sched r)[n] = i
    · simp [hji, countTarget]
    · simp [hji, countTarget]

/-- Counting `.targetOracle` steps in `compileBlockToFlat` equals `(A.sched r).count i`. -/
theorem countTarget_compileBlockToFlat {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    countTarget (compileBlockToFlat A i H_rest O_dec r) = (A.sched r).count i := by
  unfold compileBlockToFlat
  rw [countTarget_compileBlockToFlatAux, List.take_length]

/-- Compile rounds `0, ..., r` (`r ≤ qD`) of `A` into a single flat step list. -/
def compileToFlatAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    (r : ℕ) → r ≤ qD → List (FlatStep (PurifiedReg dom outBits W Q qD))
  | 0, _ => compileBlockToFlat A i H_rest O_dec ⟨0, Nat.zero_lt_succ qD⟩
  | r + 1, hr =>
      compileToFlatAux A i H_rest O_dec r (Nat.le_of_succ_le hr) ++
        [.fixedU (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩)] ++
        compileBlockToFlat A i H_rest O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩

/-- Compile the entire `qD`-round interactive adversary `A` into a flat step list targeting oracle
`i`, with all non-`i` oracles `H_rest` and classical oracle `O_dec` folded into `.fixedU` steps. -/
def compileToFlat {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    List (FlatStep (PurifiedReg dom outBits W Q qD)) :=
  compileToFlatAux A i H_rest O_dec qD (le_refl qD)

/-- Every `.fixedU` emitted by `compileToFlatAux` is unitary. -/
theorem compileToFlatAux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD) (U : _),
      FlatStep.fixedU U ∈ compileToFlatAux A i H_rest O_dec r hr → IsUnitary U := by
  intro r
  induction r with
  | zero =>
    intro _ U hU
    exact compileBlockToFlatAux_isUnitary A i H_rest O_dec _ _ _ U hU
  | succ r ih =>
    intro hr U hU
    simp only [compileToFlatAux, List.mem_append, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    rcases hU with (hpre | hrec) | hblk
    · exact ih (Nat.le_of_succ_le hr) U hpre
    · subst hrec; exact recordQueryUnitary_isUnitary _ _
    · exact compileBlockToFlatAux_isUnitary A i H_rest O_dec _ _ _ U hblk

/-- Running `compileToFlatAux` on `purifiedInit A` equals `purifiedStateAt`. -/
theorem runFlat_compileToFlatAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      runFlat (compileToFlatAux A i H_rest O_dec r hr)
          (liftLeft (multiXorOracle i H_i)) (purifiedInit A) =
        purifiedStateAt A (mergeTables i H_rest H_i) O_dec r hr := by
  intro r
  induction r with
  | zero =>
    intro _
    simp only [compileToFlatAux, purifiedStateAt, compileBlockToFlat, purifiedBlockOp]
    rw [runFlat_compileBlockToFlatAux]
  | succ r ih =>
    intro hr
    simp only [compileToFlatAux, runFlat_append, LinearMap.comp_apply,
      ih (Nat.le_of_succ_le hr), runFlat, LinearMap.id_comp, purifiedStateAt,
      compileBlockToFlat, purifiedBlockOp]
    rw [runFlat_compileBlockToFlatAux]

/-- Exact query-count identity for `compileToFlatAux`. -/
theorem countTarget_compileToFlatAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      countTarget (compileToFlatAux A i H_rest O_dec r hr) =
        ∑ k : Fin (r + 1), (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count i := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [compileToFlatAux, countTarget_compileBlockToFlat]
  | succ r ih =>
    intro hr
    simp only [compileToFlatAux, countTarget_append, countTarget, add_zero,
      countTarget_compileBlockToFlat, ih (Nat.le_of_succ_le hr), Fin.sum_univ_castSucc]
    rfl

/-- `compileToFlat` contains **exact** query count `totalQueryCount A.sched i` to oracle `i`. -/
theorem countTarget_compileToFlat {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    countTarget (compileToFlat A i H_rest O_dec) = totalQueryCount A.sched i := by
  simpa [compileToFlat, totalQueryCount] using
    countTarget_compileToFlatAux A i H_rest O_dec qD (le_refl qD)

/-- **Single-Oracle Projection (`projectToSingleOracle`).** Given an interactive multi-oracle
adversary `A`, a target oracle `i`, fixed tables `H_rest` for the remaining oracles, and a fixed
classical decryption oracle `O_dec`, folds all non-`i` oracles, classically-controlled unitaries,
and deferred-measurement query-recording gates into a genuine `Xiphos.QROM.QAlg` making **exact**
`totalQueryCount A.sched i` queries to oracle `i`. -/
def projectToSingleOracle {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    QAlg (dom i) (BitVec (outBits i)) (ProjWorkspace dom outBits W Q qD i)
      (totalQueryCount A.sched i) where
  initState := equivUnitary (splitPurifiedEquiv dom outBits W Q qD i) (purifiedInit A)
  initState_norm := by
    rw [equivUnitary_norm_eq, norm_purifiedInit]
  step k :=
    let steps := compileToFlat A i H_rest O_dec
    let hcnt := countTarget_compileToFlat A i H_rest O_dec
    conjUnitary (splitPurifiedEquiv dom outBits W Q qD i)
      (foldUnitaries steps (k.cast (by rw [hcnt])))
  step_unitary k := by
    refine conjUnitary_isUnitary _ ?_
    exact foldUnitaries_isUnitary _
      (fun U hU => compileToFlatAux_isUnitary A i H_rest O_dec qD (le_refl qD) U hU) _

/-- Lifted final measurement projector corresponding to `projectToSingleOracle`. -/
def projectOutProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (O_dec : Fin qD → Q → Resp) :
    QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i) →ₗ[ℂ]
      QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i) :=
  conjUnitary (splitPurifiedEquiv dom outBits W Q qD i) (purifiedOutProj A O_dec)

/-- `projectOutProj A i O_dec` is an orthogonal projector. -/
theorem projectOutProj_isProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (O_dec : Fin qD → Q → Resp) :
    IsProj (projectOutProj A i O_dec) :=
  conjUnitary_isProj _ (purifiedOutProj_isProj A O_dec)

/-- Helper transporting `runSeqAux` across a query-count equality `h : q₁ = q₂`. -/
private theorem runSeqAux_cast {P : Type*} {q₁ q₂ : ℕ} (h : q₁ = q₂)
    (V : Fin (q₁ + 1) → (QState P →ₗ[ℂ] QState P)) (O : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    runSeqAux (fun k : Fin (q₂ + 1) => V (k.cast (by rw [h]))) O q₂ (le_refl q₂) ψ =
      runSeqAux V O q₁ (le_refl q₁) ψ := by
  subst h; rfl

/-- **Single-Oracle State Identity.** Running `projectToSingleOracle A i H_rest O_dec` against
`bitVecXorOracle H_i` produces the exact reindexed purified final state of the multi-oracle
interactive execution. -/
theorem runQAlgBitVec_projectToSingleOracle {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp) :
    runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) H_i =
      equivUnitary (splitPurifiedEquiv dom outBits W Q qD i)
        (purifiedFinalState A (mergeTables i H_rest H_i) O_dec) := by
  let e := splitPurifiedEquiv dom outBits W Q qD i
  let steps := compileToFlat A i H_rest O_dec
  let hcnt : countTarget steps = totalQueryCount A.sched i :=
    countTarget_compileToFlat A i H_rest O_dec
  unfold runQAlgBitVec runQAlgWith stateBeforeQueryWith
  rw [← runSeqAux_eq_stateBeforeQueryWithAux]
  change runSeqAux (fun k => conjUnitary e (foldUnitaries steps (k.cast (by rw [hcnt]))))
      (bitVecXorOracle H_i) (totalQueryCount A.sched i) (le_refl _)
      (equivUnitary e (purifiedInit A)) =
    equivUnitary e (purifiedFinalState A (mergeTables i H_rest H_i) O_dec)
  rw [← conjUnitary_splitPurified_multiXorOracle i H_i,
    runSeqAux_conjUnitary e (fun k => foldUnitaries steps (k.cast (by rw [hcnt]))),
    runSeqAux_cast hcnt (foldUnitaries steps),
    runSeqAux_foldUnitaries_eq_runFlat]
  exact congrArg (equivUnitary e) (runFlat_compileToFlatAux A i H_rest H_i O_dec qD (le_refl qD))

/-- **Single-Oracle Probability Identity.** The Born-rule acceptance probability of
`projectToSingleOracle A i H_rest O_dec` under `projectOutProj A i O_dec` equals
`interactiveProb A (mergeTables i H_rest H_i) O_dec` identically. -/
theorem measProb_projectToSingleOracle_eq_interactiveProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp) :
    measProb (projectOutProj A i O_dec)
        (runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) H_i) =
      interactiveProb A (mergeTables i H_rest H_i) O_dec := by
  rw [runQAlgBitVec_projectToSingleOracle, projectOutProj, measProb_conjUnitary,
    measProb_purified_eq_interactiveProb]

/-! ## Two-oracle joint projection (`projectToTwoOracles`) -/

/-- Assignment of all oracle tables except two distinct oracles `i₁ ≠ i₂`. -/
abbrev OtherTables2 (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) (i₁ i₂ : ι) :=
  (j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}) → (dom j.1 → BitVec (outBits j.1))

/-- Drop two oracles `i₁, i₂` from a full table family `H`. -/
def dropOracle2 {ι : Type} {dom : ι → Type} {outBits : ι → ℕ}
    (H : MultiTables ι dom outBits) (i₁ i₂ : ι) : OtherTables2 ι dom outBits i₁ i₂ :=
  fun j => H j.1

/-- Merge `H_rest2` with tables `H₁` for `i₁` and `H₂` for `i₂` (`i₁ ≠ i₂`). -/
def mergeTables2 {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ : ι) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    MultiTables ι dom outBits :=
  fun j =>
    if h1 : j = i₁ then h1 ▸ H₁
    else if h2 : j = i₂ then h2 ▸ H₂
    else H_rest2 ⟨j, h1, h2⟩

/-- Evaluating `mergeTables2` at `i₁` returns `H₁`. -/
@[simp] theorem mergeTables2_left {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ : ι) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    mergeTables2 i₁ i₂ H_rest2 H₁ H₂ i₁ = H₁ := by
  simp [mergeTables2]

/-- Evaluating `mergeTables2` at `i₂` (with `i₁ ≠ i₂`) returns `H₂`. -/
@[simp] theorem mergeTables2_right {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    mergeTables2 i₁ i₂ H_rest2 H₁ H₂ i₂ = H₂ := by
  simp [mergeTables2, Ne.symm hne]

/-- Evaluating `mergeTables2` at `j ∉ {i₁, i₂}` returns `H_rest2`. -/
@[simp] theorem mergeTables2_other {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ j : ι} (h1 : j ≠ i₁) (h2 : j ≠ i₂) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    mergeTables2 i₁ i₂ H_rest2 H₁ H₂ j = H_rest2 ⟨j, h1, h2⟩ := by
  simp [mergeTables2, h1, h2]

/-- Merging `dropOracle2 H i₁ i₂` back with `H i₁` and `H i₂` recovers `H`. -/
@[simp] theorem mergeTables2_dropOracle2 {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} (H : MultiTables ι dom outBits) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    mergeTables2 i₁ i₂ (dropOracle2 H i₁ i₂) (H i₁) (H i₂) = H := by
  funext j
  by_cases h1 : j = i₁
  · subst h1; simp
  · by_cases h2 : j = i₂
    · subst h2; simp [hne]
    · simp [h1, h2, dropOracle2]

/-- Enlarged state space for joint two-oracle projection: a joint query/answer ancilla
`(dom i₁ ⊕ dom i₂) × BitVec m` paired with `PurifiedReg`. -/
abbrev TwoOracleState {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD m : ℕ)
    (i₁ i₂ : ι) :=
  (dom i₁ ⊕ dom i₂) × BitVec m × PurifiedReg dom outBits W Q qD

/-- Involutive unitary routing gate swapping oracle `i₁`'s `(x₁, y₁)` register into the joint
`(dom i₁ ⊕ dom i₂) × BitVec m` query/answer ancilla relative to base point `Sum.inl x₁₀`. -/
def routeOracle1 {ι : Type} [DecidableEq ι] {dom : ι → Type} [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (x₁₀ : dom i₁) :
    QState (TwoOracleState dom outBits W Q qD m i₁ i₂) →ₗ[ℂ]
      QState (TwoOracleState dom outBits W Q qD m i₁ i₂) where
  toFun ψ := WithLp.toLp 2 fun t =>
    let a := t.1
    let b := t.2.1
    let reg := t.2.2.1.1
    let w := t.2.2.1.2
    let rc := t.2.2.2
    let x₁ := (reg i₁).1
    let y₁ : BitVec m := h1 ▸ (reg i₁).2
    let a' := swapVal (Sum.inl x₁₀) (Sum.inl x₁) a
    let reg' := Function.update reg i₁ (x₁, h1.symm ▸ b)
    ψ (a', y₁, (reg', w), rc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Involutive unitary routing gate swapping oracle `i₂`'s `(x₂, y₂)` register into the joint
`(dom i₁ ⊕ dom i₂) × BitVec m` query/answer ancilla relative to base point `Sum.inl x₁₀`. -/
def routeOracle2 {ι : Type} [DecidableEq ι] {dom : ι → Type} [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ : ι) (h2 : outBits i₂ = m) (x₁₀ : dom i₁) :
    QState (TwoOracleState dom outBits W Q qD m i₁ i₂) →ₗ[ℂ]
      QState (TwoOracleState dom outBits W Q qD m i₁ i₂) where
  toFun ψ := WithLp.toLp 2 fun t =>
    let a := t.1
    let b := t.2.1
    let reg := t.2.2.1.1
    let w := t.2.2.1.2
    let rc := t.2.2.2
    let x₂ := (reg i₂).1
    let y₂ : BitVec m := h2 ▸ (reg i₂).2
    let a' := swapVal (Sum.inl x₁₀) (Sum.inr x₂) a
    let reg' := Function.update reg i₂ (x₂, h2.symm ▸ b)
    ψ (a', y₂, (reg', w), rc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `routeOracle1` is unitary (coordinate involution). -/
theorem routeOracle1_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q] {qD m : ℕ}
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (x₁₀ : dom i₁) :
    IsUnitary (routeOracle1 (W := W) (Q := Q) (qD := qD) i₁ i₂ h1 x₁₀) := by
  intro ψ φ
  let f : TwoOracleState dom outBits W Q qD m i₁ i₂ →
      TwoOracleState dom outBits W Q qD m i₁ i₂ := fun t =>
    (swapVal (Sum.inl x₁₀) (Sum.inl (t.2.2.1.1 i₁).1) t.1, h1 ▸ (t.2.2.1.1 i₁).2,
      (Function.update t.2.2.1.1 i₁ ((t.2.2.1.1 i₁).1, h1.symm ▸ t.2.1), t.2.2.1.2), t.2.2.2)
  have hinv : ∀ t, f (f t) = t := by
    rintro ⟨a, b, ⟨reg, w⟩, rec⟩
    dsimp only [f]
    simp only [Function.update_self, Function.update_idem, swapVal_involutive]
    subst h1
    simp [Prod.mk.eta]
  let e : TwoOracleState dom outBits W Q qD m i₁ i₂ ≃
      TwoOracleState dom outBits W Q qD m i₁ i₂ :=
    ⟨f, f, hinv, hinv⟩
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- `routeOracle2` is unitary (coordinate involution). -/
theorem routeOracle2_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q] {qD m : ℕ}
    (i₁ i₂ : ι) (h2 : outBits i₂ = m) (x₁₀ : dom i₁) :
    IsUnitary (routeOracle2 (W := W) (Q := Q) (qD := qD) i₁ i₂ h2 x₁₀) := by
  intro ψ φ
  let f : TwoOracleState dom outBits W Q qD m i₁ i₂ →
      TwoOracleState dom outBits W Q qD m i₁ i₂ := fun t =>
    (swapVal (Sum.inl x₁₀) (Sum.inr (t.2.2.1.1 i₂).1) t.1, h2 ▸ (t.2.2.1.1 i₂).2,
      (Function.update t.2.2.1.1 i₂ ((t.2.2.1.1 i₂).1, h2.symm ▸ t.2.1), t.2.2.1.2), t.2.2.2)
  have hinv : ∀ t, f (f t) = t := by
    rintro ⟨a, b, ⟨reg, w⟩, rec⟩
    dsimp only [f]
    simp only [Function.update_self, Function.update_idem, swapVal_involutive]
    subst h2
    simp [Prod.mk.eta]
  let e : TwoOracleState dom outBits W Q qD m i₁ i₂ ≃
      TwoOracleState dom outBits W Q qD m i₁ i₂ :=
    ⟨f, f, hinv, hinv⟩
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Lift a linear operator `U` on `QState P` to act on the right factor of `A × B × P`. -/
def liftRight2 {A B P : Type*} (U : QState P →ₗ[ℂ] QState P) :
    QState (A × B × P) →ₗ[ℂ] QState (A × B × P) where
  toFun ψ := WithLp.toLp 2 fun t => U (WithLp.toLp 2 fun p => ψ (t.1, t.2.1, p)) t.2.2
  map_add' ψ φ := by
    ext ⟨a, b, p⟩
    change U (WithLp.toLp 2 fun p' => ψ (a, b, p') + φ (a, b, p')) p =
      U (WithLp.toLp 2 fun p' => ψ (a, b, p')) p + U (WithLp.toLp 2 fun p' => φ (a, b, p')) p
    have hadd : (WithLp.toLp 2 fun p' => ψ (a, b, p') + φ (a, b, p')) =
        (WithLp.toLp 2 fun p' => ψ (a, b, p')) + (WithLp.toLp 2 fun p' => φ (a, b, p')) := rfl
    rw [hadd, map_add]; rfl
  map_smul' c ψ := by
    ext ⟨a, b, p⟩
    change U (WithLp.toLp 2 fun p' => c * ψ (a, b, p')) p =
      c * U (WithLp.toLp 2 fun p' => ψ (a, b, p')) p
    have hsmul : (WithLp.toLp 2 fun p' => c * ψ (a, b, p')) =
        c • (WithLp.toLp 2 fun p' => ψ (a, b, p')) := rfl
    rw [hsmul, map_smul]; rfl

/-- `liftRight2 U` is unitary when `U` is unitary. -/
theorem liftRight2_isUnitary {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    {U : QState P →ₗ[ℂ] QState P} (hU : IsUnitary U) :
    IsUnitary (liftRight2 (A := A) (B := B) U) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simpa [QState.inner_eq_sum, liftRight2] using
    hU (WithLp.toLp 2 fun p => ψ (a, b, p)) (WithLp.toLp 2 fun p => φ (a, b, p))

/-- `liftRight2 P` is an orthogonal projector when `P` is an orthogonal projector. -/
theorem liftRight2_isProj {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    {Op : QState P →ₗ[ℂ] QState P} (hOp : IsProj Op) :
    IsProj (liftRight2 (A := A) (B := B) Op) := by
  refine ⟨?_, ?_⟩
  · ext ψ ⟨a, b, p⟩
    change Op (WithLp.toLp 2 fun p' => Op (WithLp.toLp 2 fun p'' => ψ (a, b, p'')) p') p =
      Op (WithLp.toLp 2 fun p'' => ψ (a, b, p'')) p
    have heq : (WithLp.toLp 2 fun p' => Op (WithLp.toLp 2 fun p'' => ψ (a, b, p'')) p') =
        Op (WithLp.toLp 2 fun p'' => ψ (a, b, p'')) := rfl
    rw [heq, hOp.idem]
  · intro ψ φ
    simp only [QState.inner_eq_sum]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simpa [QState.inner_eq_sum, liftRight2] using
      hOp.selfAdjoint (WithLp.toLp 2 fun p => ψ (a, b, p)) (WithLp.toLp 2 fun p => φ (a, b, p))

/-- Tensor a state `ψ : QState P` with the fixed ancilla basis vector `|(Sum.inl x₁₀, 0#m)⟩`. -/
def ancillaEmbed {A B P : Type*} [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B)
    (ψ : QState P) : QState (A × B × P) :=
  WithLp.toLp 2 fun t => if t.1 = a₀ ∧ t.2.1 = b₀ then ψ t.2.2 else 0

/-- `ancillaEmbed` preserves norms. -/
theorem norm_ancillaEmbed {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B) (ψ : QState P) :
    ‖ancillaEmbed a₀ b₀ ψ‖ = ‖ψ‖ := by
  have hsq : ‖ancillaEmbed a₀ b₀ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₀]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single b₀]
      · simp only [ancillaEmbed, and_self, ↓reduceIte]
        exact (QState.norm_sq_eq ψ).symm
      · intro b _ hne
        exact Finset.sum_eq_zero fun _ _ => by simp [ancillaEmbed, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ hne
      exact Finset.sum_eq_zero fun _ _ => by simp [ancillaEmbed, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h1 : 0 ≤ ‖ancillaEmbed a₀ b₀ ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

/-- `liftRight2 U` commutes with `ancillaEmbed`. -/
theorem liftRight2_ancillaEmbed {A B P : Type*} [DecidableEq A] [DecidableEq B]
    (a₀ : A) (b₀ : B) (U : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    liftRight2 U (ancillaEmbed a₀ b₀ ψ) = ancillaEmbed a₀ b₀ (U ψ) := by
  ext ⟨a, b, p⟩
  change U (WithLp.toLp 2 fun p' => if a = a₀ ∧ b = b₀ then ψ p' else 0) p =
    if a = a₀ ∧ b = b₀ then U ψ p else 0
  by_cases h : a = a₀ ∧ b = b₀
  · simp [h]
  · have hzero : (WithLp.toLp 2 fun p' : P => if a = a₀ ∧ b = b₀ then ψ p' else (0 : ℂ)) = 0 := by
      ext p'; simp [h]
    rw [hzero, map_zero, ite_eq_right h]; rfl

/-- Routing oracle `i₁` through `bitVecXorOracle (Sum.elim H₁ H₂)` on an ancilla-embedded state
applies `liftLeft (multiXorOracle i₁ H₁)` identically while preserving the ancilla `(inl x₁₀, 0)`. -/
theorem route1_jointOracle_ancillaEmbed {ι : Type} [DecidableEq ι]
    {dom : ι → Type} [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (x₁₀ : dom i₁)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) (h2 : outBits i₂ = m)
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    let Hjoint : dom i₁ ⊕ dom i₂ → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x)
    routeOracle1 i₁ i₂ h1 x₁₀
      (bitVecXorOracle Hjoint
        (routeOracle1 i₁ i₂ h1 x₁₀
          (ancillaEmbed (Sum.inl x₁₀) (0#m) ψ))) =
      ancillaEmbed (Sum.inl x₁₀) (0#m) (liftLeft (multiXorOracle i₁ H₁) ψ) := by
  subst h1
  ext ⟨a, b, ⟨reg, w⟩, rc⟩
  change (let x₁ := (reg i₁).1
    let a' := swapVal (Sum.inl x₁₀) (Sum.inl x₁) a
    let b' := (reg i₁).2 ^^^ Sum.elim H₁ (fun x => h2 ▸ H₂ x) a'
    let reg' := Function.update reg i₁ (x₁, b)
    if swapVal (Sum.inl x₁₀) (Sum.inl (reg' i₁).1) a' = Sum.inl x₁₀ ∧ (reg' i₁).2 = 0#(outBits i₁) then
      ψ ((Function.update reg' i₁ ((reg' i₁).1, b'), w), rc)
    else 0) =
    if a = Sum.inl x₁₀ ∧ b = 0#(outBits i₁) then
      ψ ((Function.update reg i₁ ((reg i₁).1, (reg i₁).2 ^^^ H₁ (reg i₁).1), w), rc)
    else 0
  simp only [Function.update_self, Function.update_idem, swapVal_involutive]
  by_cases h : a = Sum.inl x₁₀ ∧ b = 0#(outBits i₁)
  · rcases h with ⟨rfl, rfl⟩
    simp [swapVal_left]
  · simp [h]

/-- Routing oracle `i₂` through `bitVecXorOracle (Sum.elim H₁ H₂)` on an ancilla-embedded state
applies `liftLeft (multiXorOracle i₂ H₂)` identically while preserving the ancilla `(inl x₁₀, 0)`. -/
theorem route2_jointOracle_ancillaEmbed {ι : Type} [DecidableEq ι]
    {dom : ι → Type} [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    let Hjoint : dom i₁ ⊕ dom i₂ → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x)
    routeOracle2 i₁ i₂ h2 x₁₀
      (bitVecXorOracle Hjoint
        (routeOracle2 i₁ i₂ h2 x₁₀
          (ancillaEmbed (Sum.inl x₁₀) (0#m) ψ))) =
      ancillaEmbed (Sum.inl x₁₀) (0#m) (liftLeft (multiXorOracle i₂ H₂) ψ) := by
  subst h2
  ext ⟨a, b, ⟨reg, w⟩, rc⟩
  change (let x₂ := (reg i₂).1
    let a' := swapVal (Sum.inl x₁₀) (Sum.inr x₂) a
    let b' := (reg i₂).2 ^^^ Sum.elim (fun x => h1 ▸ H₁ x) H₂ a'
    let reg' := Function.update reg i₂ (x₂, b)
    if swapVal (Sum.inl x₁₀) (Sum.inr (reg' i₂).1) a' = Sum.inl x₁₀ ∧ (reg' i₂).2 = 0#(outBits i₂) then
      ψ ((Function.update reg' i₂ ((reg' i₂).1, b'), w), rc)
    else 0) =
    if a = Sum.inl x₁₀ ∧ b = 0#(outBits i₂) then
      ψ ((Function.update reg i₂ ((reg i₂).1, (reg i₂).2 ^^^ H₂ (reg i₂).1), w), rc)
    else 0
  simp only [Function.update_self, Function.update_idem, swapVal_involutive]
  by_cases h : a = Sum.inl x₁₀ ∧ b = 0#(outBits i₂)
  · rcases h with ⟨rfl, rfl⟩
    simp [swapVal_left]
  · simp [h]

/-- Compile a block prefix into flat steps on `TwoOracleState`, routing both `i₁` and `i₂` through
`.targetOracle` and folding all remaining oracles `H_rest2` into `.fixedU`. -/
def compileBlockToFlat2Aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length →
      List (FlatStep (TwoOracleState dom outBits W Q qD m i₁ i₂))
  | 0, _ => [.fixedU (liftRight2 (ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩))]
  | n + 1, hn =>
      let j := (A.sched r)[n]
      let oSteps : List (FlatStep (TwoOracleState dom outBits W Q qD m i₁ i₂)) :=
        if hj1 : j = i₁ then
          [.fixedU (routeOracle1 i₁ i₂ h1 x₁₀), .targetOracle, .fixedU (routeOracle1 i₁ i₂ h1 x₁₀)]
        else if hj2 : j = i₂ then
          [.fixedU (routeOracle2 i₁ i₂ h2 x₁₀), .targetOracle, .fixedU (routeOracle2 i₁ i₂ h2 x₁₀)]
        else
          [.fixedU (liftRight2 (liftLeft (multiXorOracle j (H_rest2 ⟨j, hj1, hj2⟩))))]
      compileBlockToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r n (Nat.le_of_succ_le hn) ++
        oSteps ++
        [.fixedU (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))]

/-- Compile the full `qD`-round interactive adversary into a two-oracle flat step list targeting
`i₁` and `i₂` jointly. -/
def compileToFlat2Aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp) :
    (r : ℕ) → r ≤ qD → List (FlatStep (TwoOracleState dom outBits W Q qD m i₁ i₂))
  | 0, _ =>
      compileBlockToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec ⟨0, Nat.zero_lt_succ qD⟩
        (A.sched ⟨0, Nat.zero_lt_succ qD⟩).length (le_refl _)
  | r + 1, hr =>
      compileToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r (Nat.le_of_succ_le hr) ++
        [.fixedU (liftRight2 (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩))] ++
        compileBlockToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩
          (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length (le_refl _)

/-- Every `.fixedU` emitted by `compileBlockToFlat2Aux` is unitary. -/
theorem compileBlockToFlat2Aux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (U : _),
      FlatStep.fixedU U ∈ compileBlockToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r n hn →
      IsUnitary U := by
  intro n
  induction n with
  | zero =>
    intro _ U hU
    simp only [compileBlockToFlat2Aux, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    subst hU
    exact liftRight2_isUnitary (ctrlBlockUnitary_isUnitary A O_dec r _)
  | succ n ih =>
    intro hn U hU
    simp only [compileBlockToFlat2Aux, List.mem_append, List.mem_singleton,
      FlatStep.fixedU.injEq] at hU
    rcases hU with (hpre | ho) | hpost
    · exact ih (Nat.le_of_succ_le hn) U hpre
    · split_ifs at ho with hj1 hj2
      · simp only [List.mem_cons, List.not_mem_nil, or_false,
          FlatStep.fixedU.injEq, reduceCtorEq, false_or] at ho
        rcases ho with rfl | rfl <;> exact routeOracle1_isUnitary i₁ i₂ h1 x₁₀
      · simp only [List.mem_cons, List.not_mem_nil, or_false,
          FlatStep.fixedU.injEq, reduceCtorEq, false_or] at ho
        rcases ho with rfl | rfl <;> exact routeOracle2_isUnitary i₁ i₂ h2 x₁₀
      · simp only [List.mem_singleton, FlatStep.fixedU.injEq] at ho
        subst ho
        exact liftRight2_isUnitary (liftLeft_isUnitary (multiXorOracle_isUnitary _ _))
    · subst hpost
      exact liftRight2_isUnitary (ctrlBlockUnitary_isUnitary A O_dec r _)

/-- Every `.fixedU` emitted by `compileToFlat2Aux` is unitary. -/
theorem compileToFlat2Aux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i₁ i₂ : ι) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD) (U : _),
      FlatStep.fixedU U ∈ compileToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r hr →
      IsUnitary U := by
  intro r
  induction r with
  | zero =>
    intro _ U hU
    exact compileBlockToFlat2Aux_isUnitary A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec _ _ _ U hU
  | succ r ih =>
    intro hr U hU
    simp only [compileToFlat2Aux, List.mem_append, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    rcases hU with (hpre | hrec) | hblk
    · exact ih (Nat.le_of_succ_le hr) U hpre
    · subst hrec
      exact liftRight2_isUnitary (recordQueryUnitary_isUnitary _ _)
    · exact compileBlockToFlat2Aux_isUnitary A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec _ _ _ U hblk

/-- Exact query-count identity for `compileBlockToFlat2Aux` when `i₁ ≠ i₂`. -/
theorem countTarget_compileBlockToFlat2Aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp)
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
      countTarget (compileBlockToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r n hn) =
        ((A.sched r).take n).count i₁ + ((A.sched r).take n).count i₂ := by
  intro n
  induction n with
  | zero => intro _; simp [compileBlockToFlat2Aux, countTarget]
  | succ n ih =>
    intro hn
    have htake : (A.sched r).take (n + 1) = (A.sched r).take n ++ [(A.sched r)[n]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn]; rfl
    rw [htake, List.count_append, List.count_append, List.count_singleton, List.count_singleton]
    simp only [compileBlockToFlat2Aux, countTarget_append, countTarget, add_zero,
      ih (Nat.le_of_succ_le hn), beq_iff_eq]
    by_cases hj1 : (A.sched r)[n] = i₁
    · simp only [hj1, hne, ↓reduceDIte, ↓reduceIte, countTarget]
      omega
    · by_cases hj2 : (A.sched r)[n] = i₂
      · simp only [hj2, hne.symm, ↓reduceDIte, ↓reduceIte, countTarget]
        omega
      · simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte, countTarget]
        omega

/-- Exact query-count identity for `compileToFlat2Aux`. -/
theorem countTarget_compileToFlat2Aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      countTarget (compileToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r hr) =
        (∑ k : Fin (r + 1), (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count i₁) +
        (∑ k : Fin (r + 1), (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count i₂) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [compileToFlat2Aux, countTarget_compileBlockToFlat2Aux A hne, List.take_length]
  | succ r ih =>
    intro hr
    simp only [compileToFlat2Aux, countTarget_append, countTarget, add_zero,
      countTarget_compileBlockToFlat2Aux A hne, List.take_length, ih (Nat.le_of_succ_le hr)]
    rw [Fin.sum_univ_castSucc (n := r + 1), Fin.sum_univ_castSucc (n := r + 1)]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Running `compileBlockToFlat2Aux` against `bitVecXorOracle (Sum.elim H₁ H₂)` preserves the
ancilla and matches `purifiedBlockOpAux`. -/
theorem runFlat_compileBlockToFlat2Aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (O_dec : Fin qD → Q → Resp) (r : Fin (qD + 1))
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    let Hjoint : dom i₁ ⊕ dom i₂ → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x)
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
      runFlat (compileBlockToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r n hn)
          (bitVecXorOracle Hjoint) (ancillaEmbed (Sum.inl x₁₀) (0#m) ψ) =
        ancillaEmbed (Sum.inl x₁₀) (0#m)
          (purifiedBlockOpAux A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec r n hn ψ) := by
  intro Hjoint n
  induction n with
  | zero =>
    intro _
    simp [compileBlockToFlat2Aux, runFlat, purifiedBlockOpAux, liftRight2_ancillaEmbed]
  | succ n ih =>
    intro hn
    simp only [compileBlockToFlat2Aux, runFlat_append, LinearMap.comp_apply,
      ih (Nat.le_of_succ_le hn), purifiedBlockOpAux]
    have hcongr : ∀ {j k : ι} (h : j = k) (H : MultiTables ι dom outBits),
        multiXorOracle (W := W) j (H j) = multiXorOracle k (H k) := by
      intro j k h H; subst h; rfl
    split_ifs with hj1 hj2
    · rw [hcongr hj1, mergeTables2_left]
      simp only [runFlat, LinearMap.id_comp, LinearMap.comp_apply]
      rw [route1_jointOracle_ancillaEmbed i₁ i₂ h1 x₁₀ H₁ H₂ h2, liftRight2_ancillaEmbed]
    · rw [hcongr hj2, mergeTables2_right hne]
      simp only [runFlat, LinearMap.id_comp, LinearMap.comp_apply]
      rw [route2_jointOracle_ancillaEmbed i₁ i₂ h1 h2 x₁₀ H₁ H₂, liftRight2_ancillaEmbed]
    · simp only [runFlat, LinearMap.id_comp, mergeTables2_other hj1 hj2, liftRight2_ancillaEmbed]

/-- Running `compileToFlat2Aux` against `bitVecXorOracle (Sum.elim H₁ H₂)` matches
`ancillaEmbed _ _ (purifiedStateAt ...)`. -/
theorem runFlat_compileToFlat2Aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (O_dec : Fin qD → Q → Resp) :
    let Hjoint : dom i₁ ⊕ dom i₂ → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x)
    ∀ (r : ℕ) (hr : r ≤ qD),
      runFlat (compileToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec r hr)
          (bitVecXorOracle Hjoint) (ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A)) =
        ancillaEmbed (Sum.inl x₁₀) (0#m)
          (purifiedStateAt A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec r hr) := by
  intro Hjoint r
  induction r with
  | zero =>
    intro _
    simp only [compileToFlat2Aux, purifiedStateAt, purifiedBlockOp]
    exact runFlat_compileBlockToFlat2Aux A hne h1 h2 x₁₀ H_rest2 H₁ H₂ O_dec _ _ _ _
  | succ r ih =>
    intro hr
    simp only [compileToFlat2Aux, runFlat_append, LinearMap.comp_apply,
      ih (Nat.le_of_succ_le hr), runFlat, LinearMap.id_comp, liftRight2_ancillaEmbed,
      purifiedStateAt, purifiedBlockOp]
    exact runFlat_compileBlockToFlat2Aux A hne h1 h2 x₁₀ H_rest2 H₁ H₂ O_dec _ _ _ _

/-- **Two-Oracle Joint Projection (`projectToTwoOracles`).** Projects an interactive adversary `A`
onto two distinct equal-width oracles `i₁ ≠ i₂`, producing a genuine single `QAlg` on joint
domain `dom i₁ ⊕ dom i₂` making **exact** `totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂`
queries. Used to discharge Xiphos Hop 2 → 3 simultaneously across `H_FO` and `H_ss`. -/
def projectToTwoOracles {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp) :
    QAlg (dom i₁ ⊕ dom i₂) (BitVec m) (PurifiedReg dom outBits W Q qD)
      (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂) where
  initState := ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A)
  initState_norm := by rw [norm_ancillaEmbed, norm_purifiedInit]
  step k :=
    let steps := compileToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec qD (le_refl qD)
    let hcnt : countTarget steps = totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ :=
      countTarget_compileToFlat2Aux A hne h1 h2 x₁₀ H_rest2 O_dec qD (le_refl qD)
    foldUnitaries steps (k.cast (by rw [hcnt]))
  step_unitary k :=
    foldUnitaries_isUnitary _
      (fun U hU => compileToFlat2Aux_isUnitary A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec qD (le_refl qD) U hU) _

/-- Final output projector for `projectToTwoOracles`. -/
def projectTwoOutProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i₁ i₂ : ι) (O_dec : Fin qD → Q → Resp) :
    QState (TwoOracleState dom outBits W Q qD m i₁ i₂) →ₗ[ℂ]
      QState (TwoOracleState dom outBits W Q qD m i₁ i₂) :=
  liftRight2 (purifiedOutProj A O_dec)

/-- `projectTwoOutProj` is an orthogonal projector. -/
theorem projectTwoOutProj_isProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i₁ i₂ : ι) (O_dec : Fin qD → Q → Resp) :
    IsProj (projectTwoOutProj (m := m) A i₁ i₂ O_dec) :=
  liftRight2_isProj (purifiedOutProj_isProj A O_dec)

/-- **Two-Oracle Probability Identity.** Running `projectToTwoOracles` against the joint oracle
`Sum.elim H₁ H₂` yields `interactiveProb A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec` identically. -/
theorem measProb_projectToTwoOracles_eq_interactiveProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (O_dec : Fin qD → Q → Resp) :
    let Hjoint : dom i₁ ⊕ dom i₂ → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x)
    measProb (projectTwoOutProj (m := m) A i₁ i₂ O_dec)
        (runQAlgBitVec (projectToTwoOracles A hne h1 h2 x₁₀ H_rest2 O_dec) Hjoint) =
      interactiveProb A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec := by
  intro Hjoint
  let steps := compileToFlat2Aux A i₁ i₂ h1 h2 x₁₀ H_rest2 O_dec qD (le_refl qD)
  let hcnt : countTarget steps = totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ :=
    countTarget_compileToFlat2Aux A hne h1 h2 x₁₀ H_rest2 O_dec qD (le_refl qD)
  have hrun :
      runQAlgBitVec (projectToTwoOracles A hne h1 h2 x₁₀ H_rest2 O_dec) Hjoint =
        ancillaEmbed (Sum.inl x₁₀) (0#m)
          (purifiedFinalState A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec) := by
    unfold runQAlgBitVec runQAlgWith stateBeforeQueryWith
    rw [← runSeqAux_eq_stateBeforeQueryWithAux]
    change runSeqAux (fun k => foldUnitaries steps (k.cast (by rw [hcnt])))
        (bitVecXorOracle Hjoint) (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂) (le_refl _)
        (ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A)) = _
    rw [runSeqAux_cast hcnt (foldUnitaries steps), runSeqAux_foldUnitaries_eq_runFlat]
    exact runFlat_compileToFlat2Aux A hne h1 h2 x₁₀ H_rest2 H₁ H₂ O_dec qD (le_refl qD)
  rw [hrun, projectTwoOutProj, measProb, liftRight2_ancillaEmbed, norm_ancillaEmbed]
  exact measProb_purified_eq_interactiveProb A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec

/-! ## Multi-oracle O2H lifting theorems -/

/-- **Multi-Oracle Standard O2H Lift.** Reprogramming oracle `i` from `H_i` to `G_i` on a subset
`S ⊆ dom i` (holding `H_rest` and `O_dec` fixed) changes `interactiveProb` by at most
`2 * √(q_i * sumFindProbBitVec (projectToSingleOracle A i H_rest O_dec) H_i S)`. -/
theorem multi_o2h_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i)
    (G_i H_i : dom i → BitVec (outBits i)) (O_dec : Fin qD → Q → Resp)
    {S : Set (dom i)} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : dom i, x ∉ S → G_i x = H_i x) :
    |interactiveProb A (mergeTables i H_rest G_i) O_dec -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * Real.sqrt ((totalQueryCount A.sched i : ℝ) *
        sumFindProbBitVec (projectToSingleOracle A i H_rest O_dec) H_i S) := by
  rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest G_i O_dec,
    ← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest H_i O_dec]
  exact o2h_bitVec_dist_prob_le (projectToSingleOracle A i H_rest O_dec)
    (projectOutProj_isProj A i O_dec) hagree

/-- **Multi-Oracle Semi-Classical O2H Lift (AHU19 Theorem 3).** Reprogramming oracle `i` on
`S ⊆ dom i` changes `interactiveProb` by at most
`2 * √(q_i * puncturedFindProbBitVec (projectToSingleOracle A i H_rest O_dec) H_i S)`. -/
theorem multi_semiclassical_o2h_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i)
    (G_i H_i : dom i → BitVec (outBits i)) (O_dec : Fin qD → Q → Resp)
    {S : Set (dom i)} [DecidablePred (· ∈ S)]
    (hagree : ∀ x : dom i, x ∉ S → G_i x = H_i x) :
    |interactiveProb A (mergeTables i H_rest G_i) O_dec -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * Real.sqrt ((totalQueryCount A.sched i : ℝ) *
        puncturedFindProbBitVec (projectToSingleOracle A i H_rest O_dec) H_i S) := by
  rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest G_i O_dec,
    ← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest H_i O_dec]
  exact semiclassical_o2h_bitVec_prob_le (projectToSingleOracle A i H_rest O_dec)
    (projectOutProj_isProj A i O_dec) hagree

/-- **Multi-Oracle Hidden-Fiber O2H Lift (pointwise in `H_rest`).** Reprogramming oracle `i` on
a uniformly random hidden fiber `{x | extract x = a}` changes `interactiveProb` by at most
`2 * q_i / √|α|`. -/
theorem multi_hidden_fiber_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp α : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    [Fintype α] [DecidableEq α] [Nonempty α]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (extract : dom i → α)
    (H_rest : OtherTables ι dom outBits i)
    (G_i : α → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp)
    (hagree : ∀ (a : α) (x : dom i), extract x ≠ a → G_i a x = H_i x) :
    |((∑ a : α, interactiveProb A (mergeTables i H_rest (G_i a)) O_dec) /
        (Fintype.card α : ℝ)) -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * (totalQueryCount A.sched i : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  simp_rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest _ O_dec]
  exact quantum_hidden_fiber_with_prob_le (projectToSingleOracle A i H_rest O_dec) extract
    (fun a => bitVecXorOracle (G_i a)) (bitVecXorOracle H_i)
    (fun a => bitVecXorOracle_isUnitary (G_i a)) (bitVecXorOracle_isUnitary H_i)
    (projectOutProj_isProj A i O_dec)
    (fun a => bitVecXorOracle_agrees_outside fun x hx => hagree a x hx)

/-- **Multi-Oracle Hidden-Fiber O2H Lift (averaged over `H_rest`).** Averaging over all
assignments `H_rest : OtherTables` of the remaining oracles (allowing `O_dec`, `G_i`, and `H_i`
to depend on `H_rest`) preserves the exact `2 * q_i / √|α|` bound. -/
theorem multi_hidden_fiber_avg_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp α : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    [Fintype α] [DecidableEq α] [Nonempty α]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (extract : dom i → α)
    (G_i : OtherTables ι dom outBits i → α → dom i → BitVec (outBits i))
    (H_i : OtherTables ι dom outBits i → dom i → BitVec (outBits i))
    (O_dec : OtherTables ι dom outBits i → Fin qD → Q → Resp)
    (hagree : ∀ H_rest (a : α) (x : dom i), extract x ≠ a → G_i H_rest a x = H_i H_rest x) :
    |((∑ H_rest : OtherTables ι dom outBits i,
        (∑ a : α, interactiveProb A (mergeTables i H_rest (G_i H_rest a)) (O_dec H_rest)) /
          (Fintype.card α : ℝ)) /
        (Fintype.card (OtherTables ι dom outBits i) : ℝ)) -
      ((∑ H_rest : OtherTables ι dom outBits i,
        interactiveProb A (mergeTables i H_rest (H_i H_rest)) (O_dec H_rest)) /
        (Fintype.card (OtherTables ι dom outBits i) : ℝ))| ≤
      2 * (totalQueryCount A.sched i : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have : Nonempty (OtherTables ι dom outBits i) := ⟨fun j _ => 0#(outBits j.1)⟩
  rw [← sub_div, ← Finset.sum_sub_distrib]
  exact abs_avg_le_of_forall_abs_le _ _ fun H_rest =>
    multi_hidden_fiber_lift_prob_le A i extract H_rest (G_i H_rest) (H_i H_rest) (O_dec H_rest)
      (hagree H_rest)

/-- **Multi-Oracle Hidden-Prefix O2H Lift.** Specialization of `multi_hidden_fiber_lift_prob_le`
to a product domain `dom i = Seed × Aux` (e.g. `H_div(mat_seed, d)` or `H_fb(z, cth)`), directly
invoking `quantum_hidden_prefix_bitVec_prob_le` via `projectToSingleOracle`. -/
theorem multi_hidden_prefix_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp Seed Aux : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Aux]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (hdom : dom i = (Seed × Aux))
    (H_rest : OtherTables ι dom outBits i)
    (G_i : Seed → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp)
    (hagree : ∀ (seed : Seed) (x : dom i), (hdom ▸ x : Seed × Aux).1 ≠ seed → G_i seed x = H_i x) :
    |((∑ seed : Seed, interactiveProb A (mergeTables i H_rest (G_i seed)) O_dec) /
        (Fintype.card Seed : ℝ)) -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * (totalQueryCount A.sched i : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  multi_hidden_fiber_lift_prob_le A i (fun x => (hdom ▸ x : Seed × Aux).1)
    H_rest G_i H_i O_dec hagree

/-! ## Multi-oracle compressed-oracle lifting theorems -/

/-- **Multi-Oracle Compressed-Oracle Purification Equivalence.** Running `projectToSingleOracle`
against Zhandry's compressed oracle `compO` starting from `emptyDB` has the exact same Born-rule
acceptance probability as averaging `interactiveProb` uniformly over all tables
`H_i : dom i → BitVec (outBits i)`. -/
theorem multi_comp_equiv_uniform {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    measProb (liftAdvOp (projectOutProj A i O_dec))
        (runCompAlg (projectToSingleOracle A i H_rest O_dec)) =
      (∑ H_i : dom i → BitVec (outBits i),
        interactiveProb A (mergeTables i H_rest H_i) O_dec) /
        (Fintype.card (dom i → BitVec (outBits i)) : ℝ) := by
  rw [compressed_oracle_equiv_uniform]
  congr 1
  refine Finset.sum_congr rfl fun H_i _ =>
    measProb_projectToSingleOracle_eq_interactiveProb A i H_rest H_i O_dec

/-- **Multi-Oracle Compressed-Oracle Collision Lift (averaged over `H_rest`).** Compressing oracle
`i` while fixing and uniformly averaging over the remaining oracles `H_rest` yields a collision
probability bounded by Zhandry's exact `8 * q_i ^ 3 / 2 ^ (outBits i)`. -/
theorem multi_comp_collision_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (O_dec : OtherTables ι dom outBits i → Fin qD → Q → Resp) :
    (∑ H_rest : OtherTables ι dom outBits i,
      measProb dbCollisionProj (runCompAlg (projectToSingleOracle A i H_rest (O_dec H_rest)))) /
        (Fintype.card (OtherTables ι dom outBits i) : ℝ) ≤
      8 * (totalQueryCount A.sched i : ℝ) ^ 3 / (2 ^ outBits i : ℝ) := by
  have : Nonempty (OtherTables ι dom outBits i) := ⟨fun j _ => 0#(outBits j.1)⟩
  exact avg_le_of_forall_le _ _ fun H_rest =>
    qrom_collision_prob_le (projectToSingleOracle A i H_rest (O_dec H_rest))

/-- **No-collision projection disturbance on a compressed oracle.** Projecting out the colliding
database subspace `dbCollisionProj` changes the acceptance probability of `projectOutProj` by at
most `measProb dbCollisionProj (runCompAlg ...)` (and hence by at most `8 * q_i ^ 3 / 2 ^ m`). -/
theorem multi_comp_noColl_proj_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    let projA := projectToSingleOracle A i H_rest O_dec
    let P := liftAdvOp (m := outBits i) (projectOutProj A i O_dec)
    let ψ := runCompAlg projA
    |measProb P ψ - measProb P (ψ - dbCollisionProj ψ)| ≤
      measProb dbCollisionProj ψ := by
  intro projA P ψ
  have hP : IsProj P := liftAdvOp_isProj (projectOutProj_isProj A i O_dec)
  have hC : IsProj (dbCollisionProj (X := dom i) (Z := ProjWorkspace dom outBits W Q qD i)
      (m := outBits i)) := dbCollisionProj_isProj
  have hcomm : dbCollisionProj (P ψ) = P (dbCollisionProj ψ) :=
    liftAdvOp_comm_dbCollisionProj (projectOutProj A i O_dec) ψ
  have hpy := hC.pythagoras (P ψ)
  rw [hcomm, ← map_sub] at hpy
  unfold measProb
  have hdiff : ‖P ψ‖ ^ 2 - ‖P (ψ - dbCollisionProj ψ)‖ ^ 2 = ‖P (dbCollisionProj ψ)‖ ^ 2 := by
    linarith
  rw [hdiff, abs_of_nonneg (sq_nonneg _)]
  exact hP.norm_sq_le (dbCollisionProj ψ)

/-- **Multi-Oracle Compressed-Oracle Database-Relation Hit Lift.** Compressing oracle `i` and
averaging over `H_rest` bounds the probability that the compressed database hits any relation `R`
of maximal fiber size `Γ_R` by `8 * q_i ^ 2 * (Γ_R / 2 ^ outBits i)`. -/
theorem multi_comp_dbRel_hit_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (O_dec : OtherTables ι dom outBits i → Fin qD → Q → Resp)
    (R : dom i → BitVec (outBits i) → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : dom i, (Finset.univ.filter (R x)).card ≤ Γ_R) :
    (∑ H_rest : OtherTables ι dom outBits i,
      measProb (dbRelProj R) (runCompAlg (projectToSingleOracle A i H_rest (O_dec H_rest)))) /
        (Fintype.card (OtherTables ι dom outBits i) : ℝ) ≤
      8 * (totalQueryCount A.sched i : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ outBits i : ℝ)) := by
  have : Nonempty (OtherTables ι dom outBits i) := ⟨fun j _ => 0#(outBits j.1)⟩
  exact avg_le_of_forall_le _ _ fun H_rest =>
    dbRel_hit_prob_le (projectToSingleOracle A i H_rest (O_dec H_rest)) R Γ_R hΓ

/-- Compile a suffix of blocks starting strictly after round `start` (`start ≤ qD`) into flat
steps targeting oracle `i`. Used to construct the `q₂`-query suffix unitary sequence for
DFMS22 online extraction at round `start`. -/
def compileSuffixFromAux {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    (start : ℕ) → start ≤ qD → List (FlatStep (PurifiedReg dom outBits W Q qD))
  | r, hr =>
      if hlt : r < qD then
        [.fixedU (recordQueryUnitary (A.queryExtract ⟨r, hlt⟩) ⟨r, hlt⟩)] ++
          compileBlockToFlat A i H_rest O_dec ⟨r + 1, Nat.lt_succ_of_le hlt⟩ ++
          compileSuffixFromAux A i H_rest O_dec (r + 1) hlt
      else
        []
termination_by r _ => qD - r

/-- Every `.fixedU` in `compileSuffixFromAux` is unitary. -/
theorem compileSuffixFromAux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD) :
    ∀ U, FlatStep.fixedU U ∈ compileSuffixFromAux A i H_rest O_dec start hstart → IsUnitary U := by
  intro U hU
  unfold compileSuffixFromAux at hU
  split_ifs at hU with hlt
  · simp only [List.mem_append, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    rcases hU with (hrec | hblk) | hsuf
    · subst hrec; exact recordQueryUnitary_isUnitary _ _
    · exact compileBlockToFlatAux_isUnitary A i H_rest O_dec _ _ _ U hblk
    · exact compileSuffixFromAux_isUnitary A i H_rest O_dec (start + 1) hlt U hsuf
  · cases hU
termination_by qD - start

/-- Number of remaining queries to oracle `i` in the suffix strictly after block `start`. -/
def suffixQueryCount {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD) : ℕ :=
  countTarget (compileSuffixFromAux A i H_rest O_dec start hstart)

/-- Folded unitary sequence of the interactive suffix strictly after round `start`, conjugated
onto oracle `i`'s single-oracle space for `CompressedOracle.compSuffixOp`. -/
def projectSuffixSteps {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD) :
    Fin (suffixQueryCount A i H_rest O_dec start hstart + 1) →
      (QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i) →ₗ[ℂ]
        QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i)) :=
  fun k =>
    conjUnitary (splitPurifiedEquiv dom outBits W Q qD i)
      (foldUnitaries (compileSuffixFromAux A i H_rest O_dec start hstart) k)

/-- Every transition in `projectSuffixSteps` is unitary. -/
theorem projectSuffixSteps_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD)
    (k : Fin (suffixQueryCount A i H_rest O_dec start hstart + 1)) :
    IsUnitary (projectSuffixSteps A i H_rest O_dec start hstart k) :=
  conjUnitary_isUnitary _
    (foldUnitaries_isUnitary _ (compileSuffixFromAux_isUnitary A i H_rest O_dec start hstart) k)

/-- **Multi-Oracle Compressed-Oracle Online-Extraction Lift (DFMS22).** Measuring `dbRelProj R`
on the compressed database of oracle `i` at round `start` immediately before executing the
interactive suffix `projectSuffixSteps` (with `q₂` remaining queries to oracle `i`) disturbs the
final measurement `projectOutProj A i O_dec` by at most `8 * q₂ * √(Γ_R / 2 ^ outBits i)`. -/
theorem multi_comp_extract_lift_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD)
    (R : dom i → BitVec (outBits i) → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : dom i, (Finset.univ.filter (R x)).card ≤ Γ_R)
    {ψ : QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i ×
      DB (dom i) (outBits i))} (hψ : ‖ψ‖ ≤ 1) :
    let step := projectSuffixSteps A i H_rest O_dec start hstart
    let P := projectOutProj A i O_dec
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj R ψ)))| ≤
      8 * (suffixQueryCount A i H_rest O_dec start hstart : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ outBits i : ℝ)) :=
  online_extract_error_bound
    (projectSuffixSteps A i H_rest O_dec start hstart)
    (projectSuffixSteps_isUnitary A i H_rest O_dec start hstart)
    R Γ_R hΓ (projectOutProj_isProj A i O_dec) hψ

/-! ## Multi-round (`qD`-round) adaptive classical-oracle hybrid telescoping -/

/-- Round-`r` hybrid classical decryption oracle (`r : Fin (qD + 1)`): answers rounds `k < r`
with `O_sim` and rounds `k ≥ r` with `O_real`. At `r = 0` this is `O_real`; at `r = Fin.last qD`
this is `O_sim`. -/
def hybridClassicalOracle {Q Resp : Type} {qD : ℕ} (O_real O_sim : Q → Resp)
    (r : Fin (qD + 1)) : Fin qD → Q → Resp :=
  fun k q => if k.val < r.val then O_sim q else O_real q

/-- At `r = 0`, `hybridClassicalOracle O_real O_sim 0` answers every round with `O_real`. -/
@[simp] theorem hybridClassicalOracle_zero {Q Resp : Type} {qD : ℕ} (O_real O_sim : Q → Resp) :
    hybridClassicalOracle (qD := qD) O_real O_sim 0 = fun _ => O_real := by
  funext k q; simp [hybridClassicalOracle]

/-- At `r = Fin.last qD`, `hybridClassicalOracle O_real O_sim (Fin.last qD)` answers every round
with `O_sim`. -/
@[simp] theorem hybridClassicalOracle_last {Q Resp : Type} {qD : ℕ} (O_real O_sim : Q → Resp) :
    hybridClassicalOracle (qD := qD) O_real O_sim (Fin.last qD) = fun _ => O_sim := by
  funext k q; simp [hybridClassicalOracle, k.isLt]

/-- Exact finite-difference telescoping inequality over `Fin n`. -/
private theorem abs_sub_le_sum_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    |f 0 - f (Fin.last n)| ≤ ∑ r : Fin n, |f r.castSucc - f r.succ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htri : |f 0 - f (Fin.last (n + 1))| ≤
        |f 0 - f (Fin.last n).castSucc| + |f (Fin.last n).castSucc - f (Fin.last (n + 1))| := by
      have heq : f 0 - f (Fin.last (n + 1)) =
          (f 0 - f (Fin.last n).castSucc) + (f (Fin.last n).castSucc - f (Fin.last (n + 1))) := by
        ring
      rw [heq]; exact abs_add_le _ _
    have hih := ih (fun k : Fin (n + 1) => f k.castSucc)
    simp only [Fin.castSucc_zero] at hih
    have heq_sum :
        (∑ r : Fin n, |f r.castSucc.castSucc - f r.succ.castSucc|) =
          ∑ r : Fin n, |f r.castSucc.castSucc - f r.castSucc.succ| :=
      Finset.sum_congr rfl fun r _ => by
        have hfin : r.succ.castSucc = r.castSucc.succ := by ext; simp
        rw [hfin]
    rw [heq_sum] at hih
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [hlast]
    linarith

/-- **Multi-Round (`qD`-round) Adaptive Classical-Oracle Hybrid Telescoping.** For any interactive
multi-oracle adversary `A`, oracle tables `H`, and two classical decryption oracles `O_real` and
`O_sim`, the total distinguishing gap telescopes into the sum of the `qD` single-round hybrid
hops `r.castSucc → r.succ`. -/
theorem multi_round_hybrid_telescope_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      ∑ r : Fin qD,
        |interactiveProb A H (hybridClassicalOracle O_real O_sim r.castSucc) -
          interactiveProb A H (hybridClassicalOracle O_real O_sim r.succ)| := by
  have h := abs_sub_le_sum_fin_succ (fun r : Fin (qD + 1) =>
    interactiveProb A H (hybridClassicalOracle O_real O_sim r))
  simpa using h

/-- Probability that `A` (under classical oracle `O_dec`) measures a classical query satisfying
predicate `Bad : Q → Prop` at round `r : Fin qD`. -/
noncomputable def roundEventProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] (r : Fin qD) : ℝ :=
  ∑ qsPrev : Fin r.val → Q,
    ∑ q : Q,
      if Bad q then
        ‖coordProj {s : MultiReg dom outBits W | A.queryExtract r s = q}
          (branchStateAux A H O_dec r.val (Nat.le_of_lt r.isLt) qsPrev)‖ ^ 2
      else 0

/-- Exact probability that `A` measures a classical query `q` at round `r` on which `O_real q ≠ O_sim q`
(running under the round-`r` hybrid oracle `hybridClassicalOracle O_real O_sim r.castSucc`). -/
noncomputable def roundDisagreeProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp) (r : Fin qD) : ℝ :=
  roundEventProb A H (hybridClassicalOracle O_real O_sim r.castSucc)
    (fun q => O_real q ≠ O_sim q) r

/-- Monotonicity of `roundEventProb` under predicate implication. -/
theorem roundEventProb_mono {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    {P₁ P₂ : Q → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (himp : ∀ q, P₁ q → P₂ q) (r : Fin qD) :
    roundEventProb A H O_dec P₁ r ≤ roundEventProb A H O_dec P₂ r := by
  refine Finset.sum_le_sum fun qsPrev _ => Finset.sum_le_sum fun q _ => ?_
  by_cases h1 : P₁ q
  · simp [h1, himp q h1]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

/-- If two classical oracles agree on every round `< m` (for `m ≤ qD`) along a query history `qs`,
then `branchStateAux` at round `m` is identical under both oracles. -/
private theorem branchStateAux_eq_of_agree_lt {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O₁ O₂ : Fin qD → Q → Resp) :
    ∀ (m : ℕ) (hm : m ≤ qD) (qs : Fin m → Q),
      (∀ k : Fin m,
        O₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ (qs k) =
          O₂ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ (qs k)) →
      branchStateAux A H O₁ m hm qs = branchStateAux A H O₂ m hm qs := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro hm qs hagree
    have hprev : branchStateAux A H O₁ m (Nat.le_of_succ_le hm) (fun k => qs k.castSucc) =
        branchStateAux A H O₂ m (Nat.le_of_succ_le hm) (fun k => qs k.castSucc) :=
      ih (Nat.le_of_succ_le hm) (fun k => qs k.castSucc) fun k => hagree k.castSucc
    have hτ : realizeTranscript hm O₁ qs = realizeTranscript hm O₂ qs := by
      funext k
      exact Prod.ext rfl (hagree k)
    dsimp only [branchStateAux]
    rw [hprev, hτ]

/-- Summing squared norms of `branchStateAux` over all full `m`-round histories whose `r`-th query
satisfies `Bad (qs r)` (`r < m ≤ qD`) equals `roundEventProb` at round `r` (squared norm is
conserved down every subtree after round `r`). -/
private theorem sum_norm_sq_filter_round_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] (r : Fin qD) :
    ∀ (m : ℕ) (hm : m ≤ qD) (hrm : r.val < m),
      ∑ qs : Fin m → Q,
          (if Bad (qs ⟨r.val, hrm⟩) then ‖branchStateAux A H O_dec m hm qs‖ ^ 2 else 0) =
        roundEventProb A H O_dec Bad r := by
  intro m
  induction m with
  | zero => intro _ hrm; exact absurd hrm (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm hrm
    -- Split `qs : Fin (m + 1) → Q` into `(qsPrev, qLast)` via `finSuccEquiv`.
    have heq := Fintype.sum_equiv (finSuccEquiv Q m)
      (fun qs : Fin (m + 1) → Q =>
        if Bad (qs ⟨r.val, hrm⟩) then ‖branchStateAux A H O_dec (m + 1) hm qs‖ ^ 2 else 0)
      (fun p : (Fin m → Q) × Q =>
        if Bad (snocFin p.1 p.2 ⟨r.val, hrm⟩) then
          ‖branchStateAux A H O_dec (m + 1) hm (snocFin p.1 p.2)‖ ^ 2
        else 0)
      (fun qs => by
        have hsnoc : snocFin (fun k : Fin m => qs k.castSucc) (qs (Fin.last m)) = qs :=
          (finSuccEquiv Q m).left_inv qs
        simp only [finSuccEquiv, Equiv.coe_fn_mk, hsnoc])
    rw [heq, Fintype.sum_prod_type]
    by_cases heqm : r.val = m
    · -- Base of the suffix: `r = m`, so `snocFin qsPrev qLast ⟨r, hrm⟩ = qLast`.
      have hsub : ∀ (qsPrev : Fin m → Q) (qLast : Q),
          (if Bad (snocFin qsPrev qLast ⟨r.val, hrm⟩) then
              ‖branchStateAux A H O_dec (m + 1) hm (snocFin qsPrev qLast)‖ ^ 2 else 0) =
            if Bad qLast then
              ‖coordProj {s : MultiReg dom outBits W | A.queryExtract ⟨m, hm⟩ s = qLast}
                (branchStateAux A H O_dec m (Nat.le_of_succ_le hm) qsPrev)‖ ^ 2
            else 0 := by
        intro qsPrev qLast
        have hidx : (⟨r.val, hrm⟩ : Fin (m + 1)) = Fin.last m := Fin.ext heqm
        rw [hidx, snocFin_last]
        split_ifs with hbad
        · dsimp only [branchStateAux]
          rw [(runBlockOp_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq]
          have hprev : (fun k : Fin m => snocFin qsPrev qLast k.castSucc) = qsPrev := by
            funext k; simp
          rw [hprev, snocFin_last]
        · rfl
      simp_rw [hsub]
      -- Transport `m = r.val` into `roundEventProb`.
      rcases r with ⟨rv, hrv⟩
      dsimp only at heqm
      subst heqm
      rfl
    · -- Inductive step: `r.val < m`, so `Bad` depends only on `qsPrev`, and summing over `qLast`
      -- collapses via Pythagoras.
      have hlt : r.val < m := by omega
      have hinner : ∀ qsPrev : Fin m → Q,
          ∑ qLast : Q,
              (if Bad (snocFin qsPrev qLast ⟨r.val, hrm⟩) then
                ‖branchStateAux A H O_dec (m + 1) hm (snocFin qsPrev qLast)‖ ^ 2 else 0) =
            if Bad (qsPrev ⟨r.val, hlt⟩) then
              ‖branchStateAux A H O_dec m (Nat.le_of_succ_le hm) qsPrev‖ ^ 2
            else 0 := by
        intro qsPrev
        have hidx : snocFin qsPrev = fun qLast => snocFin qsPrev qLast := rfl
        have hval : ∀ qLast : Q, snocFin qsPrev qLast ⟨r.val, hrm⟩ = qsPrev ⟨r.val, hlt⟩ := by
          intro qLast; simp [snocFin, hlt]
        simp_rw [hval]
        by_cases hbad : Bad (qsPrev ⟨r.val, hlt⟩)
        · simp only [hbad, ↓reduceIte]
          have hterm : ∀ qLast : Q,
              ‖branchStateAux A H O_dec (m + 1) hm (snocFin qsPrev qLast)‖ ^ 2 =
                ‖coordProj {s : MultiReg dom outBits W | A.queryExtract ⟨m, hm⟩ s = qLast}
                  (branchStateAux A H O_dec m (Nat.le_of_succ_le hm) qsPrev)‖ ^ 2 := by
            intro qLast
            dsimp only [branchStateAux]
            rw [(runBlockOp_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq]
            have hprev : (fun k : Fin m => snocFin qsPrev qLast k.castSucc) = qsPrev := by
              funext k; simp
            rw [hprev, snocFin_last]
          simp_rw [hterm]
          exact sum_norm_sq_coordProj_fiber (A.queryExtract ⟨m, hm⟩) _
        · simp [hbad]
      simp_rw [hinner]
      exact ih (Nat.le_of_succ_le hm) hlt

/-- **Per-round hybrid step bound.** The single-round hybrid hop `r.castSucc → r.succ` changes
`interactiveProb` by at most `roundDisagreeProb A H O_real O_sim r`: every query history where
`O_real (qs r) = O_sim (qs r)` cancels identically, and both surviving disagreeing tails lie in
`[0, roundDisagreeProb]`. -/
theorem hybrid_step_le_roundDisagreeProb {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp) (r : Fin qD) :
    |interactiveProb A H (hybridClassicalOracle O_real O_sim r.castSucc) -
      interactiveProb A H (hybridClassicalOracle O_real O_sim r.succ)| ≤
      roundDisagreeProb A H O_real O_sim r := by
  let O₁ := hybridClassicalOracle (qD := qD) O_real O_sim r.castSucc
  let O₂ := hybridClassicalOracle (qD := qD) O_real O_sim r.succ
  let Bad : Q → Prop := fun q => O_real q ≠ O_sim q
  -- On every history `qs` where `¬ Bad (qs r)`, `O₁` and `O₂` agree at every round `k : Fin qD`.
  have hagree_good : ∀ (qs : Fin qD → Q), ¬ Bad (qs r) →
      ∀ k : Fin qD, O₁ k (qs k) = O₂ k (qs k) := by
    intro qs hgood k
    have heq : O_real (qs r) = O_sim (qs r) := not_not.mp hgood
    dsimp only [O₁, O₂, hybridClassicalOracle]
    by_cases hlt : k.val < r.val
    · have hlt' : k.val < r.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · by_cases heqr : k.val = r.val
      · have hkr : k = r := Fin.ext heqr
        subst hkr
        simp [heq]
      · have hge' : ¬ k.val < r.val + 1 := by omega
        simp [hlt, hge']
  -- Split `interactiveProb` into disagreeing and agreeing query histories; agreeing ones cancel.
  have hcancel :
      interactiveProb A H O₁ - interactiveProb A H O₂ =
        (∑ qs : Fin qD → Q,
          if Bad (qs r) then
            measProb (A.outProj (realizeTranscript (le_refl qD) O₁ qs))
              (runInteractiveQAlg A H O₁ qs)
          else 0) -
        (∑ qs : Fin qD → Q,
          if Bad (qs r) then
            measProb (A.outProj (realizeTranscript (le_refl qD) O₂ qs))
              (runInteractiveQAlg A H O₂ qs)
          else 0) := by
    unfold interactiveProb
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun qs _ => ?_
    by_cases hb : Bad (qs r)
    · simp [hb]
    · simp only [hb, ↓reduceIte, sub_self]
      have hst : runInteractiveQAlg A H O₁ qs = runInteractiveQAlg A H O₂ qs :=
        branchStateAux_eq_of_agree_lt A H O₁ O₂ qD (le_refl qD) qs (hagree_good qs hb)
      have hτ : realizeTranscript (le_refl qD) O₁ qs = realizeTranscript (le_refl qD) O₂ qs := by
        funext k; exact Prod.ext rfl (hagree_good qs hb k)
      rw [hst, hτ, sub_self]
  -- Both disagreeing sums lie in `[0, roundDisagreeProb]`.
  set p₁ := ∑ qs : Fin qD → Q,
    if Bad (qs r) then
      measProb (A.outProj (realizeTranscript (le_refl qD) O₁ qs))
        (runInteractiveQAlg A H O₁ qs)
    else 0
  set p₂ := ∑ qs : Fin qD → Q,
    if Bad (qs r) then
      measProb (A.outProj (realizeTranscript (le_refl qD) O₂ qs))
        (runInteractiveQAlg A H O₂ qs)
    else 0
  have hp1_nn : 0 ≤ p₁ :=
    Finset.sum_nonneg fun qs _ => by split_ifs; exact measProb_nonneg _ _; exact le_rfl
  have hp2_nn : 0 ≤ p₂ :=
    Finset.sum_nonneg fun qs _ => by split_ifs; exact measProb_nonneg _ _; exact le_rfl
  have hp1_le : p₁ ≤ roundDisagreeProb A H O_real O_sim r := by
    calc
      p₁ ≤ ∑ qs : Fin qD → Q,
            if Bad (qs r) then ‖branchStateAux A H O₁ qD (le_refl qD) qs‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun qs _ => ?_
          split_ifs
          · exact (A.outProj_isProj _).norm_sq_le _
          · exact le_rfl
      _ = roundEventProb A H O₁ Bad r :=
          sum_norm_sq_filter_round_eq A H O₁ Bad r qD (le_refl qD) r.isLt
  have hp2_le : p₂ ≤ roundDisagreeProb A H O_real O_sim r := by
    have hev_eq : roundEventProb A H O₂ Bad r = roundEventProb A H O₁ Bad r := by
      refine Finset.sum_congr rfl fun qsPrev _ => Finset.sum_congr rfl fun q _ => ?_
      have hst : branchStateAux A H O₂ r.val (Nat.le_of_lt r.isLt) qsPrev =
          branchStateAux A H O₁ r.val (Nat.le_of_lt r.isLt) qsPrev := by
        refine branchStateAux_eq_of_agree_lt A H O₂ O₁ r.val (Nat.le_of_lt r.isLt) qsPrev ?_
        intro k
        have hlt : k.val < r.val := k.isLt
        have hlt' : k.val < r.val + 1 := Nat.lt_succ_of_lt hlt
        simp [O₁, O₂, hybridClassicalOracle, hlt, hlt']
      rw [hst]
    calc
      p₂ ≤ ∑ qs : Fin qD → Q,
            if Bad (qs r) then ‖branchStateAux A H O₂ qD (le_refl qD) qs‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun qs _ => ?_
          split_ifs
          · exact (A.outProj_isProj _).norm_sq_le _
          · exact le_rfl
      _ = roundEventProb A H O₂ Bad r :=
          sum_norm_sq_filter_round_eq A H O₂ Bad r qD (le_refl qD) r.isLt
      _ = roundDisagreeProb A H O_real O_sim r := hev_eq
  rw [hcancel]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Multi-Round Disagreement Bound.** Summing `hybrid_step_le_roundDisagreeProb` across all `qD`
adaptive classical decryption rounds bounds the total real-vs-simulated gap by the sum of
per-round disagreement probabilities. -/
theorem multi_round_disagree_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      ∑ r : Fin qD, roundDisagreeProb A H O_real O_sim r :=
  (multi_round_hybrid_telescope_prob_le A H O_real O_sim).trans
    (Finset.sum_le_sum fun r _ => hybrid_step_le_roundDisagreeProb A H O_real O_sim r)

/-- **Multi-Round Bad-Event Bound.** If every query `q` on which `O_real q ≠ O_sim q` satisfies a
bad-event predicate `Bad q` (e.g. a non-empty `QromClosureFoBreak`), then switching from `O_real`
to `O_sim` changes `interactiveProb` by at most `∑ r : Fin qD, roundEventProb ... Bad r`. -/
theorem multi_round_bad_event_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad]
    (hbad : ∀ q : Q, O_real q ≠ O_sim q → Bad q) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      ∑ r : Fin qD,
        roundEventProb A H (hybridClassicalOracle O_real O_sim r.castSucc) Bad r :=
  (multi_round_disagree_prob_le A H O_real O_sim).trans
    (Finset.sum_le_sum fun r _ => roundEventProb_mono A H _ hbad r)

/-- **Multi-Round Uniform Per-Round Bound.** If every round's disagreement probability is at most
`ε`, then switching all `qD` classical oracle rounds changes `interactiveProb` by at most
`(qD : ℝ) * ε`. -/
theorem multi_round_uniform_bound_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp) (ε : ℝ)
    (hε : ∀ r : Fin qD, roundDisagreeProb A H O_real O_sim r ≤ ε) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      (qD : ℝ) * ε := by
  calc
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)|
        ≤ ∑ r : Fin qD, roundDisagreeProb A H O_real O_sim r :=
          multi_round_disagree_prob_le A H O_real O_sim
    _ ≤ ∑ _r : Fin qD, ε := Finset.sum_le_sum fun r _ => hε r
    _ = (qD : ℝ) * ε := by simp [Finset.sum_const]

/-! ## Xiphos 7-oracle specialization -/

/-- The domain family of Xiphos's seven domain-separated random oracles (`XiphosOracleId`). -/
abbrev xiphosQDom (T : XiphosTypes) (i : XiphosOracleId) : Type :=
  (xiphosOracleSpec T).domain i

/-- `Fintype` instance for every Xiphos oracle domain `xiphosQDom T i`. -/
instance instFintypeXiphosQDom (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk] :
    ∀ i : XiphosOracleId, Fintype (xiphosQDom T i)
  | .H_div => @instFintypeProd T.Seed T.Div T.fintypeSeed _
  | .H_ct => inferInstance
  | .H_ss => @instFintypeProd T.Msg T.CtHash T.fintypeMsg T.fintypeCtHash
  | .H_fb => @instFintypeProd T.Seed T.CtHash T.fintypeSeed T.fintypeCtHash
  | .H_pk => inferInstance
  | .H_FO => @instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash
  | .H_KDF =>
      @instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
        (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)

/-- `DecidableEq` instance for every Xiphos oracle domain `xiphosQDom T i`. -/
instance instDecidableEqXiphosQDom (T : XiphosTypes) :
    ∀ i : XiphosOracleId, DecidableEq (xiphosQDom T i)
  | .H_div => @instDecidableEqProd T.Seed T.Div T.decEqSeed T.decEqDiv
  | .H_ct => T.decEqCt
  | .H_ss => @instDecidableEqProd T.Msg T.CtHash T.decEqMsg T.decEqCtHash
  | .H_fb => @instDecidableEqProd T.Seed T.CtHash T.decEqSeed T.decEqCtHash
  | .H_pk => T.decEqPk
  | .H_FO => @instDecidableEqProd T.Msg T.PkHash T.decEqMsg T.decEqPkHash
  | .H_KDF =>
      @instDecidableEqProd T.ClassicalSS (T.Epk × T.SharedSecret) T.decEqClassicalSS
        (@instDecidableEqProd T.Epk T.SharedSecret T.decEqEpk T.decEqSharedSecret)

/-- Explicit bijection between `DecapQuery T` and `T.Epk × T.AeadCt × T.Ct`. -/
def decapQueryEquiv (T : XiphosTypes) : DecapQuery T ≃ T.Epk × T.AeadCt × T.Ct where
  toFun q := (q.epk, q.aeadCt, q.ctX)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv q := by cases q; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

/-- `Fintype` instance for `DecapQuery T` inherited from `decapQueryEquiv`. -/
@[instance_reducible] def instFintypeDecapQuery (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  Fintype.ofEquiv (T.Epk × T.AeadCt × T.Ct) (decapQueryEquiv T).symm

/-- Explicit bijection between `U12Outcome α` and `Unit ⊕ Unit ⊕ α`. -/
def u12OutcomeEquiv (α : Type) : U12Outcome α ≃ Unit ⊕ Unit ⊕ α where
  toFun
    | .botStage1 => Sum.inl ()
    | .botStage2 => Sum.inr (Sum.inl ())
    | .note val => Sum.inr (Sum.inr val)
  invFun
    | Sum.inl () => .botStage1
    | Sum.inr (Sum.inl ()) => .botStage2
    | Sum.inr (Sum.inr val) => .note val
  left_inv o := by cases o <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | (⟨⟩ | val) <;> rfl

/-- `Fintype` instance for `U12Outcome α` inherited from `u12OutcomeEquiv`. -/
@[instance_reducible] def instFintypeU12Outcome (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ α) (u12OutcomeEquiv α).symm

/-- Decoding maps converting `m`-bit oracle outputs (`BitVec m`) into the abstract range types
of `xiphosOracleSpec T`. -/
structure XiphosOracleCodec (T : XiphosTypes) (m : ℕ) where
  /-- Decode `BitVec m` into `T.Seed` (used by `H_div` and `H_fb`). -/
  toSeed : BitVec m → T.Seed
  /-- Decode `BitVec m` into `T.CtHash` (used by `H_ct`). -/
  toCtHash : BitVec m → T.CtHash
  /-- Decode `BitVec m` into `T.SharedSecret` (used by `H_ss`). -/
  toSharedSecret : BitVec m → T.SharedSecret
  /-- Decode `BitVec m` into `T.PkHash` (used by `H_pk`). -/
  toPkHash : BitVec m → T.PkHash
  /-- Decode `BitVec m` into `T.FoRand` (used by `H_FO`). -/
  toFoRand : BitVec m → T.FoRand
  /-- Decode `BitVec m` into `T.AeadKey` (used by `H_KDF`). -/
  toAeadKey : BitVec m → T.AeadKey

/-- Convert a 7-oracle bit-vector table family `H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)`
into `(xiphosOracleSpec T).Tables` via `codec`. -/
def XiphosOracleCodec.toTables {T : XiphosTypes} {m : ℕ} (codec : XiphosOracleCodec T m)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)) :
    (xiphosOracleSpec T).Tables
  | .H_div, x => codec.toSeed (H .H_div x)
  | .H_ct, x => codec.toCtHash (H .H_ct x)
  | .H_ss, x => codec.toSharedSecret (H .H_ss x)
  | .H_fb, x => codec.toSeed (H .H_fb x)
  | .H_pk, x => codec.toPkHash (H .H_pk x)
  | .H_FO, x => codec.toFoRand (H .H_FO x)
  | .H_KDF, x => codec.toAeadKey (H .H_KDF x)

end Xiphos.QROM
