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

Formalizes finite-dimensional multi-oracle quantum-classical adversaries that interleave
superposition XOR queries across a finite oracle family (specialized to Xiphos's seven oracles
`XiphosOracleId`) with `qD` adaptive classical decryption-oracle rounds, and lifts `O2H` and
`CompressedOracle` directly to this interactive setting.

## What is here

* **Multi-oracle registers and `InteractiveQAlg`**: `MultiReg`, `MultiTables`, `OtherTables`,
  `multiXorOracle`, `splitRegEquiv`, transcript-conditioned `InteractiveQAlg`,
  `runInteractiveQAlg`, `interactiveProb`, and probability bounds `[0, 1]`.
* **Deferred-measurement purification and generic `OracleRouter` folding**: `recordQueryUnitary`,
  `ctrlBlockUnitary`, `FlatStep`, `foldUnitaries`, and one unified `OracleRouter` compiler
  instantiated for both single-oracle (`projectToSingleOracle`) and two-oracle
  (`projectToTwoOracles`) exact projections.
* **Multi-oracle O2H and compressed-oracle lifting**: standard, semi-classical, hidden-fiber,
  hidden-prefix O2H lifts (plus averaged forms), purification equivalence, collision lift,
  no-collision projection disturbance, database-relation hit lift, and DFMS22 suffix extraction.
* **Adaptive `qD`-round classical-oracle hybrid telescoping**: `hybridClassicalOracle`,
  `roundDisagreeProb`, `hybrid_step_le_roundDisagreeProb`, `multi_round_disagree_prob_le`,
  `multi_round_bad_event_prob_le`, and `multi_round_uniform_bound_prob_le`.
* **Xiphos 7-oracle specialization**: `xiphosQDom`, `XiphosOracleCodec`, `decapQueryEquiv`, and
  `u12OutcomeEquiv`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security
open scoped InnerProductSpace

/-! ## Elementary finite-type, averaging, and Hilbert-space isomorphism utilities -/

/-- Build an involutive unitary operator from an involutive basis permutation `f`. -/
def involUnitary {α : Type*} (f : α → α) : QState α →ₗ[ℂ] QState α where
  toFun ψ := WithLp.toLp 2 fun x => ψ (f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation rule for `involUnitary f` on a basis state `x`. -/
@[simp] theorem involUnitary_apply {α : Type*} (f : α → α) (ψ : QState α) (x : α) :
    involUnitary f ψ x = ψ (f x) := rfl

private theorem involUnitary_isUnitary {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-- Swap `a` and `b`, fixing all other elements. -/
def swapVal {α : Type*} [DecidableEq α] (a b x : α) : α := Equiv.swap a b x

/-- `swapVal a b` maps `a` to `b`. -/
@[simp] theorem swapVal_left {α : Type*} [DecidableEq α] (a b : α) : swapVal a b a = b :=
  Equiv.swap_apply_left a b

/-- `swapVal a b` maps `b` to `a`. -/
@[simp] theorem swapVal_right {α : Type*} [DecidableEq α] (a b : α) : swapVal a b b = a :=
  Equiv.swap_apply_right a b

/-- `swapVal a b` is an involution on every element `x`. -/
theorem swapVal_involutive {α : Type*} [DecidableEq α] (a b x : α) :
    swapVal a b (swapVal a b x) = x := Equiv.swap_apply_self a b x

/-- Append `a` to a `Fin n`-indexed tuple, yielding a `Fin (n + 1)`-indexed tuple. -/
def snocFin {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun k => if h : k.val < n then f ⟨k.val, h⟩ else a

/-- Evaluating `snocFin f a` at `k.castSucc` yields `f k`. -/
@[simp] theorem snocFin_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) (k : Fin n) :
    snocFin f a k.castSucc = f k := by simp [snocFin, k.isLt]

/-- Evaluating `snocFin f a` at `Fin.last n` yields `a`. -/
@[simp] theorem snocFin_last {α : Type*} {n : ℕ} (f : Fin n → α) (a : α) :
    snocFin f a (Fin.last n) = a := by simp [snocFin]

/-- Bijection splitting `Fin (n + 1) → α` into its `Fin n` prefix and last entry. -/
def finSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun g := (fun k => g k.castSucc, g (Fin.last n))
  invFun p := snocFin p.1 p.2
  left_inv g := funext <| Fin.lastCases (by simp [snocFin]) (fun i => by simp [snocFin, i.isLt])
  right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (by simp)

/-- The average of a function bounded above by `B` on a nonempty finite type is at most `B`. -/
theorem avg_le_of_forall_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (B : ℝ)
    (hf : ∀ a : α, f a ≤ B) : (∑ a : α, f a) / (Fintype.card α : ℝ) ≤ B := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc ∑ a : α, f a ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => hf a
    _ = B * (Fintype.card α : ℝ) := by simp [Finset.sum_const, mul_comm]

/-- If `∀ a, |f a| ≤ B`, then the absolute value of the average of `f` is at most `B`. -/
theorem abs_avg_le_of_forall_abs_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (B : ℝ)
    (hf : ∀ a : α, |f a| ≤ B) : |(∑ a : α, f a) / (Fintype.card α : ℝ)| ≤ B := by
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le).trans
    (avg_le_of_forall_le (fun a => |f a|) B hf)

/-- Some element of a nonempty finite type attains at least the average of `f`. -/
theorem avg_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, (∑ x : α, f x) / (Fintype.card α : ℝ) ≤ f a := by
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset α) f Finset.univ_nonempty
  exact ⟨a, avg_le_of_forall_le f (f a) fun x => hmax x (Finset.mem_univ x)⟩

/-- Some element `a` bounds `|(∑ x, f x) / |α|| ≤ |f a|`. -/
theorem abs_avg_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, |(∑ x : α, f x) / (Fintype.card α : ℝ)| ≤ |f a| := by
  obtain ⟨a, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset α) (fun x => |f x|) Finset.univ_nonempty
  exact ⟨a, abs_avg_le_of_forall_abs_le f |f a| fun x => hmax x (Finset.mem_univ x)⟩

/-- Unitary basis-reindexing map induced by `e : α ≃ β`. -/
def equivUnitary {α β : Type*} (e : α ≃ β) : QState α →ₗ[ℂ] QState β where
  toFun ψ := WithLp.toLp 2 (fun b => ψ (e.symm b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinatewise evaluation of `equivUnitary e`. -/
@[simp] theorem equivUnitary_apply {α β : Type*} (e : α ≃ β) (ψ : QState α) (b : β) :
    equivUnitary e ψ b = ψ (e.symm b) := rfl

/-- `equivUnitary e.symm` is left inverse to `equivUnitary e`. -/
@[simp] theorem equivUnitary_symm_apply {α β : Type*} (e : α ≃ β) (ψ : QState α) :
    equivUnitary e.symm (equivUnitary e ψ) = ψ := by ext a; simp

/-- `equivUnitary e` is left inverse to `equivUnitary e.symm`. -/
@[simp] theorem equivUnitary_apply_symm {α β : Type*} (e : α ≃ β) (φ : QState β) :
    equivUnitary e (equivUnitary e.symm φ) = φ := by ext b; simp

/-- `equivUnitary e` preserves inner products. -/
theorem equivUnitary_inner {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ φ : QState α) : ⟪equivUnitary e ψ, equivUnitary e φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- `equivUnitary e` preserves norms. -/
theorem equivUnitary_norm_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (ψ : QState α) :
    ‖equivUnitary e ψ‖ = ‖ψ‖ := by
  have hsq : ‖equivUnitary e ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), equivUnitary_inner]
  nlinarith [norm_nonneg (equivUnitary e ψ), norm_nonneg ψ]

/-- Conjugate operator `U` along a basis equivalence `e : α ≃ β`. -/
def conjUnitary {α β : Type*} (e : α ≃ β) (U : QState α →ₗ[ℂ] QState α) :
    QState β →ₗ[ℂ] QState β :=
  (equivUnitary e).comp (U.comp (equivUnitary e.symm))

/-- Conjugating a unitary operator along `e` preserves unitarity. -/
theorem conjUnitary_isUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {U : QState α →ₗ[ℂ] QState α} (hU : IsUnitary U) : IsUnitary (conjUnitary e U) :=
  fun ψ φ => by
    show ⟪equivUnitary e (U (equivUnitary e.symm ψ)),
      equivUnitary e (U (equivUnitary e.symm φ))⟫_ℂ = ⟪ψ, φ⟫_ℂ
    rw [equivUnitary_inner, hU, equivUnitary_inner]

/-- Conjugating an orthogonal projector along `e` preserves `IsProj`. -/
theorem conjUnitary_isProj {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {P : QState α →ₗ[ℂ] QState α} (hP : IsProj P) : IsProj (conjUnitary e P) := by
  refine ⟨LinearMap.ext fun φ => ?_, fun ψ φ => ?_⟩
  · show equivUnitary e (P (equivUnitary e.symm (equivUnitary e (P (equivUnitary e.symm φ))))) =
      equivUnitary e (P (equivUnitary e.symm φ))
    rw [equivUnitary_symm_apply, hP.idem]
  · calc ⟪conjUnitary e P ψ, φ⟫_ℂ
        = ⟪equivUnitary e (P (equivUnitary e.symm ψ)),
            equivUnitary e (equivUnitary e.symm φ)⟫_ℂ := by rw [equivUnitary_apply_symm]; rfl
      _ = ⟪P (equivUnitary e.symm ψ), equivUnitary e.symm φ⟫_ℂ := equivUnitary_inner e _ _
      _ = ⟪equivUnitary e.symm ψ, P (equivUnitary e.symm φ)⟫_ℂ := hP.selfAdjoint _ _
      _ = ⟪equivUnitary e (equivUnitary e.symm ψ),
            equivUnitary e (P (equivUnitary e.symm φ))⟫_ℂ := (equivUnitary_inner e _ _).symm
      _ = ⟪ψ, conjUnitary e P φ⟫_ℂ := by rw [equivUnitary_apply_symm]; rfl

/-- Conjugation by `equivUnitary e` preserves `measProb`. -/
theorem measProb_conjUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : QState α →ₗ[ℂ] QState α) (ψ : QState α) :
    measProb (conjUnitary e P) (equivUnitary e ψ) = measProb P ψ := by
  unfold measProb conjUnitary
  simp only [LinearMap.comp_apply, equivUnitary_symm_apply]
  rw [equivUnitary_norm_eq]

/-- Block-diagonal controlled operator applying `U r` on each fiber `r : R`. -/
def ctrlFiberOp {S R : Type*} (U : R → (QState S →ₗ[ℂ] QState S)) :
    QState (S × R) →ₗ[ℂ] QState (S × R) where
  toFun ψ := WithLp.toLp 2 fun p => U p.2 (WithLp.toLp 2 fun s => ψ (s, p.2)) p.1
  map_add' ψ φ := by
    ext ⟨s, r⟩
    change U r ((WithLp.toLp 2 fun s' => ψ (s', r)) + (WithLp.toLp 2 fun s' => φ (s', r))) s = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨s, r⟩
    change U r (c • (WithLp.toLp 2 fun s' => ψ (s', r))) s = _
    rw [map_smul]; rfl

/-- Coordinatewise formula for `ctrlFiberOp U`. -/
theorem ctrlFiberOp_apply {S R : Type*} (U : R → (QState S →ₗ[ℂ] QState S))
    (ψ : QState (S × R)) (s : S) (r : R) :
    ctrlFiberOp U ψ (s, r) = U r (WithLp.toLp 2 fun s' => ψ (s', r)) s := rfl

/-- `ctrlFiberOp U` is unitary when every fiber operator `U r` is unitary. -/
theorem ctrlFiberOp_isUnitary {S R : Type*} [Fintype S] [Fintype R]
    {U : R → (QState S →ₗ[ℂ] QState S)} (hU : ∀ r, IsUnitary (U r)) : IsUnitary (ctrlFiberOp U) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  simpa [QState.inner_eq_sum, ctrlFiberOp_apply] using
    hU r (WithLp.toLp 2 fun s => ψ (s, r)) (WithLp.toLp 2 fun s => φ (s, r))

/-- `ctrlFiberOp P` is an orthogonal projector when every fiber operator `P r` is one. -/
theorem ctrlFiberOp_isProj {S R : Type*} [Fintype S] [Fintype R]
    {P : R → (QState S →ₗ[ℂ] QState S)} (hP : ∀ r, IsProj (P r)) : IsProj (ctrlFiberOp P) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ ⟨s, r⟩
    change P r (P r (WithLp.toLp 2 fun s'' => ψ (s'', r))) s = _
    rw [(hP r).idem]; rfl
  · simp only [QState.inner_eq_sum]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [QState.inner_eq_sum, ctrlFiberOp_apply] using
      (hP r).selfAdjoint (WithLp.toLp 2 fun s => ψ (s, r)) (WithLp.toLp 2 fun s => φ (s, r))

/-- Lift an operator `U` on `QState S` to the left factor of `QState (S × R)`. -/
def liftLeft {S R : Type*} (U : QState S →ₗ[ℂ] QState S) :
    QState (S × R) →ₗ[ℂ] QState (S × R) := ctrlFiberOp fun _ => U

/-- Coordinatewise formula for `liftLeft U`. -/
theorem liftLeft_apply {S R : Type*} (U : QState S →ₗ[ℂ] QState S) (ψ : QState (S × R))
    (s : S) (r : R) : liftLeft U ψ (s, r) = U (WithLp.toLp 2 fun s' => ψ (s', r)) s := rfl

/-- Lifting a unitary operator to `S × R` preserves unitarity. -/
theorem liftLeft_isUnitary {S R : Type*} [Fintype S] [Fintype R]
    {U : QState S →ₗ[ℂ] QState S} (hU : IsUnitary U) : IsUnitary (liftLeft (R := R) U) :=
  ctrlFiberOp_isUnitary fun _ => hU

/-! ## Multi-oracle register space and superposition XOR oracle family -/

/-- Product basis of a multi-oracle adversary: one `(query, answer)` pair per oracle plus `W`. -/
abbrev MultiReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W : Type) :=
  ((i : ι) → dom i × BitVec (outBits i)) × W

/-- Complement of oracle `i`'s register inside `MultiReg`. -/
abbrev RestReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W : Type) (i : ι) :=
  ((j : {j : ι // j ≠ i}) → dom j.1 × BitVec (outBits j.1)) × W

/-- Full family of bit-vector random-oracle tables. -/
abbrev MultiTables (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) :=
  (i : ι) → (dom i → BitVec (outBits i))

/-- All random-oracle tables except oracle `i`. -/
abbrev OtherTables (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) (i : ι) :=
  (j : {j : ι // j ≠ i}) → (dom j.1 → BitVec (outBits j.1))

/-- Drop oracle `i` from a full table family. -/
def dropOracle {ι : Type} {dom : ι → Type} {outBits : ι → ℕ}
    (H : MultiTables ι dom outBits) (i : ι) : OtherTables ι dom outBits i := fun j => H j.1

/-- Merge `H_rest` with a table `H_i` for oracle `i`. -/
def mergeTables {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i)) :
    MultiTables ι dom outBits := fun j => if h : j = i then h ▸ H_i else H_rest ⟨j, h⟩

/-- Evaluating `mergeTables i H_rest H_i` at `i` returns `H_i`. -/
@[simp] theorem mergeTables_self {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i)) :
    mergeTables i H_rest H_i i = H_i := by simp [mergeTables]

/-- Evaluating `mergeTables i H_rest H_i` at `j ≠ i` returns `H_rest ⟨j, h⟩`. -/
@[simp] theorem mergeTables_ne {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i j : ι} (h : j ≠ i) (H_rest : OtherTables ι dom outBits i)
    (H_i : dom i → BitVec (outBits i)) : mergeTables i H_rest H_i j = H_rest ⟨j, h⟩ := by
  simp [mergeTables, h]

/-- Merging `dropOracle H i` with `H i` recovers `H`. -/
@[simp] theorem mergeTables_dropOracle {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} (H : MultiTables ι dom outBits) (i : ι) :
    mergeTables i (dropOracle H i) (H i) = H := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [h, dropOracle]

/-- Dropping `i` from `mergeTables i H_rest H_i` recovers `H_rest`. -/
@[simp] theorem dropOracle_mergeTables {ι : Type} [DecidableEq ι] {dom : ι → Type}
    {outBits : ι → ℕ} (i : ι) (H_rest : OtherTables ι dom outBits i)
    (H_i : dom i → BitVec (outBits i)) : dropOracle (mergeTables i H_rest H_i) i = H_rest := by
  funext ⟨j, hne⟩; simp [dropOracle, hne]

/-- Bijection splitting `MultiTables` into `OtherTables` and oracle `i`'s table. -/
def tablesSplitEquiv {ι : Type} [DecidableEq ι] (dom : ι → Type) (outBits : ι → ℕ) (i : ι) :
    MultiTables ι dom outBits ≃ OtherTables ι dom outBits i × (dom i → BitVec (outBits i)) where
  toFun H := (dropOracle H i, H i)
  invFun p := mergeTables i p.1 p.2
  left_inv H := mergeTables_dropOracle H i
  right_inv p := Prod.ext (dropOracle_mergeTables i p.1 p.2) (mergeTables_self i p.1 p.2)

/-- Superposition bitwise-XOR oracle `O_{H_i}` acting on oracle `i`'s register inside `MultiReg`. -/
def multiXorOracle {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (i : ι) (H_i : dom i → BitVec (outBits i)) :
    QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W) :=
  involUnitary fun t => (Function.update t.1 i ((t.1 i).1, (t.1 i).2 ^^^ H_i (t.1 i).1), t.2)

/-- Evaluation rule for `multiXorOracle i H_i` on a basis state `(reg, w)`. -/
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
  ext ψ ⟨reg, w⟩; simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]

/-- `multiXorOracle i H_i` is unitary on `QState (MultiReg dom outBits W)`. -/
theorem multiXorOracle_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (i : ι) (H_i : dom i → BitVec (outBits i)) : IsUnitary (multiXorOracle (W := W) i H_i) :=
  involUnitary_isUnitary fun ⟨_, _⟩ => by simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]

/-- Bijection isolating oracle `i`'s `(query, answer)` pair from `RestReg`. -/
def splitRegEquiv {ι : Type} [DecidableEq ι] (dom : ι → Type) (outBits : ι → ℕ) (W : Type)
    (i : ι) : MultiReg dom outBits W ≃ dom i × BitVec (outBits i) × RestReg dom outBits W i where
  toFun t := ((t.1 i).1, (t.1 i).2, (fun j => t.1 j.1, t.2))
  invFun p := (fun j => if h : j = i then h ▸ (p.1, p.2.1) else p.2.2.1 ⟨j, h⟩, p.2.2.2)
  left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun j => by by_cases h : j = i <;> [subst h; skip] <;> simp [*]) rfl
  right_inv := fun ⟨_, _, _, _⟩ => Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (funext fun ⟨_, h⟩ => by simp [h]) rfl))

/-- `splitRegEquiv` intertwines `multiXorOracle i H_i` with single-oracle `bitVecXorOracle H_i`. -/
theorem equivUnitary_splitReg_multiXorOracle {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W : Type} (i : ι) (H_i : dom i → BitVec (outBits i))
    (ψ : QState (MultiReg dom outBits W)) :
    equivUnitary (splitRegEquiv dom outBits W i) (multiXorOracle i H_i ψ) =
      bitVecXorOracle H_i (equivUnitary (splitRegEquiv dom outBits W i) ψ) := by
  ext ⟨x, y, rest, w⟩
  simp only [equivUnitary_apply, multiXorOracle_apply, bitVecXorOracle_apply, splitRegEquiv,
    Equiv.coe_fn_symm_mk, ↓reduceDIte]
  exact congrArg ψ (Prod.ext (funext fun j => by by_cases h : j = i <;> [subst h; skip] <;> simp [*]) rfl)

/-! ## Interactive multi-oracle quantum-classical adversaries (`InteractiveQAlg`) -/

/-- Classical transcript of the first `r` adaptive `(query, response)` pairs. -/
abbrev Transcript (Q Resp : Type) (r : ℕ) := Fin r → Q × Resp

/-- Pair queries `qs : Fin r → Q` with responses from `O_dec`. -/
def realizeTranscript {Q Resp : Type} {qD r : ℕ} (hr : r ≤ qD)
    (O_dec : Fin qD → Q → Resp) (qs : Fin r → Q) : Transcript Q Resp r :=
  fun k => (qs k, O_dec ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩ (qs k))

/-- Total superposition queries to oracle `i` across all `qD + 1` blocks of `sched`. -/
def totalQueryCount {ι : Type} [DecidableEq ι] {qD : ℕ}
    (sched : Fin (qD + 1) → List ι) (i : ι) : ℕ :=
  ∑ r : Fin (qD + 1), (sched r).count i

/-- Interactive multi-oracle quantum-classical adversary making `qD` adaptive classical queries
interleaved with `qD + 1` quantum query blocks over `MultiReg dom outBits W`. -/
structure InteractiveQAlg (ι : Type) [Fintype ι] [DecidableEq ι]
    (dom : ι → Type) [∀ i, Fintype (dom i)] [∀ i, DecidableEq (dom i)]
    (outBits : ι → ℕ) (W Q Resp : Type)
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    (qD : ℕ) where
  /-- Initial quantum state before block `0`. -/
  initState : QState (MultiReg dom outBits W)
  /-- Unit-norm certificate for `initState`. -/
  initState_norm : ‖initState‖ = 1
  /-- Oracle query schedule per block. -/
  sched : Fin (qD + 1) → List ι
  /-- Classically-controlled block unitaries conditioned on prior transcript. -/
  blockUnitaries : (r : Fin (qD + 1)) → Transcript Q Resp r.val →
    Fin ((sched r).length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  /-- Every block transition operator is unitary. -/
  blockUnitaries_unitary : ∀ r τ k, IsUnitary (blockUnitaries r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtract : Fin qD → MultiReg dom outBits W → Q
  /-- Final output projector conditioned on the full transcript. -/
  outProj : Transcript Q Resp qD →
    (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  /-- Every output projector is orthogonal. -/
  outProj_isProj : ∀ τ, IsProj (outProj τ)

/-- Trivial `0`-query interactive adversary witness. -/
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

/-- Auxiliary recursion for a quantum query block along prefix `n ≤ L.length`. -/
def runBlockOpAux {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    (n : ℕ) → n ≤ L.length →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))
  | 0, _ => U ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, hn =>
      (U ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
        ((multiXorOracle L[n] (H L[n])).comp (runBlockOpAux H L U n (Nat.le_of_succ_le hn)))

/-- Unitary evolution operator of a single quantum block `L`. -/
def runBlockOp {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ} {W : Type}
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W))) :
    QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W) :=
  runBlockOpAux H L U L.length (le_refl L.length)

/-- Every prefix of `runBlockOpAux` is unitary. -/
theorem runBlockOpAux_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (hU : ∀ k, IsUnitary (U k)) :
    ∀ (n : ℕ) (hn : n ≤ L.length), IsUnitary (runBlockOpAux H L U n hn)
  | 0, _ => hU _
  | n + 1, hn =>
    (hU _).comp ((multiXorOracle_isUnitary _ _).comp
      (runBlockOpAux_isUnitary H L U hU n (Nat.le_of_succ_le hn)))

/-- `runBlockOp H L U` is unitary whenever all `U k` are unitary. -/
theorem runBlockOp_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W : Type} [Fintype W]
    (H : MultiTables ι dom outBits) (L : List ι)
    (U : Fin (L.length + 1) →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (hU : ∀ k, IsUnitary (U k)) : IsUnitary (runBlockOp H L U) :=
  runBlockOpAux_isUnitary H L U hU L.length (le_refl L.length)

section Execution

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)

/-- Unnormalized post-measurement state of `A` after block `r` on query history `qs`. -/
def branchStateAux : (r : ℕ) → (hr : r ≤ qD) → (Fin r → Q) → QState (MultiReg dom outBits W)
  | 0, _, _ =>
      runBlockOp H (A.sched ⟨0, Nat.zero_lt_succ qD⟩)
        (A.blockUnitaries ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) A.initState
  | r + 1, hr, qs =>
      runBlockOp H (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
        (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
        (coordProj {s | A.queryExtract ⟨r, hr⟩ s = qs (Fin.last r)}
          (branchStateAux r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)))

/-- Final unnormalized branch state of `A` after all `qD` classical rounds. -/
def runInteractiveQAlg (qs : Fin qD → Q) : QState (MultiReg dom outBits W) :=
  branchStateAux A H O_dec qD (le_refl qD) qs

/-- Fiber norm-squared conservation for one step of `branchStateAux`. -/
private theorem branchStateAux_succ_norm_sq {r : ℕ} (hr : r + 1 ≤ qD)
    (qsPrev : Fin r → Q) (qLast : Q) :
    ‖branchStateAux A H O_dec (r + 1) hr (snocFin qsPrev qLast)‖ ^ 2 =
      ‖coordProj {s | A.queryExtract ⟨r, hr⟩ s = qLast}
        (branchStateAux A H O_dec r (Nat.le_of_succ_le hr) qsPrev)‖ ^ 2 := by
  dsimp only [branchStateAux]
  rw [(runBlockOp_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq]
  have hprev : (fun k : Fin r => snocFin qsPrev qLast k.castSucc) = qsPrev := funext fun _ => by simp
  rw [hprev, snocFin_last]

/-- Conservation of total probability mass across all query histories after `r` rounds. -/
theorem sum_norm_sq_branchStateAux : ∀ (r : ℕ) (hr : r ≤ qD),
    ∑ qs : Fin r → Q, ‖branchStateAux A H O_dec r hr qs‖ ^ 2 = 1
  | 0, _ => by
    have huniq : (Finset.univ : Finset (Fin 0 → Q)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact funext fun k => Fin.elim0 k
    rw [huniq, Finset.sum_singleton]
    exact ((runBlockOp_isUnitary H _ _ (A.blockUnitaries_unitary _ _)).norm_sq_eq A.initState).trans
      (by rw [A.initState_norm, one_pow])
  | r + 1, hr => by
    rw [Fintype.sum_equiv (finSuccEquiv Q r) _
      (fun p => ‖branchStateAux A H O_dec (r + 1) hr (snocFin p.1 p.2)‖ ^ 2)
      (fun qs => by simp only [finSuccEquiv, Equiv.coe_fn_mk,
        show snocFin (fun k : Fin r => qs k.castSucc) (qs (Fin.last r)) = qs from
          (finSuccEquiv Q r).left_inv qs]),
      Fintype.sum_prod_type]
    simp_rw [branchStateAux_succ_norm_sq, sum_norm_sq_coordProj_fiber]
    exact sum_norm_sq_branchStateAux r (Nat.le_of_succ_le hr)

/-- Total acceptance probability of `A` against `H` and classical oracle `O_dec`. -/
noncomputable def interactiveProb : ℝ :=
  ∑ qs : Fin qD → Q,
    measProb (A.outProj (realizeTranscript (le_refl qD) O_dec qs))
      (runInteractiveQAlg A H O_dec qs)

/-- `interactiveProb` is always nonnegative. -/
theorem interactiveProb_nonneg : 0 ≤ interactiveProb A H O_dec :=
  Finset.sum_nonneg fun _ _ => measProb_nonneg _ _

/-- `interactiveProb` never exceeds `1`. -/
theorem interactiveProb_le_one : interactiveProb A H O_dec ≤ 1 :=
  (Finset.sum_le_sum fun _ _ => (A.outProj_isProj _).norm_sq_le _).trans_eq
    (sum_norm_sq_branchStateAux A H O_dec qD (le_refl qD))

/-! ## Deferred-measurement purification -/

/-- Purified Hilbert-space basis: `MultiReg` paired with a `qD`-slot query record register. -/
abbrev PurifiedReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD : ℕ) :=
  MultiReg dom outBits W × (Fin qD → Option Q)

/-- Involutive unitary recording `extract s` into slot `r` by swapping `none ↔ some (extract s)`. -/
def recordQueryUnitary {S Q : Type*} [DecidableEq Q] {qD : ℕ} (extract : S → Q) (r : Fin qD) :
    QState (S × (Fin qD → Option Q)) →ₗ[ℂ] QState (S × (Fin qD → Option Q)) :=
  involUnitary fun p => (p.1, Function.update p.2 r (swapVal none (some (extract p.1)) (p.2 r)))

/-- Evaluation rule for `recordQueryUnitary` on a basis state `(s, rec)`. -/
@[simp] theorem recordQueryUnitary_apply {S Q : Type*} [DecidableEq Q] {qD : ℕ}
    (extract : S → Q) (r : Fin qD) (ψ : QState (S × (Fin qD → Option Q)))
    (s : S) (rec : Fin qD → Option Q) :
    recordQueryUnitary extract r ψ (s, rec) =
      ψ (s, Function.update rec r (swapVal none (some (extract s)) (rec r))) := rfl

/-- `recordQueryUnitary` is unitary because `swapVal none (some (extract s))` permutes slot `r`. -/
theorem recordQueryUnitary_isUnitary {S Q : Type*} [Fintype S] [Fintype Q] [DecidableEq Q]
    {qD : ℕ} (extract : S → Q) (r : Fin qD) : IsUnitary (recordQueryUnitary extract r) :=
  involUnitary_isUnitary fun ⟨_, _⟩ => by simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Record register holding `some (qs k)` for `k < r` and `none` for `k ≥ r`. -/
def partialRecord {Q : Type*} {qD r : ℕ} (qs : Fin r → Q) : Fin qD → Option Q :=
  fun j => if h : j.val < r then some (qs ⟨j.val, h⟩) else none

/-- Read the first `r` slots when all `k < r` are populated. -/
def readPrefix? {Q : Type*} {qD r : ℕ} (hr : r ≤ qD) (rec : Fin qD → Option Q) :
    Option (Fin r → Q) :=
  if h : ∀ k : Fin r, (rec ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome then
    some (fun k => Option.get _ (h k))
  else none

/-- Reading the `r`-prefix of `partialRecord qs` recovers `qs`. -/
@[simp] theorem readPrefix_partialRecord {Q : Type*} {qD r : ℕ} (hr : r ≤ qD) (qs : Fin r → Q) :
    readPrefix? hr (partialRecord (qD := qD) qs) = some qs := by
  have hsome : ∀ k : Fin r,
      (partialRecord (qD := qD) qs ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome :=
    fun k => by simp [partialRecord, k.isLt]
  unfold readPrefix?; rw [dite_eq_left hsome]; congr 1; funext k; simp [partialRecord, k.isLt]

/-- Purified initial state `A.initState ⊗ |fun _ => none⟩`. -/
def purifiedInit : QState (PurifiedReg dom outBits W Q qD) :=
  WithLp.toLp 2 fun p => if p.2 = (fun _ => none) then A.initState p.1 else 0

/-- `purifiedInit A` has unit norm. -/
theorem norm_purifiedInit : ‖purifiedInit A‖ = 1 := by
  have hsq : ‖purifiedInit A‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type_right,
      Finset.sum_eq_single (fun _ : Fin qD => (none : Option Q))]
    · simp only [purifiedInit, ↓reduceIte]; rw [← QState.norm_sq_eq, A.initState_norm, one_pow]
    · intro rec _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [purifiedInit, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (purifiedInit A)]

/-- Classically-controlled unitary for transition `k` of block `r`. -/
def ctrlBlockUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD) :=
  ctrlFiberOp fun rec =>
    match readPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => LinearMap.id
    | some qs => A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs) k

/-- Every `ctrlBlockUnitary` is unitary. -/
theorem ctrlBlockUnitary_isUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    IsUnitary (ctrlBlockUnitary A O_dec r k) :=
  ctrlFiberOp_isUnitary fun rec => by
    cases readPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => exact IsUnitary.id
    | some _ => exact A.blockUnitaries_unitary r _ k

/-- Deferred-measurement final output projector on `PurifiedReg`. -/
def purifiedOutProj :
    QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD) :=
  ctrlFiberOp fun rec =>
    match readPrefix? (le_refl qD) rec with
    | none => 0
    | some qs => A.outProj (realizeTranscript (le_refl qD) O_dec qs)

/-- `purifiedOutProj A O_dec` is an orthogonal projector. -/
theorem purifiedOutProj_isProj : IsProj (purifiedOutProj A O_dec) :=
  ctrlFiberOp_isProj fun rec => by
    cases readPrefix? (le_refl qD) rec with
    | none => exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩
    | some _ => exact A.outProj_isProj _

/-- Auxiliary recursion for purified block `r` evolution. -/
def purifiedBlockOpAux (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length →
      (QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD))
  | 0, _ => ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩
  | n + 1, hn =>
      (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
        ((liftLeft (multiXorOracle (A.sched r)[n] (H (A.sched r)[n]))).comp
          (purifiedBlockOpAux r n (Nat.le_of_succ_le hn)))

/-- Purified unitary evolution operator of block `r`. -/
def purifiedBlockOp (r : Fin (qD + 1)) :
    QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD) :=
  purifiedBlockOpAux A H O_dec r (A.sched r).length (le_refl _)

/-- On a record with populated `r`-prefix `qs`, `purifiedBlockOpAux` matches `runBlockOpAux`. -/
theorem purifiedBlockOpAux_apply_partial (r : Fin (qD + 1)) (rec : Fin qD → Option Q)
    (qs : Fin r.val → Q) (hread : readPrefix? (Nat.le_of_lt_succ r.isLt) rec = some qs)
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (s : MultiReg dom outBits W),
      purifiedBlockOpAux A H O_dec r n hn ψ (s, rec) =
        runBlockOpAux H (A.sched r)
          (A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs)) n hn
          (WithLp.toLp 2 fun s' => ψ (s', rec)) s
  | 0, _, _ => by simp [purifiedBlockOpAux, runBlockOpAux, ctrlBlockUnitary, ctrlFiberOp_apply, hread]
  | n + 1, hn, s => by
    simp only [purifiedBlockOpAux, runBlockOpAux, LinearMap.comp_apply, ctrlBlockUnitary,
      ctrlFiberOp_apply, hread]
    refine congrArg (fun v : QState (MultiReg dom outBits W) =>
      A.blockUnitaries r (realizeTranscript (Nat.le_of_lt_succ r.isLt) O_dec qs)
        ⟨n + 1, Nat.lt_succ_of_le hn⟩ v s) ?_
    ext s'; rw [liftLeft_apply]
    refine congrArg (fun v : QState (MultiReg dom outBits W) =>
      multiXorOracle (A.sched r)[n] (H (A.sched r)[n]) v s') ?_
    ext s''
    exact purifiedBlockOpAux_apply_partial r rec qs hread ψ n (Nat.le_of_succ_le hn) s''

/-- `purifiedBlockOpAux` preserves zero fibers. -/
theorem purifiedBlockOpAux_apply_zero_fiber (r : Fin (qD + 1)) (rec : Fin qD → Option Q)
    (ψ : QState (PurifiedReg dom outBits W Q qD)) (hzero : ∀ s, ψ (s, rec) = 0) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (s : MultiReg dom outBits W),
      purifiedBlockOpAux A H O_dec r n hn ψ (s, rec) = 0
  | 0, _, _ => by
    have hv : (WithLp.toLp 2 fun s' => ψ (s', rec)) = 0 := by ext s'; exact hzero s'
    simp only [purifiedBlockOpAux, ctrlBlockUnitary, ctrlFiberOp_apply, hv, map_zero]; rfl
  | n + 1, hn, _ => by
    have hv1 : (WithLp.toLp 2 fun s' =>
        purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn) ψ (s', rec)) = 0 := by
      ext s'; exact purifiedBlockOpAux_apply_zero_fiber r rec ψ hzero n (Nat.le_of_succ_le hn) s'
    have hv2 : (WithLp.toLp 2 fun s' =>
        liftLeft (multiXorOracle (A.sched r)[n] (H (A.sched r)[n]))
          (purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn) ψ) (s', rec)) = 0 := by
      ext s'; rw [liftLeft_apply, hv1, map_zero]
    simp only [purifiedBlockOpAux, LinearMap.comp_apply, ctrlBlockUnitary, ctrlFiberOp_apply, hv2,
      map_zero]; rfl

/-- Purified state of `A` immediately after block `r`. -/
def purifiedStateAt : (r : ℕ) → r ≤ qD → QState (PurifiedReg dom outBits W Q qD)
  | 0, _ => purifiedBlockOp A H O_dec ⟨0, Nat.zero_lt_succ qD⟩ (purifiedInit A)
  | r + 1, hr =>
      purifiedBlockOp A H O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩
        (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩
          (purifiedStateAt r (Nat.le_of_succ_le hr)))

/-- Final purified state after all `qD` classical rounds. -/
def purifiedFinalState : QState (PurifiedReg dom outBits W Q qD) :=
  purifiedStateAt A H O_dec qD (le_refl qD)

/-- **Deferred-measurement fiber correspondence.** `purifiedStateAt` is supported on
`partialRecord qs` where it equals `branchStateAux` identically. -/
theorem purifiedStateAt_eq_branchState : ∀ (r : ℕ) (hr : r ≤ qD),
    (∀ (qs : Fin r → Q) (s : MultiReg dom outBits W),
      purifiedStateAt A H O_dec r hr (s, partialRecord qs) =
        branchStateAux A H O_dec r hr qs s) ∧
    (∀ (rec : Fin qD → Option Q), (¬ ∃ qs : Fin r → Q, rec = partialRecord qs) →
      ∀ s : MultiReg dom outBits W, purifiedStateAt A H O_dec r hr (s, rec) = 0)
  | 0, hr => by
    have hnone : ∀ qs : Fin 0 → Q, partialRecord (qD := qD) qs = fun _ => none :=
      fun _ => funext fun _ => by simp [partialRecord]
    refine ⟨fun qs s => ?_, fun rec hnot s =>
      purifiedBlockOpAux_apply_zero_fiber A H O_dec ⟨0, Nat.zero_lt_succ qD⟩ rec (purifiedInit A)
        (fun _ => by simp [purifiedInit, show rec ≠ fun _ => none from fun h => hnot ⟨Fin.elim0, by rw [h, hnone]⟩]) _ _ s⟩
    have hqs0 : qs = Fin.elim0 := funext fun k => Fin.elim0 k
    subst hqs0
    dsimp only [purifiedStateAt, purifiedBlockOp, branchStateAux, runBlockOp]
    rw [purifiedBlockOpAux_apply_partial A H O_dec ⟨0, Nat.zero_lt_succ qD⟩ _ _
      (readPrefix_partialRecord (Nat.zero_le qD) Fin.elim0)]
    have hinit : (WithLp.toLp 2 fun s' => purifiedInit A (s', partialRecord Fin.elim0)) = A.initState := by
      ext s'; simp [purifiedInit, hnone]
    have hτ : realizeTranscript (Nat.zero_le qD) O_dec (Fin.elim0 : Fin 0 → Q) = Fin.elim0 :=
      funext fun k => Fin.elim0 k
    rw [hinit, hτ]
  | r + 1, hr => by
    obtain ⟨ih_eq, ih_zero⟩ := purifiedStateAt_eq_branchState r (Nat.le_of_succ_le hr)
    have hupd : ∀ (qsPrev : Fin r → Q) (qLast : Q) (s : MultiReg dom outBits W),
        recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩
          (purifiedStateAt A H O_dec r (Nat.le_of_succ_le hr))
          (s, partialRecord (snocFin qsPrev qLast)) =
        coordProj {s' | A.queryExtract ⟨r, hr⟩ s' = qLast}
          (branchStateAux A H O_dec r (Nat.le_of_succ_le hr) qsPrev) s := by
      intro qsPrev qLast s
      rw [recordQueryUnitary_apply, show partialRecord (qD := qD) (snocFin qsPrev qLast) ⟨r, hr⟩ = some qLast by simp [partialRecord, snocFin]]
      by_cases hq : A.queryExtract ⟨r, hr⟩ s = qLast
      · rw [hq, swapVal_right]
        have hrec : Function.update (partialRecord (qD := qD) (snocFin qsPrev qLast)) ⟨r, hr⟩ none =
            partialRecord qsPrev := funext fun j => by
          by_cases hj : j = ⟨r, hr⟩
          · subst hj; simp [partialRecord]
          · rw [Function.update_of_ne hj]
            have hne : j.val ≠ r := fun e => hj (Fin.ext e)
            by_cases hlt : j.val < r <;> simp [partialRecord, hlt, snocFin,
              show j.val < r + 1 ↔ j.val < r by omega]
        rw [hrec, ih_eq qsPrev s]; simp [coordProj_apply, hq]
      · have hsw : swapVal none (some (A.queryExtract ⟨r, hr⟩ s)) (some qLast) = some qLast := by
          exact Equiv.swap_apply_of_ne_of_ne (by simp)
            (fun e => hq (Option.some.inj e).symm)
        rw [hsw]; simp only [coordProj_apply, Set.mem_ofPred_eq, hq, ↓reduceIte]
        exact ih_zero _ (fun ⟨_, hqs'⟩ => by have := congrFun hqs' ⟨r, hr⟩; simp [partialRecord] at this) s
    refine ⟨fun qs s => ?_, fun rec hnot s => ?_⟩
    · dsimp only [purifiedStateAt, purifiedBlockOp, branchStateAux, runBlockOp]
      rw [purifiedBlockOpAux_apply_partial A H O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ qs
        (readPrefix_partialRecord hr qs)]
      refine congrArg (fun v : QState (MultiReg dom outBits W) =>
        runBlockOpAux H (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
          (A.blockUnitaries ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_dec qs))
          _ _ v s) ?_
      ext s'
      conv_lhs => rw [((finSuccEquiv Q r).left_inv qs).symm]
      exact hupd (fun k => qs k.castSucc) (qs (Fin.last r)) s'
    · refine purifiedBlockOpAux_apply_zero_fiber A H O_dec ⟨r + 1, Nat.lt_succ_of_le hr⟩ rec _
        (fun s' => ?_) _ _ s
      rw [recordQueryUnitary_apply]
      refine ih_zero _ (fun ⟨qsPrev, hprev⟩ => ?_) s'
      have hslot : swapVal none (some (A.queryExtract ⟨r, hr⟩ s')) (rec ⟨r, hr⟩) = none := by
        simpa [partialRecord] using congrFun hprev ⟨r, hr⟩
      have hrec_r : rec ⟨r, hr⟩ = some (A.queryExtract ⟨r, hr⟩ s') := by
        have := congrArg (swapVal none (some (A.queryExtract ⟨r, hr⟩ s'))) hslot
        rwa [swapVal_involutive, swapVal_left] at this
      apply hnot; refine ⟨snocFin qsPrev (A.queryExtract ⟨r, hr⟩ s'), funext fun j => ?_⟩
      by_cases hj : j = ⟨r, hr⟩
      · subst hj; simp [partialRecord, snocFin, hrec_r]
      · have h1 := (Function.update_of_ne hj _ _).symm.trans (congrFun hprev j)
        have hne : j.val ≠ r := fun e => hj (Fin.ext e)
        rw [h1]; by_cases hlt : j.val < r <;> simp [partialRecord, hlt, snocFin,
          show j.val < r + 1 ↔ j.val < r by omega]

/-- **Deferred-measurement exact probability equivalence.** -/
theorem measProb_purified_eq_interactiveProb :
    measProb (purifiedOutProj A O_dec) (purifiedFinalState A H O_dec) =
      interactiveProb A H O_dec := by
  obtain ⟨h_eq, h_zero⟩ := purifiedStateAt_eq_branchState A H O_dec qD (le_refl qD)
  unfold measProb interactiveProb purifiedFinalState
  rw [QState.norm_sq_eq, Fintype.sum_prod_type_right,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun rec : Fin qD → Option Q => ∃ qs : Fin qD → Q, rec = partialRecord qs)]
  have hrest0 :
      ∑ rec ∈ Finset.univ.filter (fun rec : Fin qD → Option Q =>
          ¬ ∃ qs : Fin qD → Q, rec = partialRecord qs),
        ∑ s : MultiReg dom outBits W,
          ‖purifiedOutProj A O_dec (purifiedStateAt A H O_dec qD (le_refl qD)) (s, rec)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun _ _ => by
      have hfib : (WithLp.toLp 2 fun s' =>
          purifiedStateAt A H O_dec qD (le_refl qD) (s', rec)) = 0 := by
        ext s'; exact h_zero rec (Finset.mem_filter.mp hrec).2 s'
      simp [purifiedOutProj, ctrlFiberOp_apply, hfib]
  rw [hrest0, add_zero]; symm
  refine Finset.sum_bij (fun qs _ => partialRecord (qD := qD) qs)
    (fun _ _ => by simp)
    (fun _ _ _ _ heq => funext fun k => by simpa [partialRecord, k.isLt] using congrFun heq k)
    (fun _ hrec => by rcases (Finset.mem_filter.mp hrec).2 with ⟨qs, rfl⟩; exact ⟨qs, Finset.mem_univ _, rfl⟩)
    (fun qs _ => ?_)
  dsimp only [measProb, runInteractiveQAlg]; rw [QState.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfib : (WithLp.toLp 2 fun s' =>
      purifiedStateAt A H O_dec qD (le_refl qD) (s', partialRecord qs)) =
    branchStateAux A H O_dec qD (le_refl qD) qs := by ext s'; exact h_eq qs s'
  simp [purifiedOutProj, ctrlFiberOp_apply, readPrefix_partialRecord, hfib]

end Execution

/-! ## Generic flat-circuit unitary folding and unified `OracleRouter` -/

/-- One step in a flat quantum circuit over basis `P`. -/
inductive FlatStep (P : Type*) where
  /-- Fixed linear operator independent of the target oracle. -/
  | fixedU (U : QState P →ₗ[ℂ] QState P)
  /-- Invocation of the target oracle. -/
  | targetOracle

/-- Number of `targetOracle` calls in a flat circuit. -/
def countTarget {P : Type*} : List (FlatStep P) → ℕ
  | [] => 0
  | .fixedU _ :: rest => countTarget rest
  | .targetOracle :: rest => countTarget rest + 1

/-- `countTarget` distributes over list append. -/
@[simp] theorem countTarget_append {P : Type*} (l₁ l₂ : List (FlatStep P)) :
    countTarget (l₁ ++ l₂) = countTarget l₁ + countTarget l₂ := by
  induction l₁ with
  | nil => simp [countTarget]
  | cons s rest ih => cases s <;> simp [countTarget, ih]; omega

/-- Execute a flat circuit against target oracle operator `O`. -/
def runFlat {P : Type*} : List (FlatStep P) → (QState P →ₗ[ℂ] QState P) →
    (QState P →ₗ[ℂ] QState P)
  | [], _ => LinearMap.id
  | .fixedU U :: rest, O => (runFlat rest O).comp U
  | .targetOracle :: rest, O => (runFlat rest O).comp O

/-- `runFlat` turns list append into reversed composition. -/
@[simp] theorem runFlat_append {P : Type*} (l₁ l₂ : List (FlatStep P))
    (O : QState P →ₗ[ℂ] QState P) :
    runFlat (l₁ ++ l₂) O = (runFlat l₂ O).comp (runFlat l₁ O) := by
  induction l₁ with
  | nil => simp [runFlat]
  | cons s rest ih => cases s <;> simp [runFlat, ih, LinearMap.comp_assoc]

/-- Fold a flat circuit into the `countTarget steps + 1` fixed transition unitaries between
consecutive `targetOracle` calls. -/
def foldUnitaries {P : Type*} :
    (steps : List (FlatStep P)) → Fin (countTarget steps + 1) → (QState P →ₗ[ℂ] QState P)
  | [], _ => LinearMap.id
  | .fixedU U :: rest, k =>
      if k.val = 0 then (foldUnitaries rest ⟨0, Nat.zero_lt_succ _⟩).comp U
      else foldUnitaries rest k
  | .targetOracle :: rest, k =>
      if h : k.val = 0 then LinearMap.id
      else foldUnitaries rest ⟨k.val - 1, by
        have hk := k.isLt; simp only [countTarget] at hk; omega⟩

/-- Every folded transition operator is unitary when every `.fixedU` step is unitary. -/
theorem foldUnitaries_isUnitary {P : Type*} [Fintype P] :
    ∀ (steps : List (FlatStep P)),
      (∀ U, FlatStep.fixedU U ∈ steps → IsUnitary U) →
      ∀ k : Fin (countTarget steps + 1), IsUnitary (foldUnitaries steps k)
  | [], _, _ => IsUnitary.id
  | .fixedU U :: rest, hU, k => by
    simp only [foldUnitaries]
    have hrest := foldUnitaries_isUnitary rest (fun V hV => hU V (List.mem_cons_of_mem _ hV))
    split_ifs
    · exact (hrest _).comp (hU U List.mem_cons_self)
    · exact hrest k
  | .targetOracle :: rest, hU, k => by
    simp only [foldUnitaries]
    split_ifs
    · exact IsUnitary.id
    · exact foldUnitaries_isUnitary rest (fun V hV => hU V (List.mem_cons_of_mem _ hV)) _

/-- Sequential execution of `V 0, O, V 1, O, ..., V k` on `ψ`. -/
def runSeqAux {P : Type*} {q : ℕ} (V : Fin (q + 1) → (QState P →ₗ[ℂ] QState P))
    (O : QState P →ₗ[ℂ] QState P) (ψ : QState P) : (k : ℕ) → k ≤ q → QState P
  | 0, _ => V ⟨0, Nat.zero_lt_succ q⟩ ψ
  | k + 1, hk => V ⟨k + 1, Nat.lt_succ_of_le hk⟩ (O (runSeqAux V O ψ k (Nat.le_of_succ_le hk)))

/-- Precomposing `V 0` with `U` applies `U` to the initial state. -/
private theorem runSeqAux_precomp {P : Type*} {q : ℕ}
    (V : Fin (q + 1) → (QState P →ₗ[ℂ] QState P)) (U O : QState P →ₗ[ℂ] QState P)
    (ψ : QState P) : ∀ (k : ℕ) (hk : k ≤ q),
    runSeqAux (fun i => if i.val = 0 then (V 0).comp U else V i) O ψ k hk =
      runSeqAux V O (U ψ) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [runSeqAux, Nat.succ_ne_zero, ↓reduceIte]
    rw [runSeqAux_precomp V U O ψ k (Nat.le_of_succ_le hk)]

/-- Prepending `LinearMap.id` and one `targetOracle` matches `O ψ`. -/
private theorem runSeqAux_prepend_id {P : Type*} {q : ℕ}
    (V : Fin (q + 1) → (QState P →ₗ[ℂ] QState P)) (O : QState P →ₗ[ℂ] QState P)
    (ψ : QState P) : ∀ (k : ℕ) (hk : k ≤ q),
    runSeqAux (fun i : Fin (q + 2) => if i.val = 0 then LinearMap.id
      else V ⟨i.val - 1, by have hi := i.isLt; omega⟩) O ψ (k + 1) (Nat.succ_le_succ hk) =
      runSeqAux V O (O ψ) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [runSeqAux, Nat.succ_ne_zero, ↓reduceIte]
    exact congrArg (fun x => V ⟨k + 1, Nat.lt_succ_of_le hk⟩ (O x))
      (runSeqAux_prepend_id V O ψ k (Nat.le_of_succ_le hk))

/-- Folding `steps` into `foldUnitaries steps` matches `runFlat steps O` identically. -/
theorem runSeqAux_foldUnitaries_eq_runFlat {P : Type*} :
    ∀ (steps : List (FlatStep P)) (O : QState P →ₗ[ℂ] QState P) (ψ : QState P),
      runSeqAux (foldUnitaries steps) O ψ (countTarget steps) (le_refl _) = runFlat steps O ψ
  | [], _, _ => rfl
  | .fixedU U :: rest, O, ψ => by
    have hpre := runSeqAux_precomp (foldUnitaries rest) U O ψ (countTarget rest) (le_refl _)
    have hih := runSeqAux_foldUnitaries_eq_runFlat rest O (U ψ)
    exact hpre.trans hih
  | .targetOracle :: rest, O, ψ => by
    have hpre := runSeqAux_prepend_id (foldUnitaries rest) O ψ (countTarget rest) (le_refl _)
    have hih := runSeqAux_foldUnitaries_eq_runFlat rest O (O ψ)
    exact hpre.trans hih

/-- `runSeqAux` matches `O2H.stateBeforeQueryWithAux`. -/
theorem runSeqAux_eq_stateBeforeQueryWithAux {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {q : ℕ} (A : QAlg X Y Z q) (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)) :
    ∀ (k : ℕ) (hk : k ≤ q),
      runSeqAux A.step O A.initState k hk = stateBeforeQueryWithAux A O k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [runSeqAux, stateBeforeQueryWithAux]
    rw [runSeqAux_eq_stateBeforeQueryWithAux A O k (Nat.le_of_succ_le hk)]

/-- Conjugating every transition and initial state by `equivUnitary e` commutes with `runSeqAux`. -/
theorem runSeqAux_conjUnitary {α β : Type*} (e : α ≃ β) {q : ℕ}
    (V : Fin (q + 1) → (QState α →ₗ[ℂ] QState α)) (O : QState α →ₗ[ℂ] QState α) (ψ : QState α) :
    ∀ (k : ℕ) (hk : k ≤ q),
      runSeqAux (fun i => conjUnitary e (V i)) (conjUnitary e O) (equivUnitary e ψ) k hk =
        equivUnitary e (runSeqAux V O ψ k hk)
  | 0, _ => by
    show equivUnitary e (V 0 (equivUnitary e.symm (equivUnitary e ψ))) = equivUnitary e (V 0 ψ)
    rw [equivUnitary_symm_apply]
  | k + 1, hk => by
    show conjUnitary e (V ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (conjUnitary e O (runSeqAux (fun i => conjUnitary e (V i)) (conjUnitary e O)
          (equivUnitary e ψ) k (Nat.le_of_succ_le hk))) =
      equivUnitary e (V ⟨k + 1, Nat.lt_succ_of_le hk⟩ (O (runSeqAux V O ψ k (Nat.le_of_succ_le hk))))
    rw [runSeqAux_conjUnitary e V O ψ k (Nat.le_of_succ_le hk)]
    simp only [conjUnitary, LinearMap.comp_apply, equivUnitary_symm_apply]

/-- Generic oracle router compiling any interactive multi-oracle adversary into a flat circuit
over basis `P` targeting a single operator `targetOracle` (unifying single-oracle and
multi-oracle/two-oracle projections with one proof). -/
structure OracleRouter (ι : Type) [Fintype ι] [DecidableEq ι]
    (dom : ι → Type) [∀ j, Fintype (dom j)] (outBits : ι → ℕ)
    (W Q : Type) [Fintype W] [Fintype Q] (qD : ℕ) (P : Type*) [Fintype P] where
  /-- Full multi-oracle table family simulated by the router. -/
  H : MultiTables ι dom outBits
  /-- Single target oracle operator executed at every `.targetOracle` step. -/
  targetOracle : QState P →ₗ[ℂ] QState P
  /-- Embedding from purified states into routed states `P`. -/
  embed : QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState P
  /-- Lifting of purified operators to routed states `P`. -/
  lift : (QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ]
      QState (PurifiedReg dom outBits W Q qD)) → (QState P →ₗ[ℂ] QState P)
  /-- `lift` preserves unitarity (given finiteness). -/
  lift_unitary : ∀ {U}, IsUnitary U → IsUnitary (lift U)
  /-- `lift` intertwines `embed`. -/
  lift_embed : ∀ U ψ, lift U (embed ψ) = embed (U ψ)
  /-- Whether oracle `j` is routed through `.targetOracle`. -/
  isTarget : ι → Bool
  /-- Flat circuit implementing oracle `j`. -/
  stepOf : ι → List (FlatStep P)
  /-- Every fixed operator in `stepOf j` is unitary. -/
  stepOf_unitary : ∀ j U, FlatStep.fixedU U ∈ stepOf j → IsUnitary U
  /-- Number of `.targetOracle` calls in `stepOf j`. -/
  stepOf_count : ∀ j, countTarget (stepOf j) = if isTarget j then 1 else 0
  /-- Running `stepOf j` on an embedded state matches `multiXorOracle j (H j)`. -/
  stepOf_run : ∀ j ψ, runFlat (stepOf j) targetOracle (embed ψ) =
    embed (liftLeft (multiXorOracle j (H j)) ψ)

section RoutedCompiler

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) (O_dec : Fin qD → Q → Resp)
  {P : Type*} [Fintype P] (R : OracleRouter ι dom outBits W Q qD P)

/-- Compile a prefix of block `r` using router `R`. -/
def compileBlockRoutedAux (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length → List (FlatStep P)
  | 0, _ => [.fixedU (R.lift (ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩))]
  | n + 1, hn =>
      compileBlockRoutedAux r n (Nat.le_of_succ_le hn) ++ R.stepOf (A.sched r)[n] ++
        [.fixedU (R.lift (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))]

/-- Compile full block `r` using router `R`. -/
def compileBlockRouted (r : Fin (qD + 1)) : List (FlatStep P) :=
  compileBlockRoutedAux A O_dec R r (A.sched r).length (le_refl _)

/-- Every `.fixedU` emitted by `compileBlockRoutedAux` is unitary. -/
theorem compileBlockRoutedAux_isUnitary (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (U : _),
      FlatStep.fixedU U ∈ compileBlockRoutedAux A O_dec R r n hn → IsUnitary U
  | 0, _, _, hU => by
    simp only [compileBlockRoutedAux, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    subst hU; exact R.lift_unitary (ctrlBlockUnitary_isUnitary A O_dec r _)
  | n + 1, hn, U, hU => by
    simp only [compileBlockRoutedAux, List.mem_append, List.mem_singleton,
      FlatStep.fixedU.injEq] at hU
    rcases hU with (hpre | hst) | hpost
    · exact compileBlockRoutedAux_isUnitary r n (Nat.le_of_succ_le hn) U hpre
    · exact R.stepOf_unitary _ U hst
    · subst hpost; exact R.lift_unitary (ctrlBlockUnitary_isUnitary A O_dec r _)

/-- Running `compileBlockRoutedAux` on `R.embed ψ` matches `purifiedBlockOpAux`. -/
theorem runFlat_compileBlockRoutedAux (r : Fin (qD + 1))
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
      runFlat (compileBlockRoutedAux A O_dec R r n hn) R.targetOracle (R.embed ψ) =
        R.embed (purifiedBlockOpAux A R.H O_dec r n hn ψ)
  | 0, _ => by simp [compileBlockRoutedAux, runFlat, purifiedBlockOpAux, R.lift_embed]
  | n + 1, hn => by
    simp only [compileBlockRoutedAux, runFlat_append, LinearMap.comp_apply,
      runFlat_compileBlockRoutedAux r ψ n (Nat.le_of_succ_le hn), R.stepOf_run, runFlat,
      LinearMap.id_comp, R.lift_embed, purifiedBlockOpAux]

/-- Exact `.targetOracle` count in `compileBlockRoutedAux`. -/
theorem countTarget_compileBlockRoutedAux (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length),
      countTarget (compileBlockRoutedAux A O_dec R r n hn) =
        ((A.sched r).take n).countP R.isTarget
  | 0, _ => by simp [compileBlockRoutedAux, countTarget]
  | n + 1, hn => by
    have htake : (A.sched r).take (n + 1) = (A.sched r).take n ++ [(A.sched r)[n]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn]; rfl
    rw [htake, List.countP_append, List.countP_singleton]
    simp only [compileBlockRoutedAux, countTarget_append, countTarget, add_zero, R.stepOf_count,
      countTarget_compileBlockRoutedAux r n (Nat.le_of_succ_le hn)]

/-- Compile rounds `0, ..., r` of `A` using router `R`. -/
def compileRoutedAux : (r : ℕ) → r ≤ qD → List (FlatStep P)
  | 0, _ => compileBlockRouted A O_dec R ⟨0, Nat.zero_lt_succ qD⟩
  | r + 1, hr =>
      compileRoutedAux r (Nat.le_of_succ_le hr) ++
        [.fixedU (R.lift (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩))] ++
        compileBlockRouted A O_dec R ⟨r + 1, Nat.lt_succ_of_le hr⟩

/-- Every `.fixedU` emitted by `compileRoutedAux` is unitary. -/
theorem compileRoutedAux_isUnitary : ∀ (r : ℕ) (hr : r ≤ qD) (U : _),
    FlatStep.fixedU U ∈ compileRoutedAux A O_dec R r hr → IsUnitary U
  | 0, _, U, hU => compileBlockRoutedAux_isUnitary A O_dec R _ _ _ U hU
  | r + 1, hr, U, hU => by
    simp only [compileRoutedAux, List.mem_append, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    rcases hU with (hpre | hrec) | hblk
    · exact compileRoutedAux_isUnitary r (Nat.le_of_succ_le hr) U hpre
    · subst hrec; exact R.lift_unitary (recordQueryUnitary_isUnitary _ _)
    · exact compileBlockRoutedAux_isUnitary A O_dec R _ _ _ U hblk

/-- Running `compileRoutedAux` on `R.embed (purifiedInit A)` yields `R.embed (purifiedStateAt ...)`. -/
theorem runFlat_compileRoutedAux : ∀ (r : ℕ) (hr : r ≤ qD),
    runFlat (compileRoutedAux A O_dec R r hr) R.targetOracle (R.embed (purifiedInit A)) =
      R.embed (purifiedStateAt A R.H O_dec r hr)
  | 0, _ => runFlat_compileBlockRoutedAux A O_dec R _ _ _ _
  | r + 1, hr => by
    simp only [compileRoutedAux, runFlat_append, LinearMap.comp_apply,
      runFlat_compileRoutedAux r (Nat.le_of_succ_le hr), runFlat, LinearMap.id_comp, R.lift_embed,
      purifiedStateAt, purifiedBlockOp]
    exact runFlat_compileBlockRoutedAux A O_dec R _ _ _ _

/-- Exact `.targetOracle` count in `compileRoutedAux`. -/
theorem countTarget_compileRoutedAux : ∀ (r : ℕ) (hr : r ≤ qD),
    countTarget (compileRoutedAux A O_dec R r hr) =
      ∑ k : Fin (r + 1),
        (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).countP
          R.isTarget
  | 0, _ => by
    simp [compileRoutedAux, compileBlockRouted, countTarget_compileBlockRoutedAux, List.take_length]
  | r + 1, hr => by
    simp only [compileRoutedAux, countTarget_append, countTarget, add_zero, compileBlockRouted,
      countTarget_compileBlockRoutedAux, List.take_length,
      countTarget_compileRoutedAux r (Nat.le_of_succ_le hr), Fin.sum_univ_castSucc]
    rfl

/-- `compileRoutedAux` depends on the router only through `lift` and `stepOf`. -/
theorem compileRoutedAux_congr (R₁ R₂ : OracleRouter ι dom outBits W Q qD P)
    (hlift : ∀ U, R₁.lift U = R₂.lift U) (hstep : ∀ j, R₁.stepOf j = R₂.stepOf j) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      compileRoutedAux A O_dec R₁ r hr = compileRoutedAux A O_dec R₂ r hr := by
  have hblk : ∀ r n hn, compileBlockRoutedAux A O_dec R₁ r n hn =
      compileBlockRoutedAux A O_dec R₂ r n hn := fun r n hn => by
    induction n with
    | zero => simp [compileBlockRoutedAux, hlift]
    | succ n ih =>
      simp only [compileBlockRoutedAux, ih (Nat.le_of_succ_le hn), hstep, hlift]
  intro r; induction r with
  | zero => intro _; exact hblk _ _ _
  | succ r ih =>
    intro hr; simp only [compileRoutedAux, compileBlockRouted,
      ih (Nat.le_of_succ_le hr), hlift, hblk]

end RoutedCompiler

/-- Transport `runSeqAux` across a query-count equality. -/
private theorem runSeqAux_cast {P : Type*} {q₁ q₂ : ℕ} (h : q₁ = q₂)
    (V : Fin (q₁ + 1) → (QState P →ₗ[ℂ] QState P)) (O : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    runSeqAux (fun k : Fin (q₂ + 1) => V (k.cast (by rw [h]))) O ψ q₂ (le_refl q₂) =
      runSeqAux V O ψ q₁ (le_refl q₁) := by subst h; rfl

/-! ## Single-oracle projection (`projectToSingleOracle`) -/

/-- Workspace register of `projectToSingleOracle`: all non-`i` registers, `W`, and query log. -/
abbrev ProjWorkspace {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD : ℕ)
    (i : ι) := RestReg dom outBits W i × (Fin qD → Option Q)

/-- Bijection splitting `PurifiedReg` into oracle `i`'s `(x, y)` pair and `ProjWorkspace`. -/
def splitPurifiedEquiv {ι : Type} [DecidableEq ι] (dom : ι → Type) (outBits : ι → ℕ)
    (W Q : Type) (qD : ℕ) (i : ι) :
    PurifiedReg dom outBits W Q qD ≃
      dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i where
  toFun p :=
    let s := splitRegEquiv dom outBits W i p.1
    (s.1, s.2.1, (s.2.2, p.2))
  invFun t := ((splitRegEquiv dom outBits W i).symm (t.1, t.2.1, t.2.2.1), t.2.2.2)
  left_inv := fun ⟨_, _⟩ => Prod.ext ((splitRegEquiv dom outBits W i).left_inv _) rfl
  right_inv := fun ⟨x, y, rest, rec⟩ => by
    change ((splitRegEquiv dom outBits W i ((splitRegEquiv dom outBits W i).symm (x, y, rest))).1,
      (splitRegEquiv dom outBits W i ((splitRegEquiv dom outBits W i).symm (x, y, rest))).2.1,
      ((splitRegEquiv dom outBits W i ((splitRegEquiv dom outBits W i).symm (x, y, rest))).2.2, rec)) =
      (x, y, (rest, rec))
    rw [(splitRegEquiv dom outBits W i).apply_symm_apply (x, y, rest)]

/-- `splitPurifiedEquiv` conjugates `liftLeft (multiXorOracle i H_i)` to `bitVecXorOracle H_i`. -/
theorem conjUnitary_splitPurified_multiXorOracle {ι : Type} [DecidableEq ι]
    {dom : ι → Type} {outBits : ι → ℕ} {W Q : Type} {qD : ℕ}
    (i : ι) (H_i : dom i → BitVec (outBits i)) :
    conjUnitary (splitPurifiedEquiv dom outBits W Q qD i) (liftLeft (multiXorOracle i H_i)) =
      bitVecXorOracle H_i := by
  ext ψ ⟨x, y, rest, rec⟩
  change equivUnitary (splitRegEquiv dom outBits W i)
      (multiXorOracle i H_i (WithLp.toLp 2 fun s =>
        equivUnitary (splitPurifiedEquiv dom outBits W Q qD i).symm ψ (s, rec))) (x, y, rest) =
    ψ (x, y ^^^ H_i x, rest, rec)
  rw [equivUnitary_splitReg_multiXorOracle]
  simp [bitVecXorOracle_apply, equivUnitary_apply, splitPurifiedEquiv]

/-- Single-oracle `OracleRouter` targeting oracle `i` with fixed `H_rest`. -/
def singleOracleRouter {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q]
    {qD : ℕ} (i : ι) (H_rest : OtherTables ι dom outBits i) (H_i : dom i → BitVec (outBits i)) :
    OracleRouter ι dom outBits W Q qD (PurifiedReg dom outBits W Q qD) where
  H := mergeTables i H_rest H_i
  targetOracle := liftLeft (multiXorOracle i H_i)
  embed := LinearMap.id
  lift := id
  lift_unitary h := h
  lift_embed _ _ := rfl
  isTarget j := decide (j = i)
  stepOf j :=
    if h : j = i then [.targetOracle]
    else [.fixedU (liftLeft (multiXorOracle j (H_rest ⟨j, h⟩)))]
  stepOf_unitary j U hU := by
    by_cases h : j = i
    · simp [h] at hU
    · simp only [h, ↓reduceDIte, List.mem_singleton, FlatStep.fixedU.injEq] at hU
      subst hU; exact liftLeft_isUnitary (multiXorOracle_isUnitary _ _)
  stepOf_count j := by by_cases h : j = i <;> simp [h, countTarget]
  stepOf_run j ψ := by
    by_cases h : j = i
    · subst h; simp [runFlat]
    · simp [h, runFlat]

section SingleProj

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)

/-- Summing `countP (· == i)` across schedule blocks equals `totalQueryCount A.sched i`. -/
theorem sum_countP_eq_totalQueryCount :
    ∑ k : Fin (qD + 1), (A.sched ⟨k.val, k.isLt⟩).countP (fun j => decide (j = i)) =
      totalQueryCount A.sched i :=
  Finset.sum_congr rfl fun k _ => by
    rw [List.count_eq_countP]
    refine List.countP_congr fun j _ => ?_
    by_cases h : j = i <;> simp [h]

/-- **Single-Oracle Projection (`projectToSingleOracle`).** Folds all non-`i` oracles and
classical rounds into a single `QAlg` making exactly `totalQueryCount A.sched i` queries to `i`. -/
def projectToSingleOracle :
    QAlg (dom i) (BitVec (outBits i)) (ProjWorkspace dom outBits W Q qD i)
      (totalQueryCount A.sched i) where
  initState := equivUnitary (splitPurifiedEquiv dom outBits W Q qD i) (purifiedInit A)
  initState_norm := by rw [equivUnitary_norm_eq, norm_purifiedInit]
  step k :=
    let R := singleOracleRouter (W := W) (Q := Q) (qD := qD) i H_rest (fun _ => 0#(outBits i))
    let steps := compileRoutedAux A O_dec R qD (le_refl qD)
    let hcnt : countTarget steps = totalQueryCount A.sched i :=
      (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans
        (sum_countP_eq_totalQueryCount A i)
    conjUnitary (splitPurifiedEquiv dom outBits W Q qD i)
      (foldUnitaries steps (k.cast (by rw [hcnt])))
  step_unitary k := conjUnitary_isUnitary _ <| foldUnitaries_isUnitary _
    (fun U hU => compileRoutedAux_isUnitary A O_dec _ qD (le_refl qD) U hU) _

/-- Lifted final output projector for `projectToSingleOracle`. -/
def projectOutProj :
    QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i) →ₗ[ℂ]
      QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i) :=
  conjUnitary (splitPurifiedEquiv dom outBits W Q qD i) (purifiedOutProj A O_dec)

/-- `projectOutProj A i O_dec` is an orthogonal projector. -/
theorem projectOutProj_isProj : IsProj (projectOutProj A i O_dec) :=
  conjUnitary_isProj _ (purifiedOutProj_isProj A O_dec)

private theorem foldUnitaries_cast_eq {P : Type*} {l₁ l₂ : List (FlatStep P)} {q : ℕ}
    (hl : l₁ = l₂) (h₁ : countTarget l₁ = q) (h₂ : countTarget l₂ = q) (k : Fin (q + 1)) :
    foldUnitaries l₁ (k.cast (by rw [h₁])) = foldUnitaries l₂ (k.cast (by rw [h₂])) := by
  subst hl; rfl

/-- **Single-Oracle State Identity.** -/
theorem runQAlgBitVec_projectToSingleOracle (H_i : dom i → BitVec (outBits i)) :
    runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) H_i =
      equivUnitary (splitPurifiedEquiv dom outBits W Q qD i)
        (purifiedFinalState A (mergeTables i H_rest H_i) O_dec) := by
  let e := splitPurifiedEquiv dom outBits W Q qD i
  let R₀ := singleOracleRouter (W := W) (Q := Q) (qD := qD) i H_rest (fun _ => 0#(outBits i))
  let R := singleOracleRouter (W := W) (Q := Q) (qD := qD) i H_rest H_i
  have hsteps : compileRoutedAux A O_dec R₀ qD (le_refl qD) =
      compileRoutedAux A O_dec R qD (le_refl qD) :=
    compileRoutedAux_congr A O_dec R₀ R (fun _ => rfl) (fun _ => rfl) qD (le_refl qD)
  let steps := compileRoutedAux A O_dec R qD (le_refl qD)
  let hcnt₀ : countTarget (compileRoutedAux A O_dec R₀ qD (le_refl qD)) = totalQueryCount A.sched i :=
    (countTarget_compileRoutedAux A O_dec R₀ qD (le_refl qD)).trans
      (sum_countP_eq_totalQueryCount A i)
  let hcnt : countTarget steps = totalQueryCount A.sched i :=
    (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans
      (sum_countP_eq_totalQueryCount A i)
  unfold runQAlgBitVec runQAlgWith stateBeforeQueryWith
  rw [← runSeqAux_eq_stateBeforeQueryWithAux]
  change runSeqAux (fun k => conjUnitary e (foldUnitaries (compileRoutedAux A O_dec R₀ qD (le_refl qD))
        (k.cast (by rw [hcnt₀]))))
      (bitVecXorOracle H_i) (equivUnitary e (purifiedInit A)) (totalQueryCount A.sched i) (le_refl _) = _
  rw [show (fun k : Fin (totalQueryCount A.sched i + 1) =>
      conjUnitary e (foldUnitaries (compileRoutedAux A O_dec R₀ qD (le_refl qD))
        (k.cast (by rw [hcnt₀])))) =
      fun k => conjUnitary e (foldUnitaries steps (k.cast (by rw [hcnt]))) from
      funext fun k => congrArg (conjUnitary e) (foldUnitaries_cast_eq hsteps hcnt₀ hcnt k),
    ← conjUnitary_splitPurified_multiXorOracle i H_i,
    runSeqAux_conjUnitary e (fun k => foldUnitaries steps (k.cast (by rw [hcnt]))),
    runSeqAux_cast hcnt (foldUnitaries steps), runSeqAux_foldUnitaries_eq_runFlat]
  exact congrArg (equivUnitary e) (runFlat_compileRoutedAux A O_dec R qD (le_refl qD))

/-- **Single-Oracle Probability Identity.** -/
theorem measProb_projectToSingleOracle_eq_interactiveProb (H_i : dom i → BitVec (outBits i)) :
    measProb (projectOutProj A i O_dec)
        (runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) H_i) =
      interactiveProb A (mergeTables i H_rest H_i) O_dec := by
  rw [runQAlgBitVec_projectToSingleOracle, projectOutProj, measProb_conjUnitary,
    measProb_purified_eq_interactiveProb]

end SingleProj

/-! ## Two-oracle joint projection (`projectToTwoOracles`) -/

/-- All oracle tables except `i₁` and `i₂`. -/
abbrev OtherTables2 (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) (i₁ i₂ : ι) :=
  (j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}) → (dom j.1 → BitVec (outBits j.1))

/-- Drop two oracles `i₁, i₂` from `H`. -/
def dropOracle2 {ι : Type} {dom : ι → Type} {outBits : ι → ℕ}
    (H : MultiTables ι dom outBits) (i₁ i₂ : ι) : OtherTables2 ι dom outBits i₁ i₂ := fun j => H j.1

/-- Merge `H_rest2` with `H₁` for `i₁` and `H₂` for `i₂`. -/
def mergeTables2 {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ : ι) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    MultiTables ι dom outBits := fun j =>
  if h1 : j = i₁ then h1 ▸ H₁ else if h2 : j = i₂ then h2 ▸ H₂ else H_rest2 ⟨j, h1, h2⟩

/-- Reading oracle `i₁` from `mergeTables2 i₁ i₂ H_rest2 H₁ H₂` returns `H₁`. -/
@[simp] theorem mergeTables2_left {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ : ι) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    mergeTables2 i₁ i₂ H_rest2 H₁ H₂ i₁ = H₁ := by simp [mergeTables2]

/-- Reading oracle `i₂ ≠ i₁` from `mergeTables2 i₁ i₂ H_rest2 H₁ H₂` returns `H₂`. -/
@[simp] theorem mergeTables2_right {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    mergeTables2 i₁ i₂ H_rest2 H₁ H₂ i₂ = H₂ := by simp [mergeTables2, hne.symm]

/-- Reading any oracle `j ∉ {i₁, i₂}` from `mergeTables2` returns `H_rest2 ⟨j, h1, h2⟩`. -/
@[simp] theorem mergeTables2_other {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ j : ι} (h1 : j ≠ i₁) (h2 : j ≠ i₂) (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    mergeTables2 i₁ i₂ H_rest2 H₁ H₂ j = H_rest2 ⟨j, h1, h2⟩ := by simp [mergeTables2, h1, h2]

/-- Joint basis routing two equal-width oracles `i₁, i₂` through a single `dom i₁ ⊕ dom i₂` oracle. -/
abbrev TwoOracleState {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD m : ℕ)
    (i₁ i₂ : ι) := (dom i₁ ⊕ dom i₂) × BitVec m × PurifiedReg dom outBits W Q qD

/-- Unified involutive unitary routing oracle `k` (with `outBits k = m`) into the joint
`(dom i₁ ⊕ dom i₂) × BitVec m` oracle registers via `inj : dom k → dom i₁ ⊕ dom i₂`. -/
def routeOracleTo {ι : Type} [DecidableEq ι] {dom : ι → Type} [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁) (inj : dom k → dom i₁ ⊕ dom i₂) :
    QState (TwoOracleState dom outBits W Q qD m i₁ i₂) →ₗ[ℂ]
      QState (TwoOracleState dom outBits W Q qD m i₁ i₂) :=
  involUnitary fun ⟨a, b, ⟨reg, w⟩, rc⟩ =>
    (swapVal (Sum.inl x₁₀) (inj (reg k).1) a, hk ▸ (reg k).2,
      (Function.update reg k ((reg k).1, hk.symm ▸ b), w), rc)

/-- `routeOracleTo` is unitary because it is induced by an involutive basis permutation. -/
theorem routeOracleTo_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q] {qD m : ℕ}
    (i₁ i₂ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁) (inj : dom k → dom i₁ ⊕ dom i₂) :
    IsUnitary (routeOracleTo (W := W) (Q := Q) (qD := qD) i₁ i₂ k hk x₁₀ inj) := by
  subst hk
  exact involUnitary_isUnitary fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Lift an operator on `QState P` to the right factor of `QState (A × B × P)`. -/
def liftRight2 {A B P : Type*} (U : QState P →ₗ[ℂ] QState P) :
    QState (A × B × P) →ₗ[ℂ] QState (A × B × P) where
  toFun ψ := WithLp.toLp 2 fun ⟨a, b, p⟩ => U (WithLp.toLp 2 fun p' => ψ (a, b, p')) p
  map_add' ψ φ := by
    ext ⟨a, b, p⟩
    change U ((WithLp.toLp 2 fun p' => ψ (a, b, p')) + (WithLp.toLp 2 fun p' => φ (a, b, p'))) p = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨a, b, p⟩
    change U (c • (WithLp.toLp 2 fun p' => ψ (a, b, p'))) p = _
    rw [map_smul]; rfl

/-- `liftRight2 U` is unitary when `U` is unitary. -/
theorem liftRight2_isUnitary {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    {U : QState P →ₗ[ℂ] QState P} (hU : IsUnitary U) : IsUnitary (liftRight2 (A := A) (B := B) U) := by
  intro ψ φ; simp only [QState.inner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simpa [QState.inner_eq_sum, liftRight2] using
    hU (WithLp.toLp 2 fun p => ψ (a, b, p)) (WithLp.toLp 2 fun p => φ (a, b, p))

/-- `liftRight2 P` is an orthogonal projector when `P` is an orthogonal projector. -/
theorem liftRight2_isProj {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    {U : QState P →ₗ[ℂ] QState P} (hU : IsProj U) : IsProj (liftRight2 (A := A) (B := B) U) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ ⟨a, b, p⟩
    change U (U (WithLp.toLp 2 fun p' => ψ (a, b, p'))) p = _
    rw [hU.idem]; rfl
  · simp only [QState.inner_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simpa [QState.inner_eq_sum, liftRight2] using
      hU.selfAdjoint (WithLp.toLp 2 fun p => ψ (a, b, p)) (WithLp.toLp 2 fun p => φ (a, b, p))

/-- Embed `ψ : QState P` into `QState (A × B × P)` by tensoring with ancilla `|a₀, b₀⟩`. -/
def ancillaEmbed {A B P : Type*} [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B) :
    QState P →ₗ[ℂ] QState (A × B × P) where
  toFun ψ := WithLp.toLp 2 fun ⟨a, b, p⟩ => if a = a₀ ∧ b = b₀ then ψ p else 0
  map_add' ψ φ := by ext ⟨a, b, p⟩; by_cases h : a = a₀ ∧ b = b₀ <;> simp [h]
  map_smul' c ψ := by ext ⟨a, b, p⟩; by_cases h : a = a₀ ∧ b = b₀ <;> simp [h]

/-- `ancillaEmbed` preserves norms. -/
theorem norm_ancillaEmbed {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    [DecidableEq A] [DecidableEq B] (a₀ : A) (b₀ : B) (ψ : QState P) :
    ‖ancillaEmbed a₀ b₀ ψ‖ = ‖ψ‖ := by
  have hsq : ‖ancillaEmbed a₀ b₀ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single b₀]
      · simp [ancillaEmbed, ← QState.norm_sq_eq]
      · intro _ _ hb; exact Finset.sum_eq_zero fun _ _ => by simp [ancillaEmbed, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro _ _ ha; simp [ancillaEmbed, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (ancillaEmbed a₀ b₀ ψ), norm_nonneg ψ]

/-- `liftRight2 U` commutes with `ancillaEmbed`. -/
theorem liftRight2_ancillaEmbed {A B P : Type*} [DecidableEq A] [DecidableEq B]
    (a₀ : A) (b₀ : B) (U : QState P →ₗ[ℂ] QState P) (ψ : QState P) :
    liftRight2 U (ancillaEmbed a₀ b₀ ψ) = ancillaEmbed a₀ b₀ (U ψ) := by
  ext ⟨a, b, p⟩
  change U (WithLp.toLp 2 fun p' => if a = a₀ ∧ b = b₀ then ψ p' else 0) p =
    if a = a₀ ∧ b = b₀ then U ψ p else 0
  by_cases h : a = a₀ ∧ b = b₀
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hz : (WithLp.toLp 2 fun _ : P => (0 : ℂ)) = 0 := rfl
    rw [hz, map_zero]; rfl

/-- Routing oracle `k` through `bitVecXorOracle Hjoint` via `routeOracleTo` executes
`liftLeft (multiXorOracle k H_k)` and restores the ancilla `(inl x₁₀, 0)`. -/
theorem routeOracleTo_jointOracle_ancillaEmbed {ι : Type} [DecidableEq ι]
    {dom : ι → Type} [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁) (inj : dom k → dom i₁ ⊕ dom i₂)
    (Hjoint : dom i₁ ⊕ dom i₂ → BitVec m) (Hk : dom k → BitVec (outBits k))
    (hmatch : ∀ x : dom k, Hjoint (inj x) = hk ▸ Hk x)
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    routeOracleTo i₁ i₂ k hk x₁₀ inj
      (bitVecXorOracle Hjoint
        (routeOracleTo i₁ i₂ k hk x₁₀ inj (ancillaEmbed (Sum.inl x₁₀) (0#m) ψ))) =
      ancillaEmbed (Sum.inl x₁₀) (0#m) (liftLeft (multiXorOracle k Hk) ψ) := by
  subst hk; ext ⟨a, b, ⟨reg, w⟩, rc⟩
  simp only [routeOracleTo, involUnitary_apply, bitVecXorOracle_apply,
    Function.update_self, Function.update_idem, swapVal_involutive]
  by_cases h : a = Sum.inl x₁₀ ∧ b = 0#(outBits k)
  · rcases h with ⟨rfl, rfl⟩
    simp [ancillaEmbed, liftLeft_apply, multiXorOracle_apply, swapVal_left, hmatch]
  · simp [ancillaEmbed, h]

/-- Two-oracle `OracleRouter` projecting distinct equal-width oracles `i₁ ≠ i₂` onto
`dom i₁ ⊕ dom i₂`. -/
def twoOracleRouter {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q] {qD m : ℕ}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
    (H_rest2 : OtherTables2 ι dom outBits i₁ i₂)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    OracleRouter ι dom outBits W Q qD (TwoOracleState dom outBits W Q qD m i₁ i₂) where
  H := mergeTables2 i₁ i₂ H_rest2 H₁ H₂
  targetOracle := bitVecXorOracle (Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x))
  embed := ancillaEmbed (Sum.inl x₁₀) (0#m)
  lift := liftRight2
  lift_unitary h := liftRight2_isUnitary h
  lift_embed U ψ := liftRight2_ancillaEmbed _ _ U ψ
  isTarget j := decide (j = i₁) || decide (j = i₂)
  stepOf j :=
    if hj1 : j = i₁ then
      let r1 := routeOracleTo i₁ i₂ i₁ h1 x₁₀ Sum.inl
      [.fixedU r1, .targetOracle, .fixedU r1]
    else if hj2 : j = i₂ then
      let r2 := routeOracleTo i₁ i₂ i₂ h2 x₁₀ Sum.inr
      [.fixedU r2, .targetOracle, .fixedU r2]
    else [.fixedU (liftRight2 (liftLeft (multiXorOracle j (H_rest2 ⟨j, hj1, hj2⟩))))]
  stepOf_unitary j U hU := by
    dsimp only at hU
    split_ifs at hU with hj1 hj2
    · simp only [List.mem_cons, List.not_mem_nil, or_false,
        FlatStep.fixedU.injEq, reduceCtorEq, false_or] at hU
      rcases hU with rfl | rfl <;> exact routeOracleTo_isUnitary _ _ _ _ _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false,
        FlatStep.fixedU.injEq, reduceCtorEq, false_or] at hU
      rcases hU with rfl | rfl <;> exact routeOracleTo_isUnitary _ _ _ _ _ _
    · simp only [List.mem_singleton, FlatStep.fixedU.injEq] at hU
      subst hU; exact liftRight2_isUnitary (liftLeft_isUnitary (multiXorOracle_isUnitary _ _))
  stepOf_count j := by
    by_cases hj1 : j = i₁
    · subst hj1; simp [countTarget]
    · by_cases hj2 : j = i₂
      · subst hj2; simp [hne.symm, countTarget]
      · simp [hj1, hj2, countTarget]
  stepOf_run j ψ := by
    by_cases hj1 : j = i₁
    · subst hj1; simp only [↓reduceDIte, runFlat, LinearMap.id_comp, LinearMap.comp_apply,
        mergeTables2_left]
      exact routeOracleTo_jointOracle_ancillaEmbed _ _ _ h1 x₁₀ Sum.inl _ H₁ (fun _ => rfl) ψ
    · by_cases hj2 : j = i₂
      · subst hj2; simp only [hne.symm, ↓reduceDIte, runFlat, LinearMap.id_comp,
          LinearMap.comp_apply, mergeTables2_right hne]
        exact routeOracleTo_jointOracle_ancillaEmbed _ _ _ h2 x₁₀ Sum.inr _ H₂ (fun _ => rfl) ψ
      · simp [hj1, hj2, runFlat, liftRight2_ancillaEmbed]

section TwoProj

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (x₁₀ : dom i₁)
  (H_rest2 : OtherTables2 ι dom outBits i₁ i₂) (O_dec : Fin qD → Q → Resp)

include hne in
/-- Summing `countP (j = i₁ ∨ j = i₂)` over all blocks equals the sum of both query counts. -/
theorem sum_countP_two_eq_total :
    ∑ k : Fin (qD + 1),
        (A.sched ⟨k.val, k.isLt⟩).countP (fun j => decide (j = i₁) || decide (j = i₂)) =
      totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ := by
  unfold totalQueryCount; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.count_eq_countP, List.count_eq_countP]
  induction (A.sched ⟨k.val, k.isLt⟩) with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, beq_iff_eq]
    by_cases ha1 : a = i₁
    · simp [ha1, hne, ih]; omega
    · by_cases ha2 : a = i₂
      · simp [ha2, hne.symm, ih]; omega
      · simp [ha1, ha2, ih]

/-- **Two-Oracle Joint Projection (`projectToTwoOracles`).** Projects `A` onto two distinct
equal-width oracles `i₁ ≠ i₂` as a single `QAlg` on `dom i₁ ⊕ dom i₂`. -/
def projectToTwoOracles :
    QAlg (dom i₁ ⊕ dom i₂) (BitVec m) (PurifiedReg dom outBits W Q qD)
      (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂) where
  initState := ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A)
  initState_norm := by rw [norm_ancillaEmbed, norm_purifiedInit]
  step k :=
    let R := twoOracleRouter (W := W) (Q := Q) (qD := qD) hne h1 h2 x₁₀ H_rest2
      (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂))
    let steps := compileRoutedAux A O_dec R qD (le_refl qD)
    let hcnt : countTarget steps = totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ :=
      (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans
        (sum_countP_two_eq_total A hne)
    foldUnitaries steps (k.cast (by rw [hcnt]))
  step_unitary k := foldUnitaries_isUnitary _
    (fun U hU => compileRoutedAux_isUnitary A O_dec _ qD (le_refl qD) U hU) _

omit i₁ i₂ in
/-- Final output projector for `projectToTwoOracles`. -/
def projectTwoOutProj (i₁ i₂ : ι) (O_dec : Fin qD → Q → Resp) :
    QState (TwoOracleState dom outBits W Q qD m i₁ i₂) →ₗ[ℂ]
      QState (TwoOracleState dom outBits W Q qD m i₁ i₂) :=
  liftRight2 (purifiedOutProj A O_dec)

omit i₁ i₂ in
/-- `projectTwoOutProj` is an orthogonal projector. -/
theorem projectTwoOutProj_isProj (i₁ i₂ : ι) (O_dec : Fin qD → Q → Resp) :
    IsProj (projectTwoOutProj (m := m) A i₁ i₂ O_dec) :=
  liftRight2_isProj (purifiedOutProj_isProj A O_dec)

/-- **Two-Oracle Probability Identity.** -/
theorem measProb_projectToTwoOracles_eq_interactiveProb
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂)) :
    let Hjoint : dom i₁ ⊕ dom i₂ → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (fun x => h2 ▸ H₂ x)
    measProb (projectTwoOutProj (m := m) A i₁ i₂ O_dec)
        (runQAlgBitVec (projectToTwoOracles A hne h1 h2 x₁₀ H_rest2 O_dec) Hjoint) =
      interactiveProb A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec := by
  intro Hjoint
  let R₀ := twoOracleRouter (W := W) (Q := Q) (qD := qD) hne h1 h2 x₁₀ H_rest2
    (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂))
  let R := twoOracleRouter (W := W) (Q := Q) (qD := qD) hne h1 h2 x₁₀ H_rest2 H₁ H₂
  have hsteps : compileRoutedAux A O_dec R₀ qD (le_refl qD) =
      compileRoutedAux A O_dec R qD (le_refl qD) :=
    compileRoutedAux_congr A O_dec R₀ R (fun _ => rfl) (fun _ => rfl) qD (le_refl qD)
  let steps := compileRoutedAux A O_dec R qD (le_refl qD)
  let hcnt₀ : countTarget (compileRoutedAux A O_dec R₀ qD (le_refl qD)) =
      totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ :=
    (countTarget_compileRoutedAux A O_dec R₀ qD (le_refl qD)).trans (sum_countP_two_eq_total A hne)
  let hcnt : countTarget steps = totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ :=
    (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans (sum_countP_two_eq_total A hne)
  have hrun :
      runQAlgBitVec (projectToTwoOracles A hne h1 h2 x₁₀ H_rest2 O_dec) Hjoint =
        ancillaEmbed (Sum.inl x₁₀) (0#m)
          (purifiedFinalState A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec) := by
    unfold runQAlgBitVec runQAlgWith stateBeforeQueryWith
    rw [← runSeqAux_eq_stateBeforeQueryWithAux]
    change runSeqAux (fun k => foldUnitaries (compileRoutedAux A O_dec R₀ qD (le_refl qD))
          (k.cast (by rw [hcnt₀])))
        (bitVecXorOracle Hjoint) (ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A))
        (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂) (le_refl _) = _
    rw [show (fun k : Fin (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + 1) =>
          foldUnitaries (compileRoutedAux A O_dec R₀ qD (le_refl qD)) (k.cast (by rw [hcnt₀]))) =
        fun k => foldUnitaries steps (k.cast (by rw [hcnt])) from
        funext fun k => foldUnitaries_cast_eq hsteps hcnt₀ hcnt k,
      runSeqAux_cast hcnt (foldUnitaries steps), runSeqAux_foldUnitaries_eq_runFlat]
    exact runFlat_compileRoutedAux A O_dec R qD (le_refl qD)
  rw [hrun, projectTwoOutProj, measProb, liftRight2_ancillaEmbed, norm_ancillaEmbed]
  exact measProb_purified_eq_interactiveProb A (mergeTables2 i₁ i₂ H_rest2 H₁ H₂) O_dec

end TwoProj

/-! ## Multi-oracle O2H and compressed-oracle lifting theorems -/

section Lifting

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD) (i : ι)

/-- **Multi-Oracle Standard O2H Lift.** -/
theorem multi_o2h_lift_prob_le (H_rest : OtherTables ι dom outBits i)
    (G_i H_i : dom i → BitVec (outBits i)) (O_dec : Fin qD → Q → Resp)
    {S : Set (dom i)} [DecidablePred (· ∈ S)] (hagree : ∀ x, x ∉ S → G_i x = H_i x) :
    |interactiveProb A (mergeTables i H_rest G_i) O_dec -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * Real.sqrt ((totalQueryCount A.sched i : ℝ) *
        sumFindProbBitVec (projectToSingleOracle A i H_rest O_dec) H_i S) := by
  simp_rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest O_dec]
  exact o2h_bitVec_dist_prob_le _ (projectOutProj_isProj A i O_dec) hagree

/-- **Multi-Oracle Semi-Classical O2H Lift (AHU19 Theorem 3).** -/
theorem multi_semiclassical_o2h_lift_prob_le (H_rest : OtherTables ι dom outBits i)
    (G_i H_i : dom i → BitVec (outBits i)) (O_dec : Fin qD → Q → Resp)
    {S : Set (dom i)} [DecidablePred (· ∈ S)] (hagree : ∀ x, x ∉ S → G_i x = H_i x) :
    |interactiveProb A (mergeTables i H_rest G_i) O_dec -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * Real.sqrt ((totalQueryCount A.sched i : ℝ) *
        puncturedFindProbBitVec (projectToSingleOracle A i H_rest O_dec) H_i S) := by
  simp_rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest O_dec]
  exact semiclassical_o2h_bitVec_prob_le _ (projectOutProj_isProj A i O_dec) hagree

/-- **Multi-Oracle Hidden-Fiber O2H Lift (pointwise in `H_rest`).** -/
theorem multi_hidden_fiber_lift_prob_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (extract : dom i → α) (H_rest : OtherTables ι dom outBits i)
    (G_i : α → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp) (hagree : ∀ a x, extract x ≠ a → G_i a x = H_i x) :
    |((∑ a : α, interactiveProb A (mergeTables i H_rest (G_i a)) O_dec) /
        (Fintype.card α : ℝ)) -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * (totalQueryCount A.sched i : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  simp_rw [← measProb_projectToSingleOracle_eq_interactiveProb A i H_rest O_dec]
  exact quantum_hidden_fiber_with_prob_le _ extract
    (fun a => bitVecXorOracle (G_i a)) (bitVecXorOracle H_i)
    (fun _ => bitVecXorOracle_isUnitary _) (bitVecXorOracle_isUnitary _)
    (projectOutProj_isProj A i O_dec)
    (fun a => bitVecXorOracle_agrees_outside fun x hx => hagree a x hx)

/-- **Multi-Oracle Hidden-Fiber O2H Lift (averaged over `H_rest`).** -/
theorem multi_hidden_fiber_avg_lift_prob_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (extract : dom i → α)
    (G_i : OtherTables ι dom outBits i → α → dom i → BitVec (outBits i))
    (H_i : OtherTables ι dom outBits i → dom i → BitVec (outBits i))
    (O_dec : OtherTables ι dom outBits i → Fin qD → Q → Resp)
    (hagree : ∀ H_rest a x, extract x ≠ a → G_i H_rest a x = H_i H_rest x) :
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

/-- **Multi-Oracle Hidden-Prefix O2H Lift.** -/
theorem multi_hidden_prefix_lift_prob_le {Seed Aux : Type}
    [Fintype Seed] [DecidableEq Seed] [Nonempty Seed] [Fintype Aux]
    (hdom : dom i = (Seed × Aux)) (H_rest : OtherTables ι dom outBits i)
    (G_i : Seed → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp)
    (hagree : ∀ seed x, (hdom ▸ x : Seed × Aux).1 ≠ seed → G_i seed x = H_i x) :
    |((∑ seed : Seed, interactiveProb A (mergeTables i H_rest (G_i seed)) O_dec) /
        (Fintype.card Seed : ℝ)) -
      interactiveProb A (mergeTables i H_rest H_i) O_dec| ≤
      2 * (totalQueryCount A.sched i : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  multi_hidden_fiber_lift_prob_le A i (fun x => (hdom ▸ x : Seed × Aux).1)
    H_rest G_i H_i O_dec hagree

/-- **Multi-Oracle Compressed-Oracle Purification Equivalence.** -/
theorem multi_comp_equiv_uniform (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    measProb (liftAdvOp (projectOutProj A i O_dec))
        (runCompAlg (projectToSingleOracle A i H_rest O_dec)) =
      (∑ H_i : dom i → BitVec (outBits i),
        interactiveProb A (mergeTables i H_rest H_i) O_dec) /
        (Fintype.card (dom i → BitVec (outBits i)) : ℝ) := by
  rw [compressed_oracle_equiv_uniform]
  congr 1; exact Finset.sum_congr rfl fun H_i _ =>
    measProb_projectToSingleOracle_eq_interactiveProb A i H_rest O_dec H_i

/-- **Multi-Oracle Compressed-Oracle Collision Lift (averaged over `H_rest`).** -/
theorem multi_comp_collision_lift_prob_le
    (O_dec : OtherTables ι dom outBits i → Fin qD → Q → Resp) :
    (∑ H_rest : OtherTables ι dom outBits i,
      measProb dbCollisionProj (runCompAlg (projectToSingleOracle A i H_rest (O_dec H_rest)))) /
        (Fintype.card (OtherTables ι dom outBits i) : ℝ) ≤
      8 * (totalQueryCount A.sched i : ℝ) ^ 3 / (2 ^ outBits i : ℝ) := by
  have : Nonempty (OtherTables ι dom outBits i) := ⟨fun j _ => 0#(outBits j.1)⟩
  exact avg_le_of_forall_le _ _ fun H_rest =>
    qrom_collision_prob_le (projectToSingleOracle A i H_rest (O_dec H_rest))

/-- **No-collision projection disturbance on a compressed oracle.** -/
theorem multi_comp_noColl_proj_prob_le (H_rest : OtherTables ι dom outBits i)
    (O_dec : Fin qD → Q → Resp) :
    let projA := projectToSingleOracle A i H_rest O_dec
    let P := liftAdvOp (m := outBits i) (projectOutProj A i O_dec)
    let ψ := runCompAlg projA
    |measProb P ψ - measProb P (ψ - dbCollisionProj ψ)| ≤ measProb dbCollisionProj ψ := by
  intro projA P ψ
  have hP := liftAdvOp_isProj (projectOutProj_isProj A i O_dec)
  have hC : IsProj (dbCollisionProj (X := dom i) (Z := ProjWorkspace dom outBits W Q qD i)
      (m := outBits i)) := dbCollisionProj_isProj
  have hpy := hC.pythagoras (P ψ)
  rw [liftAdvOp_comm_dbCollisionProj (projectOutProj A i O_dec) ψ, ← map_sub] at hpy
  unfold measProb
  rw [show ‖P ψ‖ ^ 2 - ‖P (ψ - dbCollisionProj ψ)‖ ^ 2 = ‖P (dbCollisionProj ψ)‖ ^ 2 by linarith,
    abs_of_nonneg (sq_nonneg _)]
  exact hP.norm_sq_le _

/-- **Multi-Oracle Compressed-Oracle Database-Relation Hit Lift.** -/
theorem multi_comp_dbRel_hit_lift_prob_le
    (O_dec : OtherTables ι dom outBits i → Fin qD → Q → Resp)
    (R : dom i → BitVec (outBits i) → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : dom i, (Finset.univ.filter (R x)).card ≤ Γ_R) :
    (∑ H_rest : OtherTables ι dom outBits i,
      measProb (dbRelProj R) (runCompAlg (projectToSingleOracle A i H_rest (O_dec H_rest)))) /
        (Fintype.card (OtherTables ι dom outBits i) : ℝ) ≤
      8 * (totalQueryCount A.sched i : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ outBits i : ℝ)) := by
  have : Nonempty (OtherTables ι dom outBits i) := ⟨fun j _ => 0#(outBits j.1)⟩
  exact avg_le_of_forall_le _ _ fun H_rest =>
    dbRel_hit_prob_le (projectToSingleOracle A i H_rest (O_dec H_rest)) R Γ_R hΓ

/-- Compile blocks strictly after round `start` into flat steps targeting oracle `i`. -/
def compileSuffixFromAux (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp) :
    (start : ℕ) → start ≤ qD → List (FlatStep (PurifiedReg dom outBits W Q qD))
  | r, _ =>
      if hlt : r < qD then
        let R := singleOracleRouter (W := W) (Q := Q) (qD := qD) i H_rest (fun _ => 0#(outBits i))
        [.fixedU (recordQueryUnitary (A.queryExtract ⟨r, hlt⟩) ⟨r, hlt⟩)] ++
          compileBlockRouted A O_dec R ⟨r + 1, Nat.lt_succ_of_le hlt⟩ ++
          compileSuffixFromAux H_rest O_dec (r + 1) hlt
      else []
termination_by r _ => qD - r

/-- Every `.fixedU` in `compileSuffixFromAux` is unitary. -/
theorem compileSuffixFromAux_isUnitary (H_rest : OtherTables ι dom outBits i)
    (O_dec : Fin qD → Q → Resp) (start : ℕ) (hstart : start ≤ qD) :
    ∀ U, FlatStep.fixedU U ∈ compileSuffixFromAux A i H_rest O_dec start hstart → IsUnitary U := by
  intro U hU; unfold compileSuffixFromAux at hU
  split_ifs at hU with hlt
  · simp only [List.mem_append, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    rcases hU with (hrec | hblk) | hsuf
    · subst hrec; exact recordQueryUnitary_isUnitary _ _
    · exact compileBlockRoutedAux_isUnitary A O_dec _ _ _ _ U hblk
    · exact compileSuffixFromAux_isUnitary H_rest O_dec (start + 1) hlt U hsuf
  · cases hU
termination_by qD - start

/-- Number of remaining queries to oracle `i` strictly after round `start`. -/
def suffixQueryCount (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD) : ℕ :=
  countTarget (compileSuffixFromAux A i H_rest O_dec start hstart)

/-- Folded unitary sequence for the interactive suffix strictly after round `start`. -/
def projectSuffixSteps (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (start : ℕ) (hstart : start ≤ qD) :
    Fin (suffixQueryCount A i H_rest O_dec start hstart + 1) →
      (QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i) →ₗ[ℂ]
        QState (dom i × BitVec (outBits i) × ProjWorkspace dom outBits W Q qD i)) :=
  fun k => conjUnitary (splitPurifiedEquiv dom outBits W Q qD i)
    (foldUnitaries (compileSuffixFromAux A i H_rest O_dec start hstart) k)

/-- Every transition in `projectSuffixSteps` is unitary. -/
theorem projectSuffixSteps_isUnitary (H_rest : OtherTables ι dom outBits i)
    (O_dec : Fin qD → Q → Resp) (start : ℕ) (hstart : start ≤ qD)
    (k : Fin (suffixQueryCount A i H_rest O_dec start hstart + 1)) :
    IsUnitary (projectSuffixSteps A i H_rest O_dec start hstart k) :=
  conjUnitary_isUnitary _
    (foldUnitaries_isUnitary _ (compileSuffixFromAux_isUnitary A i H_rest O_dec start hstart) k)

/-- **Multi-Oracle Compressed-Oracle Online-Extraction Lift (DFMS22).** -/
theorem multi_comp_extract_lift_prob_le (H_rest : OtherTables ι dom outBits i)
    (O_dec : Fin qD → Q → Resp) (start : ℕ) (hstart : start ≤ qD)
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
  online_extract_error_bound _ (projectSuffixSteps_isUnitary A i H_rest O_dec start hstart)
    R Γ_R hΓ (projectOutProj_isProj A i O_dec) hψ

end Lifting

/-! ## Multi-round (`qD`-round) adaptive classical-oracle hybrid telescoping -/

/-- Round-`r` hybrid classical oracle: `O_sim` on rounds `< r`, `O_real` on rounds `≥ r`. -/
def hybridClassicalOracle {Q Resp : Type} {qD : ℕ} (O_real O_sim : Q → Resp)
    (r : Fin (qD + 1)) : Fin qD → Q → Resp :=
  fun k q => if k.val < r.val then O_sim q else O_real q

/-- At hybrid index `0`, `hybridClassicalOracle` uses `O_real` in every round. -/
@[simp] theorem hybridClassicalOracle_zero {Q Resp : Type} {qD : ℕ} (O_real O_sim : Q → Resp) :
    hybridClassicalOracle (qD := qD) O_real O_sim 0 = fun _ => O_real := by
  funext k q; simp [hybridClassicalOracle]

/-- At hybrid index `Fin.last qD`, `hybridClassicalOracle` uses `O_sim` in every round. -/
@[simp] theorem hybridClassicalOracle_last {Q Resp : Type} {qD : ℕ} (O_real O_sim : Q → Resp) :
    hybridClassicalOracle (qD := qD) O_real O_sim (Fin.last qD) = fun _ => O_sim := by
  funext k q; simp [hybridClassicalOracle, k.isLt]

private theorem abs_sub_le_sum_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    |f 0 - f (Fin.last n)| ≤ ∑ r : Fin n, |f r.castSucc - f r.succ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hih := ih (fun k : Fin (n + 1) => f k.castSucc)
    simp only [Fin.castSucc_zero] at hih
    have heq : (∑ r : Fin n, |f r.castSucc.castSucc - f r.succ.castSucc|) =
        ∑ r : Fin n, |f r.castSucc.castSucc - f r.castSucc.succ| :=
      Finset.sum_congr rfl fun r _ => by rw [show r.succ.castSucc = r.castSucc.succ from Fin.ext rfl]
    rw [heq] at hih; rw [Fin.sum_univ_castSucc, show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl]
    linarith [abs_sub_le (f 0) (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))]

section MultiRound

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  (H : MultiTables ι dom outBits) (O_real O_sim : Q → Resp)

/-- **Multi-Round (`qD`-round) Adaptive Classical-Oracle Hybrid Telescoping.** -/
theorem multi_round_hybrid_telescope_prob_le :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      ∑ r : Fin qD,
        |interactiveProb A H (hybridClassicalOracle O_real O_sim r.castSucc) -
          interactiveProb A H (hybridClassicalOracle O_real O_sim r.succ)| := by
  simpa using abs_sub_le_sum_fin_succ fun r : Fin (qD + 1) =>
    interactiveProb A H (hybridClassicalOracle O_real O_sim r)

/-- Probability that `A` measures a query satisfying `Bad` at round `r`. -/
noncomputable def roundEventProb (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] (r : Fin qD) : ℝ :=
  ∑ qsPrev : Fin r.val → Q, ∑ q : Q,
    if Bad q then
      ‖coordProj {s | A.queryExtract r s = q}
        (branchStateAux A H O_dec r.val (Nat.le_of_lt r.isLt) qsPrev)‖ ^ 2
    else 0

/-- Probability that `A` queries `q` with `O_real q ≠ O_sim q` at round `r` of the hybrid game. -/
noncomputable def roundDisagreeProb (r : Fin qD) : ℝ :=
  roundEventProb A H (hybridClassicalOracle O_real O_sim r.castSucc) (fun q => O_real q ≠ O_sim q) r

/-- Monotonicity of `roundEventProb` under predicate implication. -/
theorem roundEventProb_mono (O_dec : Fin qD → Q → Resp)
    {P₁ P₂ : Q → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (himp : ∀ q, P₁ q → P₂ q) (r : Fin qD) :
    roundEventProb A H O_dec P₁ r ≤ roundEventProb A H O_dec P₂ r :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun q _ => by
    by_cases h1 : P₁ q
    · simp [h1, himp q h1]
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity

private theorem branchStateAux_eq_of_agree_lt (O₁ O₂ : Fin qD → Q → Resp) :
    ∀ (m : ℕ) (hm : m ≤ qD) (qs : Fin m → Q),
      (∀ k : Fin m, O₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ (qs k) =
        O₂ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ (qs k)) →
      branchStateAux A H O₁ m hm qs = branchStateAux A H O₂ m hm qs
  | 0, _, _, _ => rfl
  | m + 1, hm, qs, hagree => by
    dsimp only [branchStateAux]
    rw [branchStateAux_eq_of_agree_lt O₁ O₂ m (Nat.le_of_succ_le hm)
        (fun k => qs k.castSucc) (fun k => hagree k.castSucc),
      show realizeTranscript hm O₁ qs = realizeTranscript hm O₂ qs from
        funext fun k => Prod.ext rfl (hagree k)]

private theorem sum_norm_sq_filter_round_eq (O_dec : Fin qD → Q → Resp)
    (Bad : Q → Prop) [DecidablePred Bad] (r : Fin qD) :
    ∀ (m : ℕ) (hm : m ≤ qD) (hrm : r.val < m),
      ∑ qs : Fin m → Q,
          (if Bad (qs ⟨r.val, hrm⟩) then ‖branchStateAux A H O_dec m hm qs‖ ^ 2 else 0) =
        roundEventProb A H O_dec Bad r
  | 0, _, hrm => absurd hrm (Nat.not_lt_zero _)
  | m + 1, hm, hrm => by
    rw [Fintype.sum_equiv (finSuccEquiv Q m) _
      (fun p => if Bad (snocFin p.1 p.2 ⟨r.val, hrm⟩) then
        ‖branchStateAux A H O_dec (m + 1) hm (snocFin p.1 p.2)‖ ^ 2 else 0)
      (fun qs => by simp only [finSuccEquiv, Equiv.coe_fn_mk,
        show snocFin (fun k : Fin m => qs k.castSucc) (qs (Fin.last m)) = qs from
          (finSuccEquiv Q m).left_inv qs]),
      Fintype.sum_prod_type]
    by_cases heqm : r.val = m
    · have hsub : ∀ qsPrev qLast,
          (if Bad (snocFin qsPrev qLast ⟨r.val, hrm⟩) then
            ‖branchStateAux A H O_dec (m + 1) hm (snocFin qsPrev qLast)‖ ^ 2 else 0) =
          if Bad qLast then
            ‖coordProj {s | A.queryExtract ⟨m, hm⟩ s = qLast}
              (branchStateAux A H O_dec m (Nat.le_of_succ_le hm) qsPrev)‖ ^ 2 else 0 :=
        fun qsPrev qLast => by
          rw [show (⟨r.val, hrm⟩ : Fin (m + 1)) = Fin.last m from Fin.ext heqm, snocFin_last]
          split_ifs
          · exact branchStateAux_succ_norm_sq A H O_dec hm qsPrev qLast
          · rfl
      simp_rw [hsub]; rcases r with ⟨rv, hrv⟩; dsimp only at heqm; subst heqm; rfl
    · have hlt : r.val < m := by omega
      have hinner : ∀ qsPrev,
          ∑ qLast : Q,
            (if Bad (snocFin qsPrev qLast ⟨r.val, hrm⟩) then
              ‖branchStateAux A H O_dec (m + 1) hm (snocFin qsPrev qLast)‖ ^ 2 else 0) =
          if Bad (qsPrev ⟨r.val, hlt⟩) then
            ‖branchStateAux A H O_dec m (Nat.le_of_succ_le hm) qsPrev‖ ^ 2 else 0 := by
        intro qsPrev
        have hval : ∀ qLast, snocFin qsPrev qLast ⟨r.val, hrm⟩ = qsPrev ⟨r.val, hlt⟩ :=
          fun _ => by simp [snocFin, hlt]
        simp_rw [hval]
        by_cases hbad : Bad (qsPrev ⟨r.val, hlt⟩)
        · simp only [hbad, ↓reduceIte]; simp_rw [branchStateAux_succ_norm_sq]
          exact sum_norm_sq_coordProj_fiber (A.queryExtract ⟨m, hm⟩) _
        · simp [hbad]
      simp_rw [hinner]
      exact sum_norm_sq_filter_round_eq O_dec Bad r m (Nat.le_of_succ_le hm) hlt

/-- **Per-round hybrid step bound.** -/
theorem hybrid_step_le_roundDisagreeProb (r : Fin qD) :
    |interactiveProb A H (hybridClassicalOracle O_real O_sim r.castSucc) -
      interactiveProb A H (hybridClassicalOracle O_real O_sim r.succ)| ≤
      roundDisagreeProb A H O_real O_sim r := by
  let O₁ := hybridClassicalOracle (qD := qD) O_real O_sim r.castSucc
  let O₂ := hybridClassicalOracle (qD := qD) O_real O_sim r.succ
  let Bad : Q → Prop := fun q => O_real q ≠ O_sim q
  have hagree : ∀ (qs : Fin qD → Q), ¬ Bad (qs r) → ∀ k : Fin qD, O₁ k (qs k) = O₂ k (qs k) := fun qs hg k => by
    have heq : O_real (qs r) = O_sim (qs r) := not_not.mp hg
    dsimp only [O₁, O₂, hybridClassicalOracle]
    by_cases hlt : k.val < r.val
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · by_cases heqr : k.val = r.val
      · have : k = r := Fin.ext heqr; subst this; simp [heq]
      · simp [hlt, show ¬ k.val < r.val + 1 by omega]
  have hcancel : interactiveProb A H O₁ - interactiveProb A H O₂ =
      (∑ qs, if Bad (qs r) then measProb (A.outProj (realizeTranscript (le_refl qD) O₁ qs))
        (runInteractiveQAlg A H O₁ qs) else 0) -
      (∑ qs, if Bad (qs r) then measProb (A.outProj (realizeTranscript (le_refl qD) O₂ qs))
        (runInteractiveQAlg A H O₂ qs) else 0) := by
    unfold interactiveProb; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun qs _ => ?_
    by_cases hb : Bad (qs r)
    · simp [hb]
    · simp only [hb, ↓reduceIte, sub_self]
      rw [show runInteractiveQAlg A H O₁ qs = runInteractiveQAlg A H O₂ qs from
          branchStateAux_eq_of_agree_lt A H O₁ O₂ qD (le_refl qD) qs (hagree qs hb),
        show realizeTranscript (le_refl qD) O₁ qs = realizeTranscript (le_refl qD) O₂ qs from
          funext fun k => Prod.ext rfl (hagree qs hb k), sub_self]
  have hbound : ∀ O : Fin qD → Q → Resp,
      (∑ qs, if Bad (qs r) then measProb (A.outProj (realizeTranscript (le_refl qD) O qs))
        (runInteractiveQAlg A H O qs) else 0) ≤ roundEventProb A H O Bad r := fun O =>
    (Finset.sum_le_sum fun _ _ => by split_ifs; exact (A.outProj_isProj _).norm_sq_le _; exact le_rfl).trans_eq
      (sum_norm_sq_filter_round_eq A H O Bad r qD (le_refl qD) r.isLt)
  have hev_eq : roundEventProb A H O₂ Bad r = roundEventProb A H O₁ Bad r :=
    Finset.sum_congr rfl fun qsPrev _ => Finset.sum_congr rfl fun _ _ => by
      rw [branchStateAux_eq_of_agree_lt A H O₂ O₁ r.val (Nat.le_of_lt r.isLt) qsPrev fun k => by
        simp [O₁, O₂, hybridClassicalOracle, k.isLt, Nat.lt_succ_of_lt k.isLt]]
  have hnn : ∀ O : Fin qD → Q → Resp, 0 ≤ ∑ qs, if Bad (qs r) then
      measProb (A.outProj (realizeTranscript (le_refl qD) O qs)) (runInteractiveQAlg A H O qs) else 0 :=
    fun _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact measProb_nonneg _ _; exact le_rfl
  rw [hcancel]; unfold roundDisagreeProb
  exact abs_sub_le_iff.mpr ⟨by linarith [hbound O₁, hnn O₂], by linarith [hbound O₂, hev_eq, hnn O₁]⟩

/-- **Multi-Round Disagreement Bound.** -/
theorem multi_round_disagree_prob_le :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      ∑ r : Fin qD, roundDisagreeProb A H O_real O_sim r :=
  (multi_round_hybrid_telescope_prob_le A H O_real O_sim).trans
    (Finset.sum_le_sum fun r _ => hybrid_step_le_roundDisagreeProb A H O_real O_sim r)

/-- **Multi-Round Bad-Event Bound.** -/
theorem multi_round_bad_event_prob_le (Bad : Q → Prop) [DecidablePred Bad]
    (hbad : ∀ q : Q, O_real q ≠ O_sim q → Bad q) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      ∑ r : Fin qD, roundEventProb A H (hybridClassicalOracle O_real O_sim r.castSucc) Bad r :=
  (multi_round_disagree_prob_le A H O_real O_sim).trans
    (Finset.sum_le_sum fun r _ => roundEventProb_mono A H _ hbad r)

/-- **Multi-Round Uniform Per-Round Bound.** -/
theorem multi_round_uniform_bound_prob_le (ε : ℝ)
    (hε : ∀ r : Fin qD, roundDisagreeProb A H O_real O_sim r ≤ ε) :
    |interactiveProb A H (fun _ => O_real) - interactiveProb A H (fun _ => O_sim)| ≤
      (qD : ℝ) * ε :=
  (multi_round_disagree_prob_le A H O_real O_sim).trans <|
    (Finset.sum_le_sum fun r _ => hε r).trans_eq (by simp [Finset.sum_const])

end MultiRound

/-! ## Xiphos 7-oracle specialization -/

/-- Domain family of Xiphos's seven random oracles. -/
abbrev xiphosQDom (T : XiphosTypes) (i : XiphosOracleId) : Type := (xiphosOracleSpec T).domain i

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
  | .H_KDF => @instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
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
  | .H_KDF => @instDecidableEqProd T.ClassicalSS (T.Epk × T.SharedSecret) T.decEqClassicalSS
      (@instDecidableEqProd T.Epk T.SharedSecret T.decEqEpk T.decEqSharedSecret)

/-- Bijection between `DecapQuery T` and `T.Epk × T.AeadCt × T.Ct`. -/
def decapQueryEquiv (T : XiphosTypes) : DecapQuery T ≃ T.Epk × T.AeadCt × T.Ct where
  toFun q := (q.epk, q.aeadCt, q.ctX)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv q := by cases q; rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- `Fintype` instance for `DecapQuery T` pulled back along `decapQueryEquiv`. -/
@[instance_reducible] def instFintypeDecapQuery (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  Fintype.ofEquiv _ (decapQueryEquiv T).symm

/-- Bijection between `U12Outcome α` and `Unit ⊕ Unit ⊕ α`. -/
def u12OutcomeEquiv (α : Type) : U12Outcome α ≃ Unit ⊕ Unit ⊕ α where
  toFun | .botStage1 => .inl () | .botStage2 => .inr (.inl ()) | .note v => .inr (.inr v)
  invFun | .inl () => .botStage1 | .inr (.inl ()) => .botStage2 | .inr (.inr v) => .note v
  left_inv o := by cases o <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (⟨⟩ | _) <;> rfl

/-- `Fintype` instance for `U12Outcome α` pulled back along `u12OutcomeEquiv`. -/
@[instance_reducible] def instFintypeU12Outcome (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  Fintype.ofEquiv _ (u12OutcomeEquiv α).symm

/-- Decoding maps from `BitVec m` into the seven `xiphosOracleSpec T` range types. -/
structure XiphosOracleCodec (T : XiphosTypes) (m : ℕ) where
  toSeed : BitVec m → T.Seed
  toCtHash : BitVec m → T.CtHash
  toSharedSecret : BitVec m → T.SharedSecret
  toPkHash : BitVec m → T.PkHash
  toFoRand : BitVec m → T.FoRand
  toAeadKey : BitVec m → T.AeadKey

/-- Convert a 7-oracle bit-vector table family into `(xiphosOracleSpec T).Tables`. -/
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
