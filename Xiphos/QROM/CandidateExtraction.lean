module

public import Xiphos.QROM.LocalValidation
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.MultiOracle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Candidate Extraction, Private Recording, and Round-Recorder Hybrids

Formalizes deterministic first-candidate extraction from a compressed random-oracle database,
unitary recording into an immutable private register, the exact candidate-recorder commutator
bound against `compO`, suffix disturbance accounting strictly by `.H_FO` queries, and the
`ℕ`-recursive round-recorder hybrid telescoping bound used to discharge live extraction.

## What is here

* **Deterministic first-candidate extraction**: `firstCandidate` scans `(List.finRange M, msgEnum)`
  in fixed order and returns the first `some (j, msg)` satisfying `pred j msg (D (msg, pubPkh j))`,
  with `firstCandidate_sound`, `firstCandidate_none_iff`, `firstCandidate_isSome_iff`, and
  `firstCandidate_twoValued_fiber` (showing single-coordinate updates affect the result only on a
  bounded subset `T` to a single replacement value when `pubPkh` is injective).
* **Immutable private record register and recorder unitary**: `PrivateRecord`, `toRecordList`,
  `CandState`, `writeRecordSlotUnitary`, and `candRecordOp` (modeled via the involution
  `swapVal none (some c)` in slot `r : Fin qD`, zero `▸` casts), proving unitarity, involutivity,
  exact commutativity across distinct slots, and the two-valued branching decomposition
  `V₀ (I - P_T) + V₁ P_T`.
* **Candidate-recorder commutator bound**: `TwoValuedFiber`, `norm_comm_candRecordOp_compO_le`
  (`‖[E_q, compO m] ψ‖ ≤ 4 * √(2 * p) * ‖ψ‖` on arbitrary entangled states, no `ValidCompState`),
  and its specialization `norm_comm_firstCandidate_record_compO_le`.
* **Suffix disturbance accounting**: `SuffixStep`, `suffixStepsFOQueryCount`, `runSuffixSteps`, and
  `live_suffix_candidate_disturb_le`, moving `E_r` past a suffix of `k` `.H_FO` queries and
  arbitrary commuting operations at cost at most `k * 4 * √(2 * p)`.
* **Generic round-recorder hybrid runner**: `RoundSpec`, `runHybrid`, `hybridDiag`,
  `hybridRecord`, `abs_measProb_extract_hybrid_le`
  (`≤ 2 * √2 * qD * (1 + 2 * qFO) * √p`), `abs_measProb_extract_hybrid_spread_le`, and
  `extract_bound_le_gammaSpreadError`.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Public deterministic first-candidate extraction -/

private theorem list_findSome?_congr {α β : Type*} {L : List α} {f g : α → Option β}
    (h : ∀ a ∈ L, f a = g a) : L.findSome? f = L.findSome? g := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons, h a (by simp)]
    cases g a with
    | some _ => rfl
    | none => exact ih fun x hx => h x (by simp [hx])

/-- Helper characterizing how updating a single input `a₀` (with `f a₀ = none`) affects
`List.findSome?` on a duplicate-free list. -/
private theorem list_findSome_update_of_nodup {α β : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {a₀ : α} {f : α → Option β} (h0 : f a₀ = none) :
    ∃ flag : Bool, ∀ g : α → Option β, (∀ a, a ≠ a₀ → g a = f a) →
      L.findSome? g = if flag then (g a₀).or (L.findSome? f) else L.findSome? f := by
  induction L with
  | nil => exact ⟨false, fun _ _ => rfl⟩
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_rest⟩
    by_cases ha : a = a₀
    · subst ha
      refine ⟨true, fun g hg => ?_⟩
      have hrest : rest.findSome? g = rest.findSome? f :=
        list_findSome?_congr fun x hx => hg x (fun heq => hnotmem (by rwa [← heq]))
      simp only [List.findSome?_cons, h0, hrest, ↓reduceIte]
      cases g a <;> rfl
    · cases hfa : f a with
      | some b =>
        refine ⟨false, fun g hg => ?_⟩
        simp only [List.findSome?_cons, hg a ha, hfa, Bool.false_eq_true, ↓reduceIte]
      | none =>
        obtain ⟨flag, hflag⟩ := ih hnd_rest
        refine ⟨flag, fun g hg => ?_⟩
        simp only [List.findSome?_cons, hg a ha, hfa]
        exact hflag g hg

/-- Public, computable, deterministic first-candidate extractor scanning `(j, msg)` over
`List.finRange M` and `msgEnum` in fixed lexicographic order. -/
def firstCandidate {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg)
    (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) : Option (Fin M × Msg) :=
  (List.finRange M).findSome? fun j =>
    msgEnum.findSome? fun msg =>
      if pred j msg (D (msg, pubPkh j)) then some (j, msg) else none

/-- Flatten `firstCandidate` to a single `List.findSome?` over the product enumeration. -/
private theorem firstCandidate_eq_flatMap {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg)
    (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) :
    firstCandidate msgEnum pubPkh pred D =
      ((List.finRange M).flatMap fun j => msgEnum.map fun msg => (j, msg)).findSome?
        fun p => if pred p.1 p.2 (D (p.2, pubPkh p.1)) then some p else none := by
  unfold firstCandidate
  induction List.finRange M with
  | nil => rfl
  | cons j js ih =>
    simp only [List.findSome?_cons, List.flatMap_cons, List.findSome?_append, ih]
    have hmap : ∀ (ms : List Msg),
        (ms.map fun msg => (j, msg)).findSome?
          (fun p => if pred p.1 p.2 (D (p.2, pubPkh p.1)) then some p else none) =
        ms.findSome? fun msg =>
          if pred j msg (D (msg, pubPkh j)) then some (j, msg) else none := fun ms => by
      induction ms with
      | nil => rfl
      | cons msg rest ihm =>
        simp only [List.map_cons, List.findSome?_cons, ihm]
    rw [hmap]
    cases msgEnum.findSome? fun msg =>
      if pred j msg (D (msg, pubPkh j)) then some (j, msg) else none <;> rfl

/-- **Soundness of `firstCandidate`.** Any returned `(j, msg)` lies in `msgEnum` and satisfies
`pred j msg (D (msg, pubPkh j)) = true`. -/
theorem firstCandidate_sound {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) {j : Fin M} {msg : Msg}
    (h : firstCandidate msgEnum pubPkh pred D = some (j, msg)) :
    msg ∈ msgEnum ∧ pred j msg (D (msg, pubPkh j)) = true := by
  rw [firstCandidate_eq_flatMap] at h
  have hmem := List.exists_of_findSome?_eq_some h
  rcases hmem with ⟨p, hp_mem, hp_val⟩
  rw [List.mem_flatMap] at hp_mem
  rcases hp_mem with ⟨j', _, hp_map⟩
  rw [List.mem_map] at hp_map
  rcases hp_map with ⟨msg', hmsg_mem, rfl⟩
  by_cases hp : pred j' msg' (D (msg', pubPkh j')) = true
  · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp_val
    rcases hp_val with ⟨rfl, rfl⟩
    exact ⟨hmsg_mem, hp⟩
  · simp [hp] at hp_val

/-- `firstCandidate` returns `none` iff no `(j, msg)` with `msg ∈ msgEnum` satisfies `pred`. -/
theorem firstCandidate_none_iff {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) :
    firstCandidate msgEnum pubPkh pred D = none ↔
      ∀ j : Fin M, ∀ msg ∈ msgEnum, pred j msg (D (msg, pubPkh j)) = false := by
  rw [firstCandidate_eq_flatMap, List.findSome?_eq_none_iff]
  constructor
  · intro hall j msg hmsg
    have h := hall (j, msg) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨msg, hmsg, rfl⟩⟩)
    cases hp : pred j msg (D (msg, pubPkh j)) with
    | false => rfl
    | true => simp [hp] at h
  · intro hall p hp
    rw [List.mem_flatMap] at hp
    rcases hp with ⟨j, _, hpm⟩
    rw [List.mem_map] at hpm
    rcases hpm with ⟨msg, hmsg, rfl⟩
    simp [hall j msg hmsg]

/-- **Completeness of `firstCandidate`.** Given a complete enumeration `msgEnum`,
`firstCandidate` succeeds iff some `(j, msg)` satisfies `pred`. -/
theorem firstCandidate_isSome_iff {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (hcomp : ∀ msg : Msg, msg ∈ msgEnum)
    (pubPkh : Fin M → PkHash) (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) :
    (firstCandidate msgEnum pubPkh pred D).isSome ↔
      ∃ j : Fin M, ∃ msg : Msg, pred j msg (D (msg, pubPkh j)) = true := by
  constructor
  · intro h
    cases hc : firstCandidate msgEnum pubPkh pred D with
    | none => simp [hc] at h
    | some p => exact ⟨p.1, p.2, (firstCandidate_sound msgEnum pubPkh pred D hc).2⟩
  · rintro ⟨j, msg, hp⟩
    cases hc : firstCandidate msgEnum pubPkh pred D with
    | some _ => rfl
    | none =>
      have hf := (firstCandidate_none_iff msgEnum pubPkh pred D).mp hc j msg (hcomp msg)
      simp [hf] at hp

/-- Single-coordinate fiber property of a database extractor: varying `D x` over
`Option (BitVec m)` produces either a constant result or a two-valued switch across a subset `T`
of relative size at most `p`. -/
def TwoValuedFiber {X α : Type*} [DecidableEq X] {m : ℕ}
    (C : DB X m → Option α) (p : ℝ) : Prop :=
  ∀ x (D_rest : DBRest X m x),
    (∀ d₁ d₂, C (dbMerge x D_rest d₁) = C (dbMerge x D_rest d₂)) ∨
    (∃ (T : Finset (BitVec m)) (c₀ c₁ : Option α),
      (T.card : ℝ) / (2 ^ m : ℝ) ≤ p ∧
      ∀ d, C (dbMerge x D_rest d) = if inSubsetOpt T d then c₁ else c₀)

/-- Monotonicity of `TwoValuedFiber` in the density bound `p`. -/
theorem TwoValuedFiber.mono {X α : Type*} [DecidableEq X] {m : ℕ}
    {C : DB X m → Option α} {p₁ p₂ : ℝ} (h : TwoValuedFiber C p₁) (hp : p₁ ≤ p₂) :
    TwoValuedFiber C p₂ := fun x D_rest => by
  rcases h x D_rest with hc | ⟨T, c₀, c₁, hT, heq⟩
  · exact Or.inl hc
  · exact Or.inr ⟨T, c₀, c₁, hT.trans hp, heq⟩

/-- **Two-valued fiber lemma for `firstCandidate`.** When `msgEnum` is duplicate-free, `pubPkh` is
injective (no `H_pk` collision), `pred` rejects `none`, and every `(j, msg)` accepts at most
fraction `p` of `BitVec m`, `firstCandidate` satisfies `TwoValuedFiber` with parameter `p`. -/
theorem firstCandidate_twoValued_fiber {M : ℕ} {Msg PkHash : Type*}
    [DecidableEq Msg] [DecidableEq PkHash] {m : ℕ}
    (msgEnum : List Msg) (hnd : msgEnum.Nodup)
    (pubPkh : Fin M → PkHash) (hinj : Function.Injective pubPkh)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (hnone : ∀ j msg, pred j msg none = false)
    {p : ℝ}
    (hfrac : ∀ j msg,
      ((Finset.univ.filter fun y : BitVec m => pred j msg (some y) = true).card : ℝ) /
        (2 ^ m : ℝ) ≤ p) :
    TwoValuedFiber (firstCandidate msgEnum pubPkh pred) p := by
  intro ⟨msg_x, pkh_x⟩ D_rest
  by_cases hj : ∃ j₀ : Fin M, pubPkh j₀ = pkh_x
  · rcases hj with ⟨j₀, rfl⟩
    let L : List (Fin M × Msg) :=
      (List.finRange M).flatMap fun j => msgEnum.map fun msg => (j, msg)
    have hL_nd : L.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun j _ => hnd.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange M).pairwise_of_forall_ne fun j₁ _ j₂ _ hne => ?_
      intro a ha1 ha2
      rw [List.mem_map] at ha1 ha2
      rcases ha1 with ⟨_, _, rfl⟩
      rcases ha2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    let f : Fin M × Msg → Option (Fin M × Msg) := fun q =>
      if pred q.1 q.2 (dbMerge (msg_x, pubPkh j₀) D_rest none (q.2, pubPkh q.1))
      then some q else none
    have hagree : ∀ (d : Option (BitVec m)) (q : Fin M × Msg), q ≠ (j₀, msg_x) →
        (if pred q.1 q.2 (dbMerge (msg_x, pubPkh j₀) D_rest d (q.2, pubPkh q.1))
         then some q else none) = f q := fun d q hne => by
      have hcoord : (q.2, pubPkh q.1) ≠ (msg_x, pubPkh j₀) := fun heq => by
        rcases Prod.mk.inj heq with ⟨hm, hp⟩
        exact hne (Prod.ext (hinj hp) hm)
      simp only [f, dbMerge_ne hcoord]
    obtain ⟨flag, hflag⟩ := list_findSome_update_of_nodup hL_nd (a₀ := (j₀, msg_x)) (f := f)
      (by simp [f, hnone])
    have heval : ∀ d : Option (BitVec m),
        firstCandidate msgEnum pubPkh pred (dbMerge (msg_x, pubPkh j₀) D_rest d) =
          if flag then
            (if pred j₀ msg_x d then some (j₀, msg_x) else none).or (L.findSome? f)
          else L.findSome? f := fun d => by
      rw [firstCandidate_eq_flatMap]
      have h := hflag
        (fun q => if pred q.1 q.2 (dbMerge (msg_x, pubPkh j₀) D_rest d (q.2, pubPkh q.1))
                  then some q else none)
        (hagree d)
      simpa only [dbMerge_self] using h
    cases flag
    · left; intro d₁ d₂; simp [heval]
    · right
      let T : Finset (BitVec m) :=
        Finset.univ.filter fun y : BitVec m => pred j₀ msg_x (some y) = true
      refine ⟨T, L.findSome? f, some (j₀, msg_x), hfrac j₀ msg_x, fun d => ?_⟩
      rw [heval d]
      cases d with
      | none => simp [inSubsetOpt, hnone]
      | some y =>
        simp only [inSubsetOpt, T, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
        by_cases hy : pred j₀ msg_x (some y) = true <;> simp [hy]
  · left; intro d₁ d₂
    rw [firstCandidate_eq_flatMap, firstCandidate_eq_flatMap]
    refine list_findSome?_congr fun q _ => ?_
    have hcoord : (q.2, pubPkh q.1) ≠ (msg_x, pkh_x) := fun heq =>
      hj ⟨q.1, (Prod.mk.inj heq).2⟩
    simp only [dbMerge_ne hcoord]

/-! ## Immutable private candidate register and recorder unitary -/

/-- Finite immutable private register holding up to `qD` candidate slots. Each slot is `none`
before recording and `some c` (with `c : Option α`) once recorded. -/
abbrev PrivateRecord (α : Type*) (qD : ℕ) := Fin qD → Option (Option α)

/-- Empty private candidate register with every slot unrecorded (`none`). -/
def emptyRecord (α : Type*) (qD : ℕ) : PrivateRecord α qD := fun _ => none

/-- Materialize the private register as a plain `List (Option α)` indexed by `0..qD-1`. -/
def toRecordList {α : Type*} {qD : ℕ} (L : PrivateRecord α qD) : List (Option α) :=
  (List.finRange qD).map fun r => (L r).join

/-- Joint Hilbert-space state combining the compressed-oracle registers with `PrivateRecord`. -/
abbrev CandState (X Z α : Type*) (m qD : ℕ) :=
  QState (X × BitVec m × (Z × PrivateRecord α qD) × DB X m)

/-- Unitary writing a fixed candidate value `c` into private slot `r` via the involution
`swapVal none (some c)`. -/
def writeRecordSlotUnitary {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (c : Option α) :
    CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD :=
  involUnitary fun t =>
    (t.1, t.2.1, (t.2.2.1.1, Function.update t.2.2.1.2 r (swapVal none (some c) (t.2.2.1.2 r))),
      t.2.2.2)

/-- Evaluation rule for `writeRecordSlotUnitary`. -/
@[simp] theorem writeRecordSlotUnitary_apply {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (c : Option α) (ψ : CandState X Z α m qD)
    (x : X) (y : BitVec m) (z : Z) (L : PrivateRecord α qD) (D : DB X m) :
    writeRecordSlotUnitary r c ψ (x, y, (z, L), D) =
      ψ (x, y, (z, Function.update L r (swapVal none (some c) (L r))), D) := rfl

/-- `writeRecordSlotUnitary` is involutive. -/
theorem writeRecordSlotUnitary_apply_self {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (c : Option α) (ψ : CandState X Z α m qD) :
    writeRecordSlotUnitary r c (writeRecordSlotUnitary r c ψ) = ψ := by
  ext ⟨x, y, ⟨z, L⟩, D⟩
  simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `writeRecordSlotUnitary` is unitary. -/
theorem writeRecordSlotUnitary_isUnitary {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype α] [DecidableEq α] {m qD : ℕ} (r : Fin qD) (c : Option α) :
    IsUnitary (writeRecordSlotUnitary (X := X) (Z := Z) (m := m) r c) := by
  intro ψ φ
  let f : X × BitVec m × (Z × PrivateRecord α qD) × DB X m →
      X × BitVec m × (Z × PrivateRecord α qD) × DB X m :=
    fun t => (t.1, t.2.1,
      (t.2.2.1.1, Function.update t.2.2.1.2 r (swapVal none (some c) (t.2.2.1.2 r))), t.2.2.2)
  have hinv : Function.Involutive f := fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [f, Function.update_self, Function.update_idem, swapVal_involutive]
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }
    _ _ fun _ => rfl

/-- `writeRecordSlotUnitary` commutes identically with `compO m`. -/
theorem writeRecordSlotUnitary_comm_compO {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (r : Fin qD) (c : Option α) (ψ : CandState X Z α m qD) :
    writeRecordSlotUnitary r c (compO m ψ) = compO m (writeRecordSlotUnitary r c ψ) := by
  ext ⟨x, y, ⟨z, L⟩, D⟩
  rfl

/-- Candidate-recorder unitary `E_r` writing `C D` into immutable private slot `r`. -/
def candRecordOp {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) :
    CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD :=
  involUnitary fun t =>
    (t.1, t.2.1,
      (t.2.2.1.1, Function.update t.2.2.1.2 r (swapVal none (some (C t.2.2.2)) (t.2.2.1.2 r))),
      t.2.2.2)

/-- Evaluation rule for `candRecordOp`. -/
@[simp] theorem candRecordOp_apply {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) (ψ : CandState X Z α m qD)
    (x : X) (y : BitVec m) (z : Z) (L : PrivateRecord α qD) (D : DB X m) :
    candRecordOp r C ψ (x, y, (z, L), D) =
      ψ (x, y, (z, Function.update L r (swapVal none (some (C D)) (L r))), D) := rfl

/-- `candRecordOp` is involutive. -/
theorem candRecordOp_apply_self {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) (ψ : CandState X Z α m qD) :
    candRecordOp r C (candRecordOp r C ψ) = ψ := by
  ext ⟨x, y, ⟨z, L⟩, D⟩
  simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `candRecordOp` is unitary. -/
theorem candRecordOp_isUnitary {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype α] [DecidableEq α] {m qD : ℕ} (r : Fin qD) (C : DB X m → Option α) :
    IsUnitary (candRecordOp (X := X) (Z := Z) (m := m) r C) := by
  intro ψ φ
  let f : X × BitVec m × (Z × PrivateRecord α qD) × DB X m →
      X × BitVec m × (Z × PrivateRecord α qD) × DB X m :=
    fun t => (t.1, t.2.1,
      (t.2.2.1.1, Function.update t.2.2.1.2 r (swapVal none (some (C t.2.2.2)) (t.2.2.1.2 r))),
      t.2.2.2)
  have hinv : Function.Involutive f := fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [f, Function.update_self, Function.update_idem, swapVal_involutive]
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv { toFun := f, invFun := f, left_inv := hinv, right_inv := hinv }
    _ _ fun _ => rfl

/-- Recorders writing to distinct private slots `r₁ ≠ r₂` commute identically. -/
theorem candRecordOp_comm_ne {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    {r₁ r₂ : Fin qD} (hne : r₁ ≠ r₂) (C₁ C₂ : DB X m → Option α)
    (ψ : CandState X Z α m qD) :
    candRecordOp r₁ C₁ (candRecordOp r₂ C₂ ψ) = candRecordOp r₂ C₂ (candRecordOp r₁ C₁ ψ) := by
  ext ⟨x, y, ⟨z, L⟩, D⟩
  simp only [candRecordOp_apply, Function.update_of_ne hne.symm, Function.update_of_ne hne]
  rw [Function.update_comm hne.symm]

/-- **Immutability:** on a state where slot `r` already stores `some c`, running a recorder on any
other slot `r' ≠ r` preserves slot `r = some c`. -/
theorem candRecordOp_preserves_other_slot {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    {r r' : Fin qD} (hne : r ≠ r') (C' : DB X m → Option α) (c : Option α)
    {ψ : CandState X Z α m qD}
    (hsupp : ∀ x y z L D, L r ≠ some c → ψ (x, y, (z, L), D) = 0) :
    ∀ x y z L D, L r ≠ some c → candRecordOp r' C' ψ (x, y, (z, L), D) = 0 := by
  intro x y z L D hne_c
  rw [candRecordOp_apply]
  exact hsupp x y z _ D (by simpa [Function.update_of_ne hne] using hne_c)

/-- Two-valued fiber expansion: whenever `d ↦ C (dbMerge x D_rest d)` equals
`if inSubsetOpt T d then c₁ else c₀`, `candRecordOp r C` decomposes on that fiber as
`V₀ (I - P_T) + V₁ P_T`. -/
theorem candRecordOp_apply_merge_twoValued {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (r : Fin qD) (C : DB X m → Option α)
    (x : X) (D_rest : DBRest X m x) (T : Finset (BitVec m)) (c₀ c₁ : Option α)
    (htwo : ∀ d, C (dbMerge x D_rest d) = if inSubsetOpt T d then c₁ else c₀)
    (ψ : CandState X Z α m qD) (y : BitVec m) (z : Z) (L : PrivateRecord α qD)
    (d : Option (BitVec m)) :
    candRecordOp r C ψ (x, y, (z, L), dbMerge x D_rest d) =
      (if inSubsetOpt T d then writeRecordSlotUnitary r c₁ ψ (x, y, (z, L), dbMerge x D_rest d)
       else writeRecordSlotUnitary r c₀ ψ (x, y, (z, L), dbMerge x D_rest d)) := by
  rw [candRecordOp_apply, htwo d]
  by_cases hd : inSubsetOpt T d <;> simp [hd]

/-! ## Candidate-recorder commutator bound against `compO` -/

/-- Helper swapping `L` out of `BitVec m × PrivateRecord α qD × Option (BitVec m)` to sum
`norm_sq_comm_subsetProjPair_compOLocal` across all private register values `L`. -/
private theorem norm_sq_comm_twoValued_fiber {α : Type*} [Fintype α] [DecidableEq α]
    {m qD : ℕ} (r : Fin qD) (T : Finset (BitVec m)) (c₀ c₁ : Option α)
    (φ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :
    let sw (c : Option α) (L : PrivateRecord α qD) : PrivateRecord α qD :=
      Function.update L r (swapVal none (some c) (L r))
    let recF (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :
        QState (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
      WithLp.toLp 2 fun q =>
        χ (q.1, sw (if inSubsetOpt T q.2.2 then c₁ else c₀) q.2.1, q.2.2)
    let O (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :
        QState (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
      WithLp.toLp 2 fun q =>
        compOLocal m (WithLp.toLp 2 fun p => χ (p.1, q.2.1, p.2)) (q.1, q.2.2)
    ‖recF (O φ) - O (recF φ)‖ ^ 2 ≤ 32 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  intro sw recF O
  let P (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :
      QState (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
    WithLp.toLp 2 fun q => if inSubsetOpt T q.2.2 then χ q else 0
  have hV_norm : ∀ (c : Option α) (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))),
      ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m), ‖χ (q.1, sw c q.2.1, q.2.2)‖ ^ 2 =
        ‖χ‖ ^ 2 := fun c χ => by
    rw [QState.norm_sq_eq]
    have hinv : Function.Involutive (fun q : BitVec m × PrivateRecord α qD × Option (BitVec m) =>
        (q.1, sw c q.2.1, q.2.2)) := fun ⟨_, _, _⟩ => by
      simp [sw, Function.update_self, Function.update_idem, swapVal_involutive]
    let eSw : (BitVec m × PrivateRecord α qD × Option (BitVec m)) ≃
        (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
      { toFun := fun q => (q.1, sw c q.2.1, q.2.2)
        invFun := fun q => (q.1, sw c q.2.1, q.2.2)
        left_inv := hinv
        right_inv := hinv }
    exact Fintype.sum_equiv eSw _ _ fun _ => rfl
  set W : QState (BitVec m × PrivateRecord α qD × Option (BitVec m)) := P (O φ) - O (P φ)
  have hdecomp : ∀ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
      (recF (O φ) - O (recF φ)) q =
        W (q.1, sw c₁ q.2.1, q.2.2) - W (q.1, sw c₀ q.2.1, q.2.2) := by
    intro ⟨y, L, d⟩
    change recF (O φ) (y, L, d) - O (recF φ) (y, L, d) = _
    have hO_rec : O (recF φ) (y, L, d) =
        O (WithLp.toLp 2 fun q => φ (q.1, sw c₀ q.2.1, q.2.2)) (y, L, d) +
        O (P (WithLp.toLp 2 fun q => φ (q.1, sw c₁ q.2.1, q.2.2))) (y, L, d) -
        O (P (WithLp.toLp 2 fun q => φ (q.1, sw c₀ q.2.1, q.2.2))) (y, L, d) := by
      simp only [O, P, recF]
      have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
            φ (p.1, sw (if inSubsetOpt T p.2 then c₁ else c₀) L, p.2)) =
          (WithLp.toLp 2 fun p => φ (p.1, sw c₀ L, p.2)) +
          (WithLp.toLp 2 fun p => if inSubsetOpt T p.2 then φ (p.1, sw c₁ L, p.2) else 0) -
          (WithLp.toLp 2 fun p => if inSubsetOpt T p.2 then φ (p.1, sw c₀ L, p.2) else 0) := by
        ext ⟨y', d'⟩; by_cases hd' : inSubsetOpt T d' <;> simp [hd']
      rw [harg, map_sub, map_add]; rfl
    rw [hO_rec]
    simp only [recF, W, P, O, PiLp.sub_apply]
    by_cases hd : inSubsetOpt T d <;> simp [hd] <;> abel
  have hW_norm : ‖W‖ ^ 2 ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
    have hsplit : ∀ (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))),
        ‖χ‖ ^ 2 = ∑ L : PrivateRecord α qD,
          ‖(WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) => χ (p.1, L, p.2) :
            QState (BitVec m × Option (BitVec m)))‖ ^ 2 := fun χ => by
      rw [QState.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [QState.norm_sq_eq, Fintype.sum_prod_type]
    rw [hsplit W, hsplit φ, Finset.mul_sum]
    refine Finset.sum_le_sum fun L _ => ?_
    set ψL : QState (BitVec m × Option (BitVec m)) := WithLp.toLp 2 fun p => φ (p.1, L, p.2)
    have hWL : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) => W (p.1, L, p.2)) =
        subsetProjPair T (compOLocal m ψL) - compOLocal m (subsetProjPair T ψL) := by
      ext ⟨y, d⟩
      change (if inSubsetOpt T d then compOLocal m ψL (y, d) else 0) -
          compOLocal m (WithLp.toLp 2 fun p => if inSubsetOpt T p.2 then φ (p.1, L, p.2) else 0)
            (y, d) =
        subsetProjPair T (compOLocal m ψL) (y, d) - compOLocal m (subsetProjPair T ψL) (y, d)
      rfl
    rw [hWL]
    exact norm_sq_comm_subsetProjPair_compOLocal T ψL
  have htri : ‖recF (O φ) - O (recF φ)‖ ^ 2 ≤ 4 * ‖W‖ ^ 2 := by
    rw [QState.norm_sq_eq]
    have hterm : ∀ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
        ‖(recF (O φ) - O (recF φ)) q‖ ^ 2 ≤
          2 * ‖W (q.1, sw c₁ q.2.1, q.2.2)‖ ^ 2 + 2 * ‖W (q.1, sw c₀ q.2.1, q.2.2)‖ ^ 2 :=
      fun q => by
        rw [hdecomp q]
        have h := norm_sub_le (W (q.1, sw c₁ q.2.1, q.2.2)) (W (q.1, sw c₀ q.2.1, q.2.2))
        nlinarith [norm_nonneg (W (q.1, sw c₁ q.2.1, q.2.2) - W (q.1, sw c₀ q.2.1, q.2.2)),
          norm_nonneg (W (q.1, sw c₁ q.2.1, q.2.2)), norm_nonneg (W (q.1, sw c₀ q.2.1, q.2.2)),
          sq_nonneg (‖W (q.1, sw c₁ q.2.1, q.2.2)‖ - ‖W (q.1, sw c₀ q.2.1, q.2.2)‖)]
    calc ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
            ‖(recF (O φ) - O (recF φ)) q‖ ^ 2
        ≤ ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
            (2 * ‖W (q.1, sw c₁ q.2.1, q.2.2)‖ ^ 2 + 2 * ‖W (q.1, sw c₀ q.2.1, q.2.2)‖ ^ 2) :=
            Finset.sum_le_sum fun q _ => hterm q
      _ = 2 * ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
            ‖W (q.1, sw c₁ q.2.1, q.2.2)‖ ^ 2 +
          2 * ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
            ‖W (q.1, sw c₀ q.2.1, q.2.2)‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * ‖W‖ ^ 2 := by rw [hV_norm c₁ W, hV_norm c₀ W]; ring
  linarith

/-- **Candidate-recorder commutator bound against `compO`.** For any two-valued fiber extractor
`C` with subset density at most `p` and any entangled state `ψ` (no `ValidCompState` precondition),
`‖[candRecordOp r C, compO m] ψ‖ ≤ 4 * √(2 * p) * ‖ψ‖`. -/
theorem norm_comm_candRecordOp_compO_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) {p : ℝ} (hp_nn : 0 ≤ p)
    (htwo : TwoValuedFiber C p)
    (ψ : CandState X Z α m qD) :
    ‖candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ)‖ ≤
      4 * Real.sqrt (2 * p) * ‖ψ‖ := by
  let e : (X × BitVec m × (Z × PrivateRecord α qD) × DB X m) ≃
      (x : X) × Z × DBRest X m x × (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
    { toFun := fun ⟨x, y, ⟨z, L⟩, D⟩ => ⟨x, z, fun u => D u.1, (y, L, D x)⟩
      invFun := fun ⟨x, z, D_rest, (y, L, d)⟩ => (x, y, (z, L), dbMerge x D_rest d)
      left_inv := fun ⟨x, y, ⟨z, L⟩, D⟩ => by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun x' => ?_)))
        by_cases h : x' = x
        · subst h; simp
        · simp [dbMerge_ne h]
      right_inv := fun ⟨x, z, D_rest, (y, L, d)⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext ?_ (by simp))))
        exact funext fun u => by simp [dbMerge_ne u.2] }
  have hsum_re : ∀ (χ : CandState X Z α m qD),
      ‖χ‖ ^ 2 = ∑ x : X, ∑ z : Z, ∑ D_rest : DBRest X m x,
        ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖χ (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 := fun χ => by
    rw [QState.norm_sq_eq, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Fintype.sum_prod_type _
  have hsq : ‖candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ)‖ ^ 2 ≤
      32 * p * ‖ψ‖ ^ 2 := by
    rw [hsum_re, hsum_re ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun D_rest _ => ?_
    set φ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
      WithLp.toLp 2 fun q => ψ (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)
    rw [show ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
        ‖ψ (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 = ‖φ‖ ^ 2 from (QState.norm_sq_eq φ).symm]
    rcases htwo x D_rest with hconst | ⟨T, c₀, c₁, hT, hT_eq⟩
    · have hz : ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖(candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ))
            (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun ⟨y, L, d⟩ _ => by
          change ‖candRecordOp r C (compO m ψ) (x, y, (z, L), dbMerge x D_rest d) -
            compO m (candRecordOp r C ψ) (x, y, (z, L), dbMerge x D_rest d)‖ ^ 2 = 0
          rw [candRecordOp_apply, compO_apply_merge, compO_apply_merge]
          have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
              candRecordOp r C ψ (x, p.1, (z, L), dbMerge x D_rest p.2)) =
            WithLp.toLp 2 fun p =>
              ψ (x, p.1,
                (z, Function.update L r (swapVal none (some (C (dbMerge x D_rest d))) (L r))),
                dbMerge x D_rest p.2) := by
            ext ⟨y', d'⟩; simp [candRecordOp_apply, hconst d' d]
          rw [harg, sub_self, norm_zero]; norm_num
      rw [hz]; positivity
    · have hmatch : ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖(candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ))
            (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 ≤
          32 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
        have h := norm_sq_comm_twoValued_fiber r T c₀ c₁ φ
        refine le_trans ?_ h
        refine le_of_eq ?_
        rw [QState.norm_sq_eq]
        refine Finset.sum_congr rfl fun ⟨y, L, d⟩ _ => ?_
        congr 2
        have h1 : candRecordOp r C (compO m ψ) (x, y, (z, L), dbMerge x D_rest d) =
            compOLocal m
              (WithLp.toLp 2 fun p =>
                φ (p.1,
                  Function.update L r
                    (swapVal none (some (if inSubsetOpt T d then c₁ else c₀)) (L r)), p.2))
              (y, d) := by
          rw [candRecordOp_apply, compO_apply_merge, hT_eq d]
        have h2 : compO m (candRecordOp r C ψ) (x, y, (z, L), dbMerge x D_rest d) =
            compOLocal m
              (WithLp.toLp 2 fun p =>
                φ (p.1,
                  Function.update L r
                    (swapVal none (some (if inSubsetOpt T p.2 then c₁ else c₀)) (L r)), p.2))
              (y, d) := by
          rw [compO_apply_merge]
          exact congrArg (fun v : QState (BitVec m × Option (BitVec m)) => compOLocal m v (y, d))
            (by ext ⟨y', d'⟩; simp [candRecordOp_apply, hT_eq d', φ])
        exact congrArg₂ Sub.sub h1 h2
      calc _ ≤ 32 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := hmatch
        _ ≤ 32 * p * ‖φ‖ ^ 2 := by gcongr
  have hrhs_sq : (4 * Real.sqrt (2 * p) * ‖ψ‖) ^ 2 = 32 * p * ‖ψ‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  nlinarith [norm_nonneg (candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ)),
    show 0 ≤ 4 * Real.sqrt (2 * p) * ‖ψ‖ by positivity]

/-- **Candidate-recorder commutator bound specialized to `firstCandidate`.** -/
theorem norm_comm_firstCandidate_record_compO_le {M : ℕ} {Msg PkHash Z : Type*}
    [Fintype Msg] [DecidableEq Msg] [Fintype PkHash] [DecidableEq PkHash]
    [Fintype Z] {m qD : ℕ}
    (r : Fin qD) (msgEnum : List Msg) (hnd : msgEnum.Nodup)
    (pubPkh : Fin M → PkHash) (hinj : Function.Injective pubPkh)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (hnone : ∀ j msg, pred j msg none = false)
    {p : ℝ} (hp_nn : 0 ≤ p)
    (hfrac : ∀ j msg,
      ((Finset.univ.filter fun y : BitVec m => pred j msg (some y) = true).card : ℝ) /
        (2 ^ m : ℝ) ≤ p)
    (ψ : CandState (Msg × PkHash) Z (Fin M × Msg) m qD) :
    ‖candRecordOp r (firstCandidate msgEnum pubPkh pred) (compO m ψ) -
      compO m (candRecordOp r (firstCandidate msgEnum pubPkh pred) ψ)‖ ≤
      4 * Real.sqrt (2 * p) * ‖ψ‖ :=
  norm_comm_candRecordOp_compO_le r _ hp_nn
    (firstCandidate_twoValued_fiber msgEnum hnd pubPkh hinj pred hnone hfrac) ψ

/-! ## Suffix disturbance accounting (`live_suffix_candidate_disturb_le`) -/

/-- One step in a suffix quantum circuit executed after a candidate recorder `E_r`. Only
`foQuery` and `routedFOQuery` steps are charged; arbitrary `commOp` steps (adversary unitaries,
non-FO oracle queries, DB-diagonal validations, other-slot recorders) contribute zero error. -/
inductive SuffixStep (X Z α : Type*) (m qD : ℕ) where
  /-- Direct compressed-oracle query `compO m`. -/
  | foQuery
  /-- Routed compressed-oracle query `R ∘ compO m ∘ R` with unitary `R` commuting with `E_r`. -/
  | routedFOQuery (R : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD)
  /-- Any unitary operator commuting with `candRecordOp r C`. -/
  | commOp (U : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD)

/-- Number of `.H_FO` queries (`foQuery` or `routedFOQuery`) in a suffix circuit. -/
def suffixStepsFOQueryCount {X Z α : Type*} {m qD : ℕ} :
    List (SuffixStep X Z α m qD) → ℕ
  | [] => 0
  | .foQuery :: rest => suffixStepsFOQueryCount rest + 1
  | .routedFOQuery _ :: rest => suffixStepsFOQueryCount rest + 1
  | .commOp _ :: rest => suffixStepsFOQueryCount rest

/-- `suffixStepsFOQueryCount` distributes additively over list concatenation. -/
@[simp] theorem suffixStepsFOQueryCount_append {X Z α : Type*} {m qD : ℕ}
    (s₁ s₂ : List (SuffixStep X Z α m qD)) :
    suffixStepsFOQueryCount (s₁ ++ s₂) = suffixStepsFOQueryCount s₁ + suffixStepsFOQueryCount s₂ := by
  induction s₁ with
  | nil => simp [suffixStepsFOQueryCount]
  | cons st rest ih =>
    cases st <;> simp [suffixStepsFOQueryCount, ih] <;> omega

/-- Unitary interpretation of a `SuffixStep` list, applying the head step first. -/
noncomputable def runSuffixSteps {X Z α : Type*} [DecidableEq X] {m qD : ℕ} :
    List (SuffixStep X Z α m qD) →
      (CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD)
  | [] => LinearMap.id
  | .foQuery :: rest => (runSuffixSteps rest).comp (compO m)
  | .routedFOQuery R :: rest => (runSuffixSteps rest).comp (R.comp ((compO m).comp R))
  | .commOp U :: rest => (runSuffixSteps rest).comp U

/-- `runSuffixSteps` composes left-to-right along list concatenation. -/
theorem runSuffixSteps_append {X Z α : Type*} [DecidableEq X] {m qD : ℕ}
    (s₁ s₂ : List (SuffixStep X Z α m qD)) (ψ : CandState X Z α m qD) :
    runSuffixSteps (s₁ ++ s₂) ψ = runSuffixSteps s₂ (runSuffixSteps s₁ ψ) := by
  induction s₁ generalizing ψ with
  | nil => rfl
  | cons st rest ih => cases st <;> simp [runSuffixSteps, ih]

/-- Validity certificate for every step in a suffix circuit relative to a recorder `E`. -/
def ValidSuffixSteps {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [Fintype α]
    {m qD : ℕ} (E : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD) :
    List (SuffixStep X Z α m qD) → Prop
  | [] => True
  | .foQuery :: rest => ValidSuffixSteps E rest
  | .routedFOQuery R :: rest =>
      IsUnitary R ∧ (∀ ψ, E (R ψ) = R (E ψ)) ∧ ValidSuffixSteps E rest
  | .commOp U :: rest =>
      IsUnitary U ∧ (∀ ψ, E (U ψ) = U (E ψ)) ∧ ValidSuffixSteps E rest

/-- `ValidSuffixSteps` is closed under list concatenation. -/
theorem ValidSuffixSteps.append {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [Fintype α]
    {m qD : ℕ} {E : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD}
    {s₁ s₂ : List (SuffixStep X Z α m qD)}
    (h₁ : ValidSuffixSteps E s₁) (h₂ : ValidSuffixSteps E s₂) :
    ValidSuffixSteps E (s₁ ++ s₂) := by
  induction s₁ with
  | nil => exact h₂
  | cons st rest ih =>
    cases st with
    | foQuery => exact ih h₁
    | routedFOQuery _ => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩
    | commOp _ => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- `runSuffixSteps` is unitary whenever all steps are valid. -/
theorem runSuffixSteps_isUnitary {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype α] {m qD : ℕ}
    {E : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD}
    (steps : List (SuffixStep X Z α m qD)) (hval : ValidSuffixSteps E steps) :
    IsUnitary (runSuffixSteps steps) := by
  induction steps with
  | nil => exact IsUnitary.id
  | cons st rest ih =>
    cases st with
    | foQuery => exact (ih hval).comp (compO_isUnitary m)
    | routedFOQuery _ => exact (ih hval.2.2).comp (hval.1.comp ((compO_isUnitary m).comp hval.1))
    | commOp _ => exact (ih hval.2.2).comp hval.1

/-- **Multi-step candidate-recorder commutator bound.** Moving `candRecordOp r C` past a valid
suffix circuit costs at most `suffixStepsFOQueryCount steps * 4 * √(2 * p) * ‖ψ‖`. -/
theorem norm_comm_candRecordOp_runSuffixSteps_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) {p : ℝ} (hp_nn : 0 ≤ p)
    (htwo : TwoValuedFiber C p)
    (steps : List (SuffixStep X Z α m qD))
    (hval : ValidSuffixSteps (candRecordOp r C) steps)
    (ψ : CandState X Z α m qD) :
    ‖candRecordOp r C (runSuffixSteps steps ψ) -
      runSuffixSteps steps (candRecordOp r C ψ)‖ ≤
      (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) * ‖ψ‖ := by
  set E := candRecordOp (X := X) (Z := Z) (m := m) r C
  induction steps generalizing ψ with
  | nil => simp [runSuffixSteps, suffixStepsFOQueryCount]
  | cons st rest ih =>
    cases st with
    | foQuery =>
      set Urest := runSuffixSteps rest
      have hUrest := runSuffixSteps_isUnitary rest hval
      calc ‖E (Urest (compO m ψ)) - Urest (compO m (E ψ))‖
          = ‖(E (Urest (compO m ψ)) - Urest (E (compO m ψ))) +
              Urest (E (compO m ψ) - compO m (E ψ))‖ := by
              congr 1; rw [map_sub]; abel
        _ ≤ ‖E (Urest (compO m ψ)) - Urest (E (compO m ψ))‖ +
              ‖Urest (E (compO m ψ) - compO m (E ψ))‖ := norm_add_le _ _
        _ ≤ (suffixStepsFOQueryCount rest : ℝ) * (4 * Real.sqrt (2 * p)) * ‖compO m ψ‖ +
              4 * Real.sqrt (2 * p) * ‖ψ‖ := by
              rw [hUrest.norm_eq]
              exact add_le_add (ih (compO m ψ) hval)
                (norm_comm_candRecordOp_compO_le r C hp_nn htwo ψ)
        _ = (suffixStepsFOQueryCount (.foQuery :: rest) : ℝ) * (4 * Real.sqrt (2 * p)) * ‖ψ‖ := by
              rw [(compO_isUnitary m).norm_eq, suffixStepsFOQueryCount, Nat.cast_add, Nat.cast_one]; ring
    | routedFOQuery R =>
      rcases hval with ⟨hR_u, hR_comm, hrest⟩
      set Urest := runSuffixSteps rest
      have hUrest := runSuffixSteps_isUnitary rest hrest
      have hstep_comm : ‖E (R (compO m (R ψ))) - R (compO m (R (E ψ)))‖ ≤
          4 * Real.sqrt (2 * p) * ‖ψ‖ := by
        rw [hR_comm, ← hR_comm ψ, ← map_sub, hR_u.norm_eq]
        have h := norm_comm_candRecordOp_compO_le r C hp_nn htwo (R ψ)
        rwa [hR_u.norm_eq] at h
      calc ‖E (Urest (R (compO m (R ψ)))) - Urest (R (compO m (R (E ψ))))‖
          = ‖(E (Urest (R (compO m (R ψ)))) - Urest (E (R (compO m (R ψ))))) +
              Urest (E (R (compO m (R ψ))) - R (compO m (R (E ψ))))‖ := by
              congr 1; rw [map_sub]; abel
        _ ≤ ‖E (Urest (R (compO m (R ψ)))) - Urest (E (R (compO m (R ψ))))‖ +
              ‖Urest (E (R (compO m (R ψ))) - R (compO m (R (E ψ))))‖ := norm_add_le _ _
        _ ≤ (suffixStepsFOQueryCount rest : ℝ) * (4 * Real.sqrt (2 * p)) * ‖R (compO m (R ψ))‖ +
              4 * Real.sqrt (2 * p) * ‖ψ‖ := by
              rw [hUrest.norm_eq]
              exact add_le_add (ih (R (compO m (R ψ))) hrest) hstep_comm
        _ = (suffixStepsFOQueryCount (.routedFOQuery R :: rest) : ℝ) *
              (4 * Real.sqrt (2 * p)) * ‖ψ‖ := by
              rw [hR_u.norm_eq, (compO_isUnitary m).norm_eq, hR_u.norm_eq,
                suffixStepsFOQueryCount, Nat.cast_add, Nat.cast_one]; ring
    | commOp U =>
      rcases hval with ⟨hU_u, hU_comm, hrest⟩
      change ‖E (runSuffixSteps rest (U ψ)) - runSuffixSteps rest (U (E ψ))‖ ≤ _
      rw [← hU_comm ψ]
      have h := ih (U ψ) hrest
      rw [hU_u.norm_eq] at h
      simpa [suffixStepsFOQueryCount] using h

/-- **Live suffix candidate-recording disturbance bound.** Inserting a candidate recorder `E_r`
before a suffix circuit charges strictly `suffixStepsFOQueryCount steps` (zero double-counting), for
any measurement projector `M` that does not read private slot `r`. -/
theorem live_suffix_candidate_disturb_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) {p : ℝ} (hp_nn : 0 ≤ p)
    (htwo : TwoValuedFiber C p)
    (steps : List (SuffixStep X Z α m qD))
    (hval : ValidSuffixSteps (candRecordOp r C) steps)
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} (hM : IsProj M)
    (hM_comm : ∀ φ, M (candRecordOp r C φ) = candRecordOp r C (M φ))
    {ψ : CandState X Z α m qD} (hψ : ‖ψ‖ ≤ 1) :
    |measProb M (runSuffixSteps steps (candRecordOp r C ψ)) -
      measProb M (runSuffixSteps steps ψ)| ≤
      (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) := by
  set E := candRecordOp (X := X) (Z := Z) (m := m) r C
  set S := runSuffixSteps steps
  have hE := candRecordOp_isUnitary (X := X) (Z := Z) (m := m) r C
  have hS := runSuffixSteps_isUnitary steps hval
  have hprob_eq : measProb M (S ψ) = measProb M (E (S ψ)) := by
    unfold measProb
    rw [hM_comm, hE.norm_eq]
  rw [hprob_eq]
  have hnorm_eq : ‖S (E ψ)‖ = ‖E (S ψ)‖ := by rw [hS.norm_eq, hE.norm_eq, hE.norm_eq, hS.norm_eq]
  have hnorm_le : ‖S (E ψ)‖ ≤ 1 := by rw [hS.norm_eq, hE.norm_eq]; exact hψ
  calc |measProb M (S (E ψ)) - measProb M (E (S ψ))|
      ≤ ‖S (E ψ) - E (S ψ)‖ := abs_measProb_sub_le_of_norm_eq hM hnorm_eq hnorm_le
    _ = ‖E (S ψ) - S (E ψ)‖ := norm_sub_rev _ _
    _ ≤ (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) * ‖ψ‖ :=
        norm_comm_candRecordOp_runSuffixSteps_le r C hp_nn htwo steps hval ψ
    _ ≤ (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) := by
        have hnn : 0 ≤ (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) := by positivity
        nlinarith

/-! ## Generic `ℕ`-recursive round-recorder hybrid runner (zero `▸` casts) -/

/-- Specification of one decryption-oracle round in the generic hybrid runner. -/
structure RoundSpec (X Z α : Type*) (m qD : ℕ) where
  /-- Quantum query block executed prior to decryption validation in this round. -/
  preSteps : List (SuffixStep X Z α m qD)
  /-- Real (decompressed-entry) validation unitary. -/
  valReal : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD
  /-- Diagonal (recorded-database) validation unitary. -/
  valDiag : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD
  /-- Deterministic candidate extractor recorded privately after validation. -/
  candFn : DB X m → Option α

/-- Step list of a single round executing `preSteps` followed by `valDiag` (no recorder). -/
def roundDiagSteps {X Z α : Type*} {m qD : ℕ} (spec : RoundSpec X Z α m qD) :
    List (SuffixStep X Z α m qD) :=
  spec.preSteps ++ [.commOp spec.valDiag]

/-- Execute rounds `start, start + 1, ..., start + len - 1` using pure `ℕ` recursion (zero `▸`
casts). Round `r` uses `valDiag` iff `r < diagCount`, and inserts `candRecordOp ⟨r, _⟩` iff
`r < recCount`. -/
noncomputable def runHybridRange {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (diagCount recCount : ℕ) :
    (start len : ℕ) → start + len ≤ qD →
      CandState X Z α m qD → CandState X Z α m qD
  | _, 0, _, ψ => ψ
  | start, len + 1, hle, ψ =>
      let r : Fin qD := ⟨start, by omega⟩
      let sp := specs r
      let ψ1 := runSuffixSteps sp.preSteps ψ
      let ψ2 := if start < diagCount then sp.valDiag ψ1 else sp.valReal ψ1
      let ψ3 := if start < recCount then candRecordOp r sp.candFn ψ2 else ψ2
      runHybridRange specs diagCount recCount (start + 1) len (by omega) ψ3

/-- `runHybridRange` is proof-irrelevant in the length equality. -/
private theorem runHybridRange_congr_len {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (specs : Fin qD → RoundSpec X Z α m qD) (diagCount recCount : ℕ)
    (start : ℕ) {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h₁ : start + n₁ ≤ qD) (h₂ : start + n₂ ≤ qD)
    (ψ : CandState X Z α m qD) :
    runHybridRange specs diagCount recCount start n₁ h₁ ψ =
      runHybridRange specs diagCount recCount start n₂ h₂ ψ := by
  subst hn; rfl

/-- Split `runHybridRange` at `a` followed by `b` rounds. -/
theorem runHybridRange_add {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (diagCount recCount : ℕ)
    (start a b : ℕ) (hle : start + (a + b) ≤ qD) (ψ : CandState X Z α m qD) :
    runHybridRange specs diagCount recCount start (a + b) hle ψ =
      runHybridRange specs diagCount recCount (start + a) b (by omega)
        (runHybridRange specs diagCount recCount start a (by omega) ψ) := by
  induction a generalizing start ψ with
  | zero =>
    simp [runHybridRange]
  | succ a ih =>
    have hstep : runHybridRange specs diagCount recCount start (a + 1 + b) hle ψ =
        runHybridRange specs diagCount recCount start (a + b + 1) (by omega) ψ :=
      runHybridRange_congr_len specs diagCount recCount start (by omega) hle (by omega) ψ
    rw [hstep]
    change runHybridRange specs diagCount recCount (start + 1) (a + b) (by omega) _ = _
    rw [ih (start + 1) (by omega)]
    have hst : start + 1 + a = start + (a + 1) := by omega
    refine (?_ : runHybridRange specs diagCount recCount (start + 1 + a) b (by omega) _ =
        runHybridRange specs diagCount recCount (start + (a + 1)) b (by omega) _)
    have hcongr : ∀ {s₁ s₂ : ℕ} (hs : s₁ = s₂) (h₁ : s₁ + b ≤ qD) (h₂ : s₂ + b ≤ qD)
        (φ : CandState X Z α m qD),
        runHybridRange specs diagCount recCount s₁ b h₁ φ =
          runHybridRange specs diagCount recCount s₂ b h₂ φ := by
      intro s₁ s₂ hs _ _ φ; subst hs; rfl
    exact hcongr hst (by omega) (by omega) _

/-- Convert a recorder-free diagonal range `runHybridRange specs qD 0 start len` into a single
`runSuffixSteps` list. -/
def diagRangeSteps {X Z α : Type*} {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) :
    (start len : ℕ) → start + len ≤ qD → List (SuffixStep X Z α m qD)
  | _, 0, _ => []
  | start, len + 1, hle =>
      roundDiagSteps (specs ⟨start, by omega⟩) ++
        diagRangeSteps specs (start + 1) len (by omega)

/-- Running `diagRangeSteps` agrees identically with `runHybridRange specs qD 0`. -/
theorem runSuffixSteps_diagRangeSteps {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (start len : ℕ) (hle : start + len ≤ qD) (ψ : CandState X Z α m qD) :
    runSuffixSteps (diagRangeSteps specs start len hle) ψ =
      runHybridRange specs qD 0 start len hle ψ := by
  induction len generalizing start ψ with
  | zero => rfl
  | succ len ih =>
    simp only [diagRangeSteps, runSuffixSteps_append, roundDiagSteps, runSuffixSteps,
      LinearMap.comp_apply, LinearMap.id_apply, ih]
    simp only [runHybridRange, show start < qD by omega, ↓reduceIte, Nat.not_lt_zero]

/-- `.H_FO` query count inside rounds `[start, start + len)`. -/
theorem suffixStepsFOQueryCount_diagRangeSteps {X Z α : Type*} {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (start len : ℕ) (hle : start + len ≤ qD) :
    suffixStepsFOQueryCount (diagRangeSteps specs start len hle) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin qD => start ≤ r.val ∧ r.val < start + len),
        suffixStepsFOQueryCount (specs r).preSteps := by
  induction len generalizing start with
  | zero =>
    simp only [diagRangeSteps, suffixStepsFOQueryCount, add_zero]
    symm
    exact Finset.sum_eq_zero fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      omega
  | succ len ih =>
    rw [diagRangeSteps, suffixStepsFOQueryCount_append, roundDiagSteps, suffixStepsFOQueryCount_append,
      ih (start + 1) (by omega)]
    have h0 : suffixStepsFOQueryCount ([SuffixStep.commOp (specs ⟨start, by omega⟩).valDiag]) = 0 := rfl
    rw [h0, add_zero]
    have hfilt : Finset.univ.filter (fun r : Fin qD => start ≤ r.val ∧ r.val < start + (len + 1)) =
        insert ⟨start, by omega⟩
          (Finset.univ.filter (fun r : Fin qD => start + 1 ≤ r.val ∧ r.val < start + 1 + len)) := by
      ext r; simp [Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]

/-- Full hybrid runner executing all `qD` rounds followed by `finalSteps`. -/
noncomputable def runHybrid {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (finalSteps : List (SuffixStep X Z α m qD))
    (diagCount recCount : ℕ) (init : CandState X Z α m qD) : CandState X Z α m qD :=
  runSuffixSteps finalSteps (runHybridRange specs diagCount recCount 0 qD (by omega) init)

/-- Diagonal-switching hybrid `H_k^{diag}`: rounds `< k` use `valDiag`, rounds `≥ k` use `valReal`,
no recorders inserted. -/
noncomputable def hybridDiag {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (finalSteps : List (SuffixStep X Z α m qD))
    (k : ℕ) (init : CandState X Z α m qD) : CandState X Z α m qD :=
  runHybrid specs finalSteps k 0 init

/-- Record-insertion hybrid `H_k^{record}`: all rounds use `valDiag`, rounds `< k` insert
`candRecordOp`. -/
noncomputable def hybridRecord {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (finalSteps : List (SuffixStep X Z α m qD))
    (k : ℕ) (init : CandState X Z α m qD) : CandState X Z α m qD :=
  runHybrid specs finalSteps qD k init

/-- `hybridDiag specs finalSteps qD = hybridRecord specs finalSteps 0`. -/
theorem hybridDiag_last_eq_hybridRecord_zero {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (specs : Fin qD → RoundSpec X Z α m qD)
    (finalSteps : List (SuffixStep X Z α m qD)) (init : CandState X Z α m qD) :
    hybridDiag specs finalSteps qD init = hybridRecord specs finalSteps 0 init := rfl

/-- Total `.H_FO` queries strictly after round `k`. -/
def suffixFOSince {X Z α : Type*} {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (finalSteps : List (SuffixStep X Z α m qD))
    (k : ℕ) : ℕ :=
  (∑ r ∈ Finset.univ.filter (fun r : Fin qD => k < r.val),
    suffixStepsFOQueryCount (specs r).preSteps) + suffixStepsFOQueryCount finalSteps

/-- `runHybridRange` preserves norms when every step and operator is unitary. -/
theorem norm_runHybridRange_eq {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (hpre_u : ∀ r, IsUnitary (runSuffixSteps (specs r).preSteps))
    (hreal_u : ∀ r, IsUnitary (specs r).valReal)
    (hdiag_u : ∀ r, IsUnitary (specs r).valDiag)
    (diagCount recCount start len : ℕ) (hle : start + len ≤ qD)
    (ψ : CandState X Z α m qD) :
    ‖runHybridRange specs diagCount recCount start len hle ψ‖ = ‖ψ‖ := by
  induction len generalizing start ψ with
  | zero => rfl
  | succ len ih =>
    simp only [runHybridRange]
    rw [ih]
    have hlt : start < qD := by omega
    have h3 : ∀ (φ : CandState X Z α m qD), ‖if start < recCount
        then candRecordOp ⟨start, hlt⟩ (specs ⟨start, hlt⟩).candFn φ else φ‖ = ‖φ‖ :=
      fun φ => by split_ifs <;> [exact (candRecordOp_isUnitary _ _).norm_eq _; rfl]
    have h2 : ∀ (φ : CandState X Z α m qD), ‖if start < diagCount
        then (specs ⟨start, hlt⟩).valDiag φ else (specs ⟨start, hlt⟩).valReal φ‖ =
        ‖φ‖ := fun φ => by split_ifs <;> [exact (hdiag_u _).norm_eq _; exact (hreal_u _).norm_eq _]
    rw [h3, h2, (hpre_u _).norm_eq]

/-- `runHybridRange` preserves distances when every step and operator is unitary. -/
theorem dist_runHybridRange_eq {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (hpre_u : ∀ r, IsUnitary (runSuffixSteps (specs r).preSteps))
    (hreal_u : ∀ r, IsUnitary (specs r).valReal)
    (hdiag_u : ∀ r, IsUnitary (specs r).valDiag)
    (diagCount recCount start len : ℕ) (hle : start + len ≤ qD)
    (ψ φ : CandState X Z α m qD) :
    ‖runHybridRange specs diagCount recCount start len hle ψ -
      runHybridRange specs diagCount recCount start len hle φ‖ = ‖ψ - φ‖ := by
  induction len generalizing start ψ φ with
  | zero => rfl
  | succ len ih =>
    simp only [runHybridRange]
    rw [ih]
    have hlt : start < qD := by omega
    have h3 : ∀ (u v : CandState X Z α m qD), ‖(if start < recCount
          then candRecordOp ⟨start, hlt⟩ (specs ⟨start, hlt⟩).candFn u else u) -
        (if start < recCount
          then candRecordOp ⟨start, hlt⟩ (specs ⟨start, hlt⟩).candFn v else v)‖ =
        ‖u - v‖ := fun u v => by
      split_ifs <;> [exact (candRecordOp_isUnitary _ _).dist_eq _ _; rfl]
    have h2 : ∀ (u v : CandState X Z α m qD), ‖(if start < diagCount
          then (specs ⟨start, hlt⟩).valDiag u else (specs ⟨start, hlt⟩).valReal u) -
        (if start < diagCount
          then (specs ⟨start, hlt⟩).valDiag v else (specs ⟨start, hlt⟩).valReal v)‖ =
        ‖u - v‖ := fun u v => by
      split_ifs <;> [exact (hdiag_u _).dist_eq _ _; exact (hreal_u _).dist_eq _ _]
    rw [h3, h2, (hpre_u _).dist_eq]

/-- Bundles the unitarity, commutativity, and two-valued fiber obligations for the generic
round-recorder hybrid runner. -/
structure HybridValid {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (finalSteps : List (SuffixStep X Z α m qD))
    (M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD)
    (p : ℝ) : Prop where
  /-- `0 ≤ p`. -/
  hp_nn : 0 ≤ p
  /-- Output measurement projector is orthogonal. -/
  hM : IsProj M
  /-- Output projector does not read any private candidate slot. -/
  hM_comm : ∀ r φ, M (candRecordOp r (specs r).candFn φ) = candRecordOp r (specs r).candFn (M φ)
  /-- Every round's `preSteps` is unitary. -/
  hpre_u : ∀ r, IsUnitary (runSuffixSteps (specs r).preSteps)
  /-- Every round's `valReal` is unitary. -/
  hreal_u : ∀ r, IsUnitary (specs r).valReal
  /-- Every round's `valDiag` is unitary. -/
  hdiag_u : ∀ r, IsUnitary (specs r).valDiag
  /-- `finalSteps` is unitary. -/
  hfinal_u : IsUnitary (runSuffixSteps finalSteps)
  /-- Per-round real-vs-diagonal validation difference bound `‖(valReal - valDiag) ψ‖ ≤ 2√(2p) ‖ψ‖`. -/
  hval_diff : ∀ r ψ,
    ‖(specs r).valReal ψ - (specs r).valDiag ψ‖ ≤ 2 * Real.sqrt (2 * p) * ‖ψ‖
  /-- Every candidate extractor satisfies `TwoValuedFiber` at density `p`. -/
  htwo : ∀ r, TwoValuedFiber (specs r).candFn p
  /-- Every `preSteps` after round `k` is valid relative to `candRecordOp k`. -/
  hpre_valid : ∀ k r : Fin qD, k.val < r.val →
    ValidSuffixSteps (candRecordOp k (specs k).candFn) (specs r).preSteps
  /-- Every `valDiag` after round `k` commutes with `candRecordOp k`. -/
  hdiag_comm : ∀ k r : Fin qD, k.val < r.val → ∀ φ,
    candRecordOp k (specs k).candFn ((specs r).valDiag φ) =
      (specs r).valDiag (candRecordOp k (specs k).candFn φ)
  /-- `finalSteps` is valid relative to every `candRecordOp k`. -/
  hfinal_valid : ∀ k : Fin qD,
    ValidSuffixSteps (candRecordOp k (specs k).candFn) finalSteps

/-- Single diagonal-switch hybrid step: switching round `k` from `valReal` to `valDiag` shifts
the final measurement probability by at most `2 * √(2 * p)`. -/
theorem abs_measProb_hybridDiag_step_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} {p : ℝ}
    (hv : HybridValid specs finalSteps M p)
    (k : ℕ) (hk : k < qD) {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps k init) -
      measProb M (hybridDiag specs finalSteps (k + 1) init)| ≤
      2 * Real.sqrt (2 * p) := by
  have hprefix_eq :
      runHybridRange specs k 0 0 k (by omega) init =
      runHybridRange specs (k + 1) 0 0 k (by omega) init := by
    have hgen : ∀ (start len : ℕ) (hle : start + len ≤ qD) (hbound : start + len ≤ k) ψ,
        runHybridRange specs k 0 start len hle ψ =
        runHybridRange specs (k + 1) 0 start len hle ψ := by
      intro start len hle hbound ψ
      induction len generalizing start ψ with
      | zero => rfl
      | succ len ih =>
        simp only [runHybridRange, show start < k by omega, show start < k + 1 by omega, ↓reduceIte]
        exact ih (start + 1) (by omega) (by omega) _
    exact hgen 0 k (by omega) (by omega) init
  have htail_eq : ∀ ψ,
      runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega) ψ =
      runHybridRange specs (k + 1) 0 (k + 1) (qD - (k + 1)) (by omega) ψ := by
    have hgen : ∀ (start len : ℕ) (hle : start + len ≤ qD) (hlo : k + 1 ≤ start) ψ,
        runHybridRange specs k 0 start len hle ψ =
        runHybridRange specs (k + 1) 0 start len hle ψ := by
      intro start len hle hlo ψ
      induction len generalizing start ψ with
      | zero => rfl
      | succ len ih =>
        simp only [runHybridRange, show ¬(start < k) by omega, show ¬(start < k + 1) by omega,
          ↓reduceIte]
        exact ih (start + 1) (by omega) (by omega) _
    exact fun ψ => hgen (k + 1) (qD - (k + 1)) (by omega) le_rfl ψ
  set ψpre := runSuffixSteps (specs ⟨k, hk⟩).preSteps
    (runHybridRange specs k 0 0 k (by omega) init)
  have hψpre_norm : ‖ψpre‖ ≤ 1 := by
    rw [hv.hpre_u ⟨k, hk⟩ |>.norm_eq,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u k 0 0 k _ init]
    exact hinit
  have hsplit : qD = k + (1 + (qD - (k + 1))) := by omega
  have hdiag_k : hybridDiag specs finalSteps k init =
      runSuffixSteps finalSteps
        (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
          ((specs ⟨k, hk⟩).valReal ψpre)) := by
    unfold hybridDiag runHybrid
    have h1 := runHybridRange_add specs k 0 0 k (1 + (qD - (k + 1))) (by omega) init
    have h2 := runHybridRange_add specs k 0 k 1 (qD - (k + 1)) (by omega)
      (runHybridRange specs k 0 0 k (by omega) init)
    have hidx : runHybridRange specs k 0 0 qD (by omega) init =
        runHybridRange specs k 0 (0 + k) (1 + (qD - (k + 1))) (by omega)
          (runHybridRange specs k 0 0 k (by omega) init) := by
      have hcast : ∀ (n : ℕ) (hn : 0 + n ≤ qD), n = qD →
          runHybridRange specs k 0 0 n hn init = runHybridRange specs k 0 0 qD (by omega) init := by
        intro n _ heq; subst heq; rfl
      rw [← hcast (k + (1 + (qD - (k + 1)))) (by omega) hsplit.symm]
      exact h1
    rw [hidx]; simp only [zero_add]; rw [h2]
    simp only [runHybridRange, Nat.lt_irrefl, Nat.not_lt_zero, ↓reduceIte]; rfl
  have hdiag_k1 : hybridDiag specs finalSteps (k + 1) init =
      runSuffixSteps finalSteps
        (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
          ((specs ⟨k, hk⟩).valDiag ψpre)) := by
    unfold hybridDiag runHybrid
    have h1 := runHybridRange_add specs (k + 1) 0 0 k (1 + (qD - (k + 1))) (by omega) init
    have h2 := runHybridRange_add specs (k + 1) 0 k 1 (qD - (k + 1)) (by omega)
      (runHybridRange specs (k + 1) 0 0 k (by omega) init)
    have hidx : runHybridRange specs (k + 1) 0 0 qD (by omega) init =
        runHybridRange specs (k + 1) 0 (0 + k) (1 + (qD - (k + 1))) (by omega)
          (runHybridRange specs (k + 1) 0 0 k (by omega) init) := by
      have hcast : ∀ (n : ℕ) (hn : 0 + n ≤ qD), n = qD →
          runHybridRange specs (k + 1) 0 0 n hn init =
            runHybridRange specs (k + 1) 0 0 qD (by omega) init := by
        intro n _ heq; subst heq; rfl
      rw [← hcast (k + (1 + (qD - (k + 1)))) (by omega) hsplit.symm]
      exact h1
    rw [hidx]; simp only [zero_add]; rw [h2, ← hprefix_eq]
    simp only [runHybridRange, Nat.lt_succ_self, Nat.not_lt_zero, ↓reduceIte]
    exact congrArg (runSuffixSteps finalSteps) (htail_eq _).symm
  rw [hdiag_k, hdiag_k1]
  have hnorm_eq :
      ‖runSuffixSteps finalSteps
        (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
          ((specs ⟨k, hk⟩).valReal ψpre))‖ =
      ‖runSuffixSteps finalSteps
        (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
          ((specs ⟨k, hk⟩).valDiag ψpre))‖ := by
    rw [hv.hfinal_u.norm_eq, hv.hfinal_u.norm_eq,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u,
      (hv.hreal_u ⟨k, hk⟩).norm_eq, (hv.hdiag_u ⟨k, hk⟩).norm_eq]
  have hnorm_le :
      ‖runSuffixSteps finalSteps
        (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
          ((specs ⟨k, hk⟩).valReal ψpre))‖ ≤ 1 := by
    rw [hv.hfinal_u.norm_eq,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u,
      (hv.hreal_u ⟨k, hk⟩).norm_eq]
    exact hψpre_norm
  calc _ ≤ ‖runSuffixSteps finalSteps
              (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
                ((specs ⟨k, hk⟩).valReal ψpre)) -
            runSuffixSteps finalSteps
              (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
                ((specs ⟨k, hk⟩).valDiag ψpre))‖ :=
        abs_measProb_sub_le_of_norm_eq hv.hM hnorm_eq hnorm_le
    _ = ‖(specs ⟨k, hk⟩).valReal ψpre - (specs ⟨k, hk⟩).valDiag ψpre‖ := by
        rw [hv.hfinal_u.dist_eq,
          dist_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u]
    _ ≤ 2 * Real.sqrt (2 * p) * ‖ψpre‖ := hv.hval_diff ⟨k, hk⟩ ψpre
    _ ≤ 2 * Real.sqrt (2 * p) := by
        have hnn : 0 ≤ 2 * Real.sqrt (2 * p) := by positivity
        nlinarith

/-- Full telescoping bound across all `qD` diagonal-switching steps:
`|measProb M (hybridDiag 0) - measProb M (hybridDiag qD)| ≤ 2 * √(2 * p) * qD`. -/
theorem abs_measProb_hybridDiag_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} {p : ℝ}
    (hv : HybridValid specs finalSteps M p)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridDiag specs finalSteps qD init)| ≤
      (qD : ℝ) * (2 * Real.sqrt (2 * p)) := by
  have htel : ∀ n : ℕ, n ≤ qD →
      |measProb M (hybridDiag specs finalSteps 0 init) -
        measProb M (hybridDiag specs finalSteps n init)| ≤
        (n : ℝ) * (2 * Real.sqrt (2 * p)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (Nat.le_of_succ_le hn)
      have h2 := abs_measProb_hybridDiag_step_le hv n hn hinit
      calc |measProb M (hybridDiag specs finalSteps 0 init) -
              measProb M (hybridDiag specs finalSteps (n + 1) init)|
          = |(measProb M (hybridDiag specs finalSteps 0 init) -
                measProb M (hybridDiag specs finalSteps n init)) +
              (measProb M (hybridDiag specs finalSteps n init) -
                measProb M (hybridDiag specs finalSteps (n + 1) init))| := by ring_nf
        _ ≤ |measProb M (hybridDiag specs finalSteps 0 init) -
                measProb M (hybridDiag specs finalSteps n init)| +
              |measProb M (hybridDiag specs finalSteps n init) -
                measProb M (hybridDiag specs finalSteps (n + 1) init)| := abs_add_le _ _
        _ ≤ (n : ℝ) * (2 * Real.sqrt (2 * p)) + 2 * Real.sqrt (2 * p) := add_le_add h1 h2
        _ = ((n + 1 : ℕ) : ℝ) * (2 * Real.sqrt (2 * p)) := by push_cast; ring
  exact htel qD le_rfl

/-- Single record-insertion hybrid step: inserting `candRecordOp k` after round `k` shifts the
final measurement probability by at most `suffixFOSince specs finalSteps k * 4 * √(2 * p)`. -/
theorem abs_measProb_hybridRecord_step_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} {p : ℝ}
    (hv : HybridValid specs finalSteps M p)
    (k : ℕ) (hk : k < qD) {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridRecord specs finalSteps (k + 1) init) -
      measProb M (hybridRecord specs finalSteps k init)| ≤
      (suffixFOSince specs finalSteps k : ℝ) * (4 * Real.sqrt (2 * p)) := by
  have hprefix_eq :
      runHybridRange specs qD (k + 1) 0 k (by omega) init =
      runHybridRange specs qD k 0 k (by omega) init := by
    have hgen : ∀ (start len : ℕ) (hle : start + len ≤ qD) (hbound : start + len ≤ k) ψ,
        runHybridRange specs qD (k + 1) start len hle ψ =
        runHybridRange specs qD k start len hle ψ := by
      intro start len hle hbound ψ
      induction len generalizing start ψ with
      | zero => rfl
      | succ len ih =>
        simp only [runHybridRange, show start < k + 1 by omega, show start < k by omega, ↓reduceIte]
        exact ih (start + 1) (by omega) (by omega) _
    exact hgen 0 k (by omega) (by omega) init
  have htail_zero : ∀ (rc : ℕ), rc ≤ k + 1 → ∀ ψ,
      runHybridRange specs qD rc (k + 1) (qD - (k + 1)) (by omega) ψ =
      runHybridRange specs qD 0 (k + 1) (qD - (k + 1)) (by omega) ψ := by
    intro rc hrc ψ
    have hgen : ∀ (start len : ℕ) (hle : start + len ≤ qD) (hlo : k + 1 ≤ start) φ,
        runHybridRange specs qD rc start len hle φ =
        runHybridRange specs qD 0 start len hle φ := by
      intro start len hle hlo φ
      induction len generalizing start φ with
      | zero => rfl
      | succ len ih =>
        simp only [runHybridRange, show ¬(start < rc) by omega, Nat.not_lt_zero, ↓reduceIte]
        exact ih (start + 1) (by omega) (by omega) _
    exact hgen (k + 1) (qD - (k + 1)) (by omega) le_rfl ψ
  set ψpre := (specs ⟨k, hk⟩).valDiag
    (runSuffixSteps (specs ⟨k, hk⟩).preSteps
      (runHybridRange specs qD k 0 k (by omega) init))
  have hψpre_norm : ‖ψpre‖ ≤ 1 := by
    rw [(hv.hdiag_u ⟨k, hk⟩).norm_eq, (hv.hpre_u ⟨k, hk⟩).norm_eq,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u qD k 0 k _ init]
    exact hinit
  let tailSteps := diagRangeSteps specs (k + 1) (qD - (k + 1)) (by omega) ++ finalSteps
  have htail_valid :
      ValidSuffixSteps (candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn) tailSteps := by
    refine ValidSuffixSteps.append ?_ (hv.hfinal_valid ⟨k, hk⟩)
    have hgen : ∀ (start len : ℕ) (hle : start + len ≤ qD) (hlo : k < start),
        ValidSuffixSteps (candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn)
          (diagRangeSteps specs start len hle) := by
      intro start len hle hlo
      induction len generalizing start with
      | zero => exact trivial
      | succ len ih =>
        simp only [diagRangeSteps, roundDiagSteps]
        refine ValidSuffixSteps.append ?_ (ih (start + 1) (by omega) (by omega))
        refine ValidSuffixSteps.append (hv.hpre_valid ⟨k, hk⟩ ⟨start, by omega⟩ hlo) ?_
        exact ⟨hv.hdiag_u ⟨start, by omega⟩, hv.hdiag_comm ⟨k, hk⟩ ⟨start, by omega⟩ hlo, trivial⟩
    exact hgen (k + 1) (qD - (k + 1)) (by omega) (by omega)
  have hcnt : suffixStepsFOQueryCount tailSteps = suffixFOSince specs finalSteps k := by
    simp only [tailSteps, suffixStepsFOQueryCount_append, suffixStepsFOQueryCount_diagRangeSteps,
      suffixFOSince]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r; have := r.isLt; simp; omega
  have hsplit : qD = k + (1 + (qD - (k + 1))) := by omega
  have hrec_k1 : hybridRecord specs finalSteps (k + 1) init =
      runSuffixSteps tailSteps (candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn ψpre) := by
    unfold hybridRecord runHybrid
    have h1 := runHybridRange_add specs qD (k + 1) 0 k (1 + (qD - (k + 1))) (by omega) init
    have h2 := runHybridRange_add specs qD (k + 1) k 1 (qD - (k + 1)) (by omega)
      (runHybridRange specs qD (k + 1) 0 k (by omega) init)
    have hidx : runHybridRange specs qD (k + 1) 0 qD (by omega) init =
        runHybridRange specs qD (k + 1) (0 + k) (1 + (qD - (k + 1))) (by omega)
          (runHybridRange specs qD (k + 1) 0 k (by omega) init) := by
      have hcast : ∀ (n : ℕ) (hn : 0 + n ≤ qD), n = qD →
          runHybridRange specs qD (k + 1) 0 n hn init =
            runHybridRange specs qD (k + 1) 0 qD (by omega) init := by
        intro n _ heq; subst heq; rfl
      rw [← hcast (k + (1 + (qD - (k + 1)))) (by omega) hsplit.symm]
      exact h1
    rw [hidx]; simp only [zero_add]; rw [h2, hprefix_eq]
    simp only [runHybridRange, hk, Nat.lt_succ_self, ↓reduceIte]
    rw [htail_zero (k + 1) le_rfl, ← runSuffixSteps_diagRangeSteps]
    simp only [tailSteps, runSuffixSteps_append]; rfl
  have hrec_k : hybridRecord specs finalSteps k init = runSuffixSteps tailSteps ψpre := by
    unfold hybridRecord runHybrid
    have h1 := runHybridRange_add specs qD k 0 k (1 + (qD - (k + 1))) (by omega) init
    have h2 := runHybridRange_add specs qD k k 1 (qD - (k + 1)) (by omega)
      (runHybridRange specs qD k 0 k (by omega) init)
    have hidx : runHybridRange specs qD k 0 qD (by omega) init =
        runHybridRange specs qD k (0 + k) (1 + (qD - (k + 1))) (by omega)
          (runHybridRange specs qD k 0 k (by omega) init) := by
      have hcast : ∀ (n : ℕ) (hn : 0 + n ≤ qD), n = qD →
          runHybridRange specs qD k 0 n hn init =
            runHybridRange specs qD k 0 qD (by omega) init := by
        intro n _ heq; subst heq; rfl
      rw [← hcast (k + (1 + (qD - (k + 1)))) (by omega) hsplit.symm]
      exact h1
    rw [hidx]; simp only [zero_add]; rw [h2]
    simp only [runHybridRange, hk, Nat.lt_irrefl, ↓reduceIte]
    rw [htail_zero k (Nat.le_succ k), ← runSuffixSteps_diagRangeSteps]
    simp only [tailSteps, runSuffixSteps_append]; rfl
  rw [hrec_k1, hrec_k, ← hcnt]
  exact live_suffix_candidate_disturb_le ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn hv.hp_nn
    (hv.htwo ⟨k, hk⟩) tailSteps htail_valid hv.hM (hv.hM_comm ⟨k, hk⟩) hψpre_norm

/-- Full telescoping bound across all `qD` record-insertion steps. -/
theorem abs_measProb_hybridRecord_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} {p : ℝ}
    (hv : HybridValid specs finalSteps M p)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridRecord specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤
      ∑ k : Fin qD, (suffixFOSince specs finalSteps k.val : ℝ) * (4 * Real.sqrt (2 * p)) := by
  have htel : ∀ n : ℕ, n ≤ qD →
      |measProb M (hybridRecord specs finalSteps 0 init) -
        measProb M (hybridRecord specs finalSteps n init)| ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin qD => k.val < n),
          (suffixFOSince specs finalSteps k.val : ℝ) * (4 * Real.sqrt (2 * p)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (Nat.le_of_succ_le hn)
      have h2 := abs_measProb_hybridRecord_step_le hv n hn hinit
      rw [abs_sub_comm] at h2
      have hfilt : Finset.univ.filter (fun k : Fin qD => k.val < n + 1) =
          insert ⟨n, hn⟩ (Finset.univ.filter (fun k : Fin qD => k.val < n)) := by
        ext k; simp [Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]
      calc |measProb M (hybridRecord specs finalSteps 0 init) -
              measProb M (hybridRecord specs finalSteps (n + 1) init)|
          = |(measProb M (hybridRecord specs finalSteps 0 init) -
                measProb M (hybridRecord specs finalSteps n init)) +
              (measProb M (hybridRecord specs finalSteps n init) -
                measProb M (hybridRecord specs finalSteps (n + 1) init))| := by ring_nf
        _ ≤ |measProb M (hybridRecord specs finalSteps 0 init) -
                measProb M (hybridRecord specs finalSteps n init)| +
              |measProb M (hybridRecord specs finalSteps n init) -
                measProb M (hybridRecord specs finalSteps (n + 1) init)| := abs_add_le _ _
        _ ≤ _ := by linarith
  have h := htel qD le_rfl
  simpa only [show Finset.univ.filter (fun k : Fin qD => k.val < qD) = Finset.univ by
    ext k; simp] using h

/-- **Combined live extraction hybrid bound.** Switching all `qD` rounds from real to diagonal
validation and inserting all `qD` private candidate recorders shifts the final measurement
probability by at most `2 * √2 * qD * (1 + 2 * qFO) * √p`. -/
theorem abs_measProb_extract_hybrid_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD qFO : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} {p : ℝ}
    (hv : HybridValid specs finalSteps M p)
    (hqFO : ∀ k : Fin qD, suffixFOSince specs finalSteps k.val ≤ qFO)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤
      2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) * Real.sqrt p := by
  have h1 := abs_measProb_hybridDiag_le hv hinit
  have h2 := abs_measProb_hybridRecord_le hv hinit
  have hsum_le :
      ∑ k : Fin qD, (suffixFOSince specs finalSteps k.val : ℝ) * (4 * Real.sqrt (2 * p)) ≤
        (qD : ℝ) * (qFO : ℝ) * (4 * Real.sqrt (2 * p)) := by
    calc _ ≤ ∑ _k : Fin qD, (qFO : ℝ) * (4 * Real.sqrt (2 * p)) :=
          Finset.sum_le_sum fun k _ => by
            have := Nat.cast_le (α := ℝ).mpr (hqFO k); gcongr
      _ = (qD : ℝ) * (qFO : ℝ) * (4 * Real.sqrt (2 * p)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc |measProb M (hybridDiag specs finalSteps 0 init) -
          measProb M (hybridRecord specs finalSteps qD init)|
      = |(measProb M (hybridDiag specs finalSteps 0 init) -
            measProb M (hybridDiag specs finalSteps qD init)) +
          (measProb M (hybridRecord specs finalSteps 0 init) -
            measProb M (hybridRecord specs finalSteps qD init))| := by
            rw [hybridDiag_last_eq_hybridRecord_zero]; ring_nf
    _ ≤ |measProb M (hybridDiag specs finalSteps 0 init) -
            measProb M (hybridDiag specs finalSteps qD init)| +
          |measProb M (hybridRecord specs finalSteps 0 init) -
            measProb M (hybridRecord specs finalSteps qD init)| := abs_add_le _ _
    _ ≤ (qD : ℝ) * (2 * Real.sqrt (2 * p)) +
          (qD : ℝ) * (qFO : ℝ) * (4 * Real.sqrt (2 * p)) := by linarith
    _ = 2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) * Real.sqrt p := by
        rw [Real.sqrt_mul (by norm_num)]; ring

/-- **Spread specialization (`p = 2 ^ (-γ)`).** -/
theorem abs_measProb_extract_hybrid_spread_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD qFO γ : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD}
    {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD}
    (hv : HybridValid specs finalSteps M ((2 : ℝ) ^ γ)⁻¹)
    (hqFO : ∀ k : Fin qD, suffixFOSince specs finalSteps k.val ≤ qFO)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤
      2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  have h := abs_measProb_extract_hybrid_le hv hqFO hinit
  rwa [Real.sqrt_inv] at h

/-- **Comparison with `gammaSpreadError`.** For all `qD, qFO, γ : ℕ`, the combined extraction
bound `2 * √2 * qD * (1 + 2 * qFO) * 2 ^ (-γ / 2)` is strictly dominated by
`gammaSpreadError qD qFO γ = 24 * qD * (qFO + 2 * qD) * 2 ^ (-γ / 2) + 4 * qD * 2 ^ (-γ)`. -/
theorem extract_bound_le_gammaSpreadError (qD qFO γ : ℕ) :
    2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ ≤
      gammaSpreadError qD qFO γ := by
  unfold gammaSpreadError
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcoef : 2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) ≤
      24 * (qD : ℝ) * ((qFO : ℝ) + 2 * (qD : ℝ)) := by
    by_cases h0 : qD = 0
    · subst h0; simp
    · have hqD_ge : (1 : ℝ) ≤ (qD : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have hqFO_nn : (0 : ℝ) ≤ (qFO : ℝ) := Nat.cast_nonneg qFO
      have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by linarith
      calc 2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ))
          ≤ 3 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) := by gcongr
        _ = 3 * (qD : ℝ) + 6 * (qD : ℝ) * (qFO : ℝ) := by ring
        _ ≤ 48 * (qD : ℝ) ^ 2 + 24 * (qD : ℝ) * (qFO : ℝ) := by nlinarith
        _ = 24 * (qD : ℝ) * ((qFO : ℝ) + 2 * (qD : ℝ)) := by ring
  have hinv_nn : 0 ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by positivity
  have htail_nn : 0 ≤ 4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hcoef hinv_nn]

end Xiphos.QROM
