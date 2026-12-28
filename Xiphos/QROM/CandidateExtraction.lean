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

private theorem list_findSome_update_of_nodup {α β : Type*} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {a₀ : α} {f : α → Option β} (h0 : f a₀ = none) :
    ∃ flag : Bool, ∀ g : α → Option β, (∀ a, a ≠ a₀ → g a = f a) →
      L.findSome? g = if flag then (g a₀).or (L.findSome? f) else L.findSome? f := by
  induction L with
  | nil => exact ⟨false, fun _ _ => rfl⟩
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
    by_cases ha : a = a₀
    · subst ha
      refine ⟨true, fun g hg => ?_⟩
      have hrest := list_findSome?_congr fun x hx => hg x fun heq => hnotmem (heq ▸ hx)
      simp only [List.findSome?_cons, h0, hrest, ↓reduceIte]; cases g a <;> rfl
    · cases hfa : f a with
      | some _ =>
        exact ⟨false, fun g hg => by simp [hg a ha, hfa]⟩
      | none =>
        obtain ⟨flag, hflag⟩ := ih hnd_rest
        exact ⟨flag, fun g hg => by simp [hg a ha, hfa, hflag g hg]⟩

/-- Public, computable, deterministic first-candidate extractor scanning `(j, msg)` over
`List.finRange M` and `msgEnum` in fixed lexicographic order. -/
def firstCandidate {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) : Option (Fin M × Msg) :=
  (List.finRange M).findSome? fun j =>
    msgEnum.findSome? fun msg =>
      if pred j msg (D (msg, pubPkh j)) then some (j, msg) else none

private theorem firstCandidate_eq_flatMap {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool) (D : DB (Msg × PkHash) m) :
    firstCandidate msgEnum pubPkh pred D =
      ((List.finRange M).flatMap fun j => msgEnum.map fun msg => (j, msg)).findSome?
        fun p => if pred p.1 p.2 (D (p.2, pubPkh p.1)) then some p else none := by
  unfold firstCandidate
  induction List.finRange M with
  | nil => rfl
  | cons j js ih =>
    have hmap : ∀ ms : List Msg,
        (ms.map fun msg => (j, msg)).findSome?
          (fun p => if pred p.1 p.2 (D (p.2, pubPkh p.1)) then some p else none) =
        ms.findSome? fun msg => if pred j msg (D (msg, pubPkh j)) then some (j, msg) else none :=
      fun ms => by induction ms with | nil => rfl | cons _ _ ihm => simp only [List.map_cons, List.findSome?_cons, ihm]
    simp only [List.findSome?_cons, List.flatMap_cons, List.findSome?_append, ih, hmap]
    cases msgEnum.findSome? fun msg =>
      if pred j msg (D (msg, pubPkh j)) then some (j, msg) else none <;> rfl

/-- Soundness of `firstCandidate`. -/
theorem firstCandidate_sound {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) {j : Fin M} {msg : Msg}
    (h : firstCandidate msgEnum pubPkh pred D = some (j, msg)) :
    msg ∈ msgEnum ∧ pred j msg (D (msg, pubPkh j)) = true := by
  rw [firstCandidate_eq_flatMap] at h
  rcases List.exists_of_findSome?_eq_some h with ⟨p, hp_mem, hp_val⟩
  rw [List.mem_flatMap] at hp_mem; rcases hp_mem with ⟨j', _, hp_map⟩
  rw [List.mem_map] at hp_map; rcases hp_map with ⟨msg', hmsg_mem, rfl⟩
  by_cases hp : pred j' msg' (D (msg', pubPkh j')) = true
  · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp_val
    rcases hp_val with ⟨rfl, rfl⟩; exact ⟨hmsg_mem, hp⟩
  · simp [hp] at hp_val

/-- `firstCandidate` returns `none` iff no `(j, msg)` with `msg ∈ msgEnum` satisfies `pred`. -/
theorem firstCandidate_none_iff {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (pubPkh : Fin M → PkHash)
    (pred : Fin M → Msg → Option (BitVec m) → Bool) (D : DB (Msg × PkHash) m) :
    firstCandidate msgEnum pubPkh pred D = none ↔
      ∀ j : Fin M, ∀ msg ∈ msgEnum, pred j msg (D (msg, pubPkh j)) = false := by
  rw [firstCandidate_eq_flatMap, List.findSome?_eq_none_iff]
  constructor
  · intro hall j msg hmsg
    have h := hall (j, msg) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_map.mpr ⟨msg, hmsg, rfl⟩⟩)
    cases hp : pred j msg (D (msg, pubPkh j)) <;> simp [hp] at h ⊢
  · intro hall p hp
    rw [List.mem_flatMap] at hp; rcases hp with ⟨j, _, hpm⟩
    rw [List.mem_map] at hpm; rcases hpm with ⟨msg, hmsg, rfl⟩
    simp [hall j msg hmsg]

/-- Completeness of `firstCandidate` for any complete enumeration `msgEnum`. -/
theorem firstCandidate_isSome_iff {M : ℕ} {Msg PkHash : Type*} {m : ℕ}
    (msgEnum : List Msg) (hcomp : ∀ msg : Msg, msg ∈ msgEnum)
    (pubPkh : Fin M → PkHash) (pred : Fin M → Msg → Option (BitVec m) → Bool)
    (D : DB (Msg × PkHash) m) :
    (firstCandidate msgEnum pubPkh pred D).isSome ↔
      ∃ j : Fin M, ∃ msg : Msg, pred j msg (D (msg, pubPkh j)) = true := by
  constructor
  · intro h; cases hc : firstCandidate msgEnum pubPkh pred D with
    | none => simp [hc] at h
    | some p => exact ⟨p.1, p.2, (firstCandidate_sound msgEnum pubPkh pred D hc).2⟩
  · rintro ⟨j, msg, hp⟩; cases hc : firstCandidate msgEnum pubPkh pred D with
    | some _ => rfl
    | none =>
      have hf := (firstCandidate_none_iff msgEnum pubPkh pred D).mp hc j msg (hcomp msg)
      simp [hf] at hp

/-- Single-coordinate fiber property: varying `D x` yields either a constant result or a
two-valued switch on a subset `T` of relative size at most `p`. -/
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
    TwoValuedFiber C p₂ := fun x D_rest =>
  (h x D_rest).imp id fun ⟨T, c₀, c₁, hT, heq⟩ => ⟨T, c₀, c₁, hT.trans hp, heq⟩

/-- Two-valued fiber lemma for `firstCandidate` under injective `pubPkh`. -/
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
    have hL_nd : L.Nodup :=
      List.nodup_flatMap.mpr ⟨fun _ _ => hnd.map fun _ _ h => (Prod.mk.inj h).2,
        (List.nodup_finRange M).pairwise_of_forall_ne fun _ _ _ _ hne _ ha1 ha2 => by
          rcases List.mem_map.mp ha1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp ha2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm⟩
    let f : Fin M × Msg → Option (Fin M × Msg) := fun q =>
      if pred q.1 q.2 (dbMerge (msg_x, pubPkh j₀) D_rest none (q.2, pubPkh q.1))
      then some q else none
    obtain ⟨flag, hflag⟩ := list_findSome_update_of_nodup hL_nd (a₀ := (j₀, msg_x)) (f := f)
      (by simp [f, hnone])
    have heval : ∀ d : Option (BitVec m),
        firstCandidate msgEnum pubPkh pred (dbMerge (msg_x, pubPkh j₀) D_rest d) =
          if flag then
            (if pred j₀ msg_x d then some (j₀, msg_x) else none).or (L.findSome? f)
          else L.findSome? f := fun d => by
      rw [firstCandidate_eq_flatMap]
      simpa only [dbMerge_self] using hflag
        (fun q => if pred q.1 q.2 (dbMerge (msg_x, pubPkh j₀) D_rest d (q.2, pubPkh q.1))
                  then some q else none)
        fun q hne => by
          have hc : (q.2, pubPkh q.1) ≠ (msg_x, pubPkh j₀) := fun heq =>
            hne (Prod.ext (hinj (Prod.mk.inj heq).2) (Prod.mk.inj heq).1)
          simp only [f, dbMerge_ne hc]
    cases flag
    · exact Or.inl fun _ _ => by simp [heval]
    · right
      refine ⟨Finset.univ.filter fun y : BitVec m => pred j₀ msg_x (some y) = true,
        L.findSome? f, some (j₀, msg_x), hfrac j₀ msg_x, fun d => ?_⟩
      rw [heval d]
      cases d with
      | none => simp [inSubsetOpt, hnone]
      | some y =>
        simp only [inSubsetOpt, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
        by_cases hy : pred j₀ msg_x (some y) = true <;> simp [hy]
  · refine Or.inl fun _ _ => ?_
    rw [firstCandidate_eq_flatMap, firstCandidate_eq_flatMap]
    exact list_findSome?_congr fun q _ => by
      simp only [dbMerge_ne (show (q.2, pubPkh q.1) ≠ (msg_x, pkh_x) from
        fun heq => hj ⟨q.1, (Prod.mk.inj heq).2⟩)]

/-! ## Immutable private candidate register and recorder unitary -/

/-- Finite immutable private register holding up to `qD` candidate slots. -/
abbrev PrivateRecord (α : Type*) (qD : ℕ) := Fin qD → Option (Option α)

/-- Empty private candidate register with every slot unrecorded (`none`). -/
def emptyRecord (α : Type*) (qD : ℕ) : PrivateRecord α qD := fun _ => none

/-- Materialize the private register as a plain `List (Option α)`. -/
def toRecordList {α : Type*} {qD : ℕ} (L : PrivateRecord α qD) : List (Option α) :=
  (List.finRange qD).map fun r => (L r).join

/-- Joint Hilbert-space state combining compressed-oracle registers with `PrivateRecord`. -/
abbrev CandState (X Z α : Type*) (m qD : ℕ) :=
  QState (X × BitVec m × (Z × PrivateRecord α qD) × DB X m)

private theorem involUnitary_isUnitaryCE {β : Type*} [Fintype β] {f : β → β}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-- Unitary writing a fixed candidate value `c` into private slot `r`. -/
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
  ext ⟨_, _, ⟨_, _⟩, _⟩; simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `writeRecordSlotUnitary` is unitary. -/
theorem writeRecordSlotUnitary_isUnitary {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype α] [DecidableEq α] {m qD : ℕ} (r : Fin qD) (c : Option α) :
    IsUnitary (writeRecordSlotUnitary (X := X) (Z := Z) (m := m) r c) :=
  involUnitary_isUnitaryCE fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `writeRecordSlotUnitary` commutes identically with `compO m`. -/
theorem writeRecordSlotUnitary_comm_compO {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (r : Fin qD) (c : Option α) (ψ : CandState X Z α m qD) :
    writeRecordSlotUnitary r c (compO m ψ) = compO m (writeRecordSlotUnitary r c ψ) := by
  ext ⟨_, _, ⟨_, _⟩, _⟩; rfl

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
  ext ⟨_, _, ⟨_, _⟩, _⟩; simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `candRecordOp` is unitary. -/
theorem candRecordOp_isUnitary {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [Fintype α] [DecidableEq α] {m qD : ℕ} (r : Fin qD) (C : DB X m → Option α) :
    IsUnitary (candRecordOp (X := X) (Z := Z) (m := m) r C) :=
  involUnitary_isUnitaryCE fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Recorders writing to distinct private slots `r₁ ≠ r₂` commute identically. -/
theorem candRecordOp_comm_ne {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    {r₁ r₂ : Fin qD} (hne : r₁ ≠ r₂) (C₁ C₂ : DB X m → Option α)
    (ψ : CandState X Z α m qD) :
    candRecordOp r₁ C₁ (candRecordOp r₂ C₂ ψ) = candRecordOp r₂ C₂ (candRecordOp r₁ C₁ ψ) := by
  ext ⟨_, _, ⟨_, _⟩, _⟩
  simp only [candRecordOp_apply, Function.update_of_ne hne.symm, Function.update_of_ne hne]
  rw [Function.update_comm hne.symm]

/-- Recording on slot `r' ≠ r` preserves `L r = some c`. -/
theorem candRecordOp_preserves_other_slot {X Z α : Type*} [DecidableEq α] {m qD : ℕ}
    {r r' : Fin qD} (hne : r ≠ r') (C' : DB X m → Option α) (c : Option α)
    {ψ : CandState X Z α m qD}
    (hsupp : ∀ x y z L D, L r ≠ some c → ψ (x, y, (z, L), D) = 0) :
    ∀ x y z L D, L r ≠ some c → candRecordOp r' C' ψ (x, y, (z, L), D) = 0 :=
  fun x y z L D hne_c => hsupp x y z _ D (by simpa [Function.update_of_ne hne] using hne_c)

/-- Two-valued fiber expansion of `candRecordOp r C`. -/
theorem candRecordOp_apply_merge_twoValued {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (r : Fin qD) (C : DB X m → Option α)
    (x : X) (D_rest : DBRest X m x) (T : Finset (BitVec m)) (c₀ c₁ : Option α)
    (htwo : ∀ d, C (dbMerge x D_rest d) = if inSubsetOpt T d then c₁ else c₀)
    (ψ : CandState X Z α m qD) (y : BitVec m) (z : Z) (L : PrivateRecord α qD)
    (d : Option (BitVec m)) :
    candRecordOp r C ψ (x, y, (z, L), dbMerge x D_rest d) =
      (if inSubsetOpt T d then writeRecordSlotUnitary r c₁ ψ (x, y, (z, L), dbMerge x D_rest d)
       else writeRecordSlotUnitary r c₀ ψ (x, y, (z, L), dbMerge x D_rest d)) := by
  rw [candRecordOp_apply, htwo d]; by_cases hd : inSubsetOpt T d <;> simp [hd]

/-! ## Candidate-recorder commutator bound against `compO` -/

private theorem norm_sq_comm_twoValued_fiber {α : Type*} [Fintype α] [DecidableEq α]
    {m qD : ℕ} (r : Fin qD) (T : Finset (BitVec m)) (c₀ c₁ : Option α)
    (φ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :
    let sw (c : Option α) (L : PrivateRecord α qD) : PrivateRecord α qD :=
      Function.update L r (swapVal none (some c) (L r))
    let recF (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :=
      WithLp.toLp 2 fun q => χ (q.1, sw (if inSubsetOpt T q.2.2 then c₁ else c₀) q.2.1, q.2.2)
    let O (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :=
      WithLp.toLp 2 fun q => compOLocal m (WithLp.toLp 2 fun p => χ (p.1, q.2.1, p.2)) (q.1, q.2.2)
    ‖recF (O φ) - O (recF φ)‖ ^ 2 ≤ 32 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  intro sw recF O
  let P (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))) :=
    WithLp.toLp 2 fun q => if inSubsetOpt T q.2.2 then χ q else 0
  have hV_norm : ∀ (c : Option α) (χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m))),
      ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m), ‖χ (q.1, sw c q.2.1, q.2.2)‖ ^ 2 = ‖χ‖ ^ 2 :=
    fun c χ => by
      let fsw : BitVec m × PrivateRecord α qD × Option (BitVec m) →
          BitVec m × PrivateRecord α qD × Option (BitVec m) := fun q => (q.1, sw c q.2.1, q.2.2)
      have hinv : Function.Involutive fsw := fun ⟨_, _, _⟩ => by
        simp [fsw, sw, Function.update_self, Function.update_idem, swapVal_involutive]
      rw [QState.norm_sq_eq]; exact Fintype.sum_equiv ⟨fsw, fsw, hinv, hinv⟩ _ _ fun _ => rfl
  set W := P (O φ) - O (P φ)
  have hdecomp : ∀ q, (recF (O φ) - O (recF φ)) q =
      W (q.1, sw c₁ q.2.1, q.2.2) - W (q.1, sw c₀ q.2.1, q.2.2) := fun ⟨y, L, d⟩ => by
    change recF (O φ) (y, L, d) - O (recF φ) (y, L, d) = _
    have hO_rec : O (recF φ) (y, L, d) =
        O (WithLp.toLp 2 fun q => φ (q.1, sw c₀ q.2.1, q.2.2)) (y, L, d) +
        O (P (WithLp.toLp 2 fun q => φ (q.1, sw c₁ q.2.1, q.2.2))) (y, L, d) -
        O (P (WithLp.toLp 2 fun q => φ (q.1, sw c₀ q.2.1, q.2.2))) (y, L, d) := by
      simp only [O, P, recF]
      rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
            φ (p.1, sw (if inSubsetOpt T p.2 then c₁ else c₀) L, p.2)) =
          (WithLp.toLp 2 fun p => φ (p.1, sw c₀ L, p.2)) +
          (WithLp.toLp 2 fun p => if inSubsetOpt T p.2 then φ (p.1, sw c₁ L, p.2) else 0) -
          (WithLp.toLp 2 fun p => if inSubsetOpt T p.2 then φ (p.1, sw c₀ L, p.2) else 0) by
        ext ⟨_, d'⟩; by_cases hd' : inSubsetOpt T d' <;> simp [hd'], map_sub, map_add]; rfl
    rw [hO_rec]; simp only [recF, W, P, O, PiLp.sub_apply]
    by_cases hd : inSubsetOpt T d <;> simp [hd] <;> abel
  have hW_norm : ‖W‖ ^ 2 ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
    have hsplit : ∀ χ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m)),
        ‖χ‖ ^ 2 = ∑ L : PrivateRecord α qD,
          ‖(WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) => χ (p.1, L, p.2) : QState _)‖ ^ 2 :=
      fun χ => by
        rw [QState.norm_sq_eq, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by rw [QState.norm_sq_eq, Fintype.sum_prod_type]
    rw [hsplit W, hsplit φ, Finset.mul_sum]; refine Finset.sum_le_sum fun L _ => ?_
    set ψL : QState (BitVec m × Option (BitVec m)) := WithLp.toLp 2 fun p => φ (p.1, L, p.2)
    rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) => W (p.1, L, p.2)) =
      subsetProjPair T (compOLocal m ψL) - compOLocal m (subsetProjPair T ψL) by ext ⟨_, _⟩; rfl]
    exact norm_sq_comm_subsetProjPair_compOLocal T ψL
  have htri : ‖recF (O φ) - O (recF φ)‖ ^ 2 ≤ 4 * ‖W‖ ^ 2 := by
    rw [QState.norm_sq_eq]
    calc ∑ q, ‖(recF (O φ) - O (recF φ)) q‖ ^ 2
        ≤ ∑ q, (2 * ‖W (q.1, sw c₁ q.2.1, q.2.2)‖ ^ 2 + 2 * ‖W (q.1, sw c₀ q.2.1, q.2.2)‖ ^ 2) :=
          Finset.sum_le_sum fun q _ => by
            rw [hdecomp q]; nlinarith [norm_sub_le (W (q.1, sw c₁ q.2.1, q.2.2)) (W (q.1, sw c₀ q.2.1, q.2.2)),
              norm_nonneg (W (q.1, sw c₁ q.2.1, q.2.2) - W (q.1, sw c₀ q.2.1, q.2.2)),
              norm_nonneg (W (q.1, sw c₁ q.2.1, q.2.2)), norm_nonneg (W (q.1, sw c₀ q.2.1, q.2.2)),
              sq_nonneg (‖W (q.1, sw c₁ q.2.1, q.2.2)‖ - ‖W (q.1, sw c₀ q.2.1, q.2.2)‖)]
      _ = 4 * ‖W‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hV_norm c₁, hV_norm c₀]
          ring
  linarith

/-- Candidate-recorder commutator bound against `compO` (no `ValidCompState` precondition). -/
theorem norm_comm_candRecordOp_compO_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
    (r : Fin qD) (C : DB X m → Option α) {p : ℝ} (hp_nn : 0 ≤ p)
    (htwo : TwoValuedFiber C p) (ψ : CandState X Z α m qD) :
    ‖candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ)‖ ≤
      4 * Real.sqrt (2 * p) * ‖ψ‖ := by
  let e : (X × BitVec m × (Z × PrivateRecord α qD) × DB X m) ≃
      (x : X) × Z × DBRest X m x × (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
    ⟨fun ⟨x, y, ⟨z, L⟩, D⟩ => ⟨x, z, fun u => D u.1, (y, L, D x)⟩,
     fun ⟨x, z, D_rest, (y, L, d)⟩ => (x, y, (z, L), dbMerge x D_rest d),
     fun ⟨x, _, ⟨_, _⟩, _⟩ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun x' => by
       by_cases h : x' = x <;> [subst h; skip] <;> simp [dbMerge_ne, *]))),
     fun ⟨_, _, _, (_, _, _)⟩ => Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext
       (funext fun u => by simp [dbMerge_ne u.2]) (by simp))))⟩
  have hsum_re : ∀ χ : CandState X Z α m qD,
      ‖χ‖ ^ 2 = ∑ x : X, ∑ z : Z, ∑ D_rest : DBRest X m x,
        ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖χ (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 := fun χ => by
    rw [QState.norm_sq_eq, ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have hsq : ‖candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ)‖ ^ 2 ≤
      32 * p * ‖ψ‖ ^ 2 := by
    rw [hsum_re, hsum_re ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun D_rest _ => ?_
    set φ : QState (BitVec m × PrivateRecord α qD × Option (BitVec m)) :=
      WithLp.toLp 2 fun q => ψ (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)
    rw [show (∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖ψ (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2) = ‖φ‖ ^ 2 from
      (QState.norm_sq_eq φ).symm]
    rcases htwo x D_rest with hconst | ⟨T, c₀, c₁, hT, hT_eq⟩
    · have hz : ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖(candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ))
            (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun ⟨y, L, d⟩ _ => by
          change ‖candRecordOp r C (compO m ψ) (x, y, (z, L), dbMerge x D_rest d) -
            compO m (candRecordOp r C ψ) (x, y, (z, L), dbMerge x D_rest d)‖ ^ 2 = 0
          rw [candRecordOp_apply, compO_apply_merge, compO_apply_merge,
            show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                candRecordOp r C ψ (x, p.1, (z, L), dbMerge x D_rest p.2)) =
              WithLp.toLp 2 fun p => ψ (x, p.1,
                (z, Function.update L r (swapVal none (some (C (dbMerge x D_rest d))) (L r))),
                dbMerge x D_rest p.2) by ext ⟨_, d'⟩; simp [candRecordOp_apply, hconst d' d],
            sub_self, norm_zero]; norm_num
      rw [hz]; positivity
    · have hmatch : ∑ q : BitVec m × PrivateRecord α qD × Option (BitVec m),
          ‖(candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ))
            (x, q.1, (z, q.2.1), dbMerge x D_rest q.2.2)‖ ^ 2 ≤
          32 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
        refine le_trans (le_of_eq ?_) (norm_sq_comm_twoValued_fiber r T c₀ c₁ φ)
        rw [QState.norm_sq_eq]
        refine Finset.sum_congr rfl fun ⟨y, L, d⟩ _ => congrArg (fun u : ℂ => ‖u‖ ^ 2) ?_
        have h1 : candRecordOp r C (compO m ψ) (x, y, (z, L), dbMerge x D_rest d) =
            compOLocal m (WithLp.toLp 2 fun p =>
              φ (p.1, Function.update L r
                (swapVal none (some (if inSubsetOpt T d then c₁ else c₀)) (L r)), p.2)) (y, d) := by
          rw [candRecordOp_apply, compO_apply_merge, hT_eq d]
        have h2 : compO m (candRecordOp r C ψ) (x, y, (z, L), dbMerge x D_rest d) =
            compOLocal m (WithLp.toLp 2 fun p =>
              φ (p.1, Function.update L r
                (swapVal none (some (if inSubsetOpt T p.2 then c₁ else c₀)) (L r)), p.2)) (y, d) := by
          rw [compO_apply_merge]
          exact congrArg (fun v : QState (BitVec m × Option (BitVec m)) => compOLocal m v (y, d))
            (by ext ⟨_, d'⟩; simp [candRecordOp_apply, hT_eq d', φ])
        exact congrArg₂ Sub.sub h1 h2
      calc _ ≤ 32 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := hmatch
        _ ≤ 32 * p * ‖φ‖ ^ 2 := by gcongr
  have hrhs_sq : (4 * Real.sqrt (2 * p) * ‖ψ‖) ^ 2 = 32 * p * ‖ψ‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  nlinarith [norm_nonneg (candRecordOp r C (compO m ψ) - compO m (candRecordOp r C ψ)),
    show 0 ≤ 4 * Real.sqrt (2 * p) * ‖ψ‖ by positivity]

/-- Candidate-recorder commutator bound specialized to `firstCandidate`. -/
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

/-- One step in a suffix quantum circuit executed after a candidate recorder `E_r`. -/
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
  | cons st _ ih => cases st <;> simp [suffixStepsFOQueryCount, ih] <;> omega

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
  | cons st _ ih => cases st <;> simp [runSuffixSteps, ih]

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
  | cons st _ ih =>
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
  | cons st _ ih =>
    cases st with
    | foQuery => exact (ih hval).comp (compO_isUnitary m)
    | routedFOQuery _ => exact (ih hval.2.2).comp (hval.1.comp ((compO_isUnitary m).comp hval.1))
    | commOp _ => exact (ih hval.2.2).comp hval.1

/-- Multi-step candidate-recorder commutator bound charging only `.H_FO` queries. -/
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
  have hcons : ∀ (U : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD)
      (rest : List (SuffixStep X Z α m qD)) (hU : IsUnitary U)
      (hrest : ValidSuffixSteps E rest) (φ : CandState X Z α m qD)
      (hih : ‖E (runSuffixSteps rest (U φ)) - runSuffixSteps rest (E (U φ))‖ ≤
        (suffixStepsFOQueryCount rest : ℝ) * (4 * Real.sqrt (2 * p)) * ‖U φ‖)
      (hU_comm : ‖E (U φ) - U (E φ)‖ ≤ 4 * Real.sqrt (2 * p) * ‖φ‖),
      ‖E (runSuffixSteps rest (U φ)) - runSuffixSteps rest (U (E φ))‖ ≤
        ((suffixStepsFOQueryCount rest + 1 : ℕ) : ℝ) * (4 * Real.sqrt (2 * p)) * ‖φ‖ :=
    fun U rest hU hrest φ hih hU_comm => by
      have hUr : IsUnitary (runSuffixSteps rest) := runSuffixSteps_isUnitary rest hrest
      rw [hU.norm_eq] at hih
      calc _ = ‖(E (runSuffixSteps rest (U φ)) - runSuffixSteps rest (E (U φ))) +
              runSuffixSteps rest (E (U φ) - U (E φ))‖ := by congr 1; rw [map_sub]; abel
        _ ≤ ‖E (runSuffixSteps rest (U φ)) - runSuffixSteps rest (E (U φ))‖ +
              ‖E (U φ) - U (E φ)‖ := by
            have := norm_add_le (E (runSuffixSteps rest (U φ)) - runSuffixSteps rest (E (U φ)))
              (runSuffixSteps rest (E (U φ) - U (E φ)))
            rwa [hUr.norm_eq] at this
        _ ≤ _ := by push_cast; linarith
  induction steps generalizing ψ with
  | nil => simp [runSuffixSteps, suffixStepsFOQueryCount]
  | cons st rest ih =>
    cases st with
    | foQuery =>
      exact hcons (compO m) rest (compO_isUnitary m) hval ψ (ih (compO m ψ) hval)
        (norm_comm_candRecordOp_compO_le r C hp_nn htwo ψ)
    | routedFOQuery R =>
      rcases hval with ⟨hR_u, hR_comm, hrest⟩
      refine hcons (R.comp ((compO m).comp R)) rest (hR_u.comp ((compO_isUnitary m).comp hR_u))
        hrest ψ (ih _ hrest) ?_
      change ‖E (R (compO m (R ψ))) - R (compO m (R (E ψ)))‖ ≤ _
      rw [hR_comm, ← hR_comm ψ, ← map_sub, hR_u.norm_eq]
      simpa [hR_u.norm_eq] using norm_comm_candRecordOp_compO_le r C hp_nn htwo (R ψ)
    | commOp U =>
      rcases hval with ⟨hU_u, hU_comm, hrest⟩
      change ‖E (runSuffixSteps rest (U ψ)) - runSuffixSteps rest (U (E ψ))‖ ≤ _
      rw [← hU_comm ψ]; simpa [suffixStepsFOQueryCount, hU_u.norm_eq] using ih (U ψ) hrest

/-- Live suffix candidate-recording disturbance bound charging strictly `.H_FO` queries. -/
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
  rw [show measProb M (S ψ) = measProb M (E (S ψ)) by unfold measProb; rw [hM_comm, hE.norm_eq]]
  calc _ ≤ ‖S (E ψ) - E (S ψ)‖ := abs_measProb_sub_le_of_norm_eq hM
          (by rw [hS.norm_eq, hE.norm_eq, hE.norm_eq, hS.norm_eq])
          (by rw [hS.norm_eq, hE.norm_eq]; exact hψ)
    _ = ‖E (S ψ) - S (E ψ)‖ := norm_sub_rev _ _
    _ ≤ (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) * ‖ψ‖ :=
        norm_comm_candRecordOp_runSuffixSteps_le r C hp_nn htwo steps hval ψ
    _ ≤ (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) := by
        have : 0 ≤ (suffixStepsFOQueryCount steps : ℝ) * (4 * Real.sqrt (2 * p)) := by positivity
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

/-- Step list of a single round executing `preSteps` followed by `valDiag`. -/
def roundDiagSteps {X Z α : Type*} {m qD : ℕ} (spec : RoundSpec X Z α m qD) :
    List (SuffixStep X Z α m qD) :=
  spec.preSteps ++ [.commOp spec.valDiag]

/-- Execute rounds `[start, start + len)` using pure `ℕ` recursion (zero `▸` casts). -/
noncomputable def runHybridRange {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (diagCount recCount : ℕ) :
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

private theorem runHybridRange_congr_counts {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (specs : Fin qD → RoundSpec X Z α m qD)
    {d₁ d₂ r₁ r₂ : ℕ} (start len : ℕ) (hle : start + len ≤ qD)
    (hd : ∀ i, start ≤ i → i < start + len → (i < d₁ ↔ i < d₂))
    (hr : ∀ i, start ≤ i → i < start + len → (i < r₁ ↔ i < r₂))
    (ψ : CandState X Z α m qD) :
    runHybridRange specs d₁ r₁ start len hle ψ =
      runHybridRange specs d₂ r₂ start len hle ψ := by
  induction len generalizing start ψ with
  | zero => rfl
  | succ len ih =>
    simp only [runHybridRange, hd start le_rfl (by omega), hr start le_rfl (by omega)]
    exact ih (start + 1) (by omega)
      (fun i h1 h2 => hd i (by omega) (by omega))
      (fun i h1 h2 => hr i (by omega) (by omega)) _

/-- Split `runHybridRange` at `a` followed by `b` rounds. -/
theorem runHybridRange_add {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (diagCount recCount : ℕ)
    (start a b : ℕ) (hle : start + (a + b) ≤ qD) (ψ : CandState X Z α m qD) :
    runHybridRange specs diagCount recCount start (a + b) hle ψ =
      runHybridRange specs diagCount recCount (start + a) b (by omega)
        (runHybridRange specs diagCount recCount start a (by omega) ψ) := by
  have hcl : ∀ (s : ℕ) {n₁ n₂ : ℕ}, n₁ = n₂ → ∀ (h₁ : s + n₁ ≤ qD) (h₂ : s + n₂ ≤ qD) φ,
      runHybridRange specs diagCount recCount s n₁ h₁ φ =
        runHybridRange specs diagCount recCount s n₂ h₂ φ := by
    intro _ _ _ h _ _ _; subst h; rfl
  have hcs : ∀ {s₁ s₂ : ℕ}, s₁ = s₂ → ∀ (h₁ : s₁ + b ≤ qD) (h₂ : s₂ + b ≤ qD) φ,
      runHybridRange specs diagCount recCount s₁ b h₁ φ =
        runHybridRange specs diagCount recCount s₂ b h₂ φ := by
    intro _ _ h _ _ _; subst h; rfl
  induction a generalizing start ψ with
  | zero => simp [runHybridRange]
  | succ a ih =>
    rw [hcl start (by omega : a + 1 + b = a + b + 1) hle (by omega) ψ]
    change runHybridRange specs diagCount recCount (start + 1) (a + b) (by omega) _ = _
    rw [ih (start + 1) (by omega)]
    exact hcs (by omega) (by omega) (by omega) _

/-- Decompose `runHybridRange specs d r 0 qD` around a single round `k < qD`. -/
private theorem runHybridRange_split_at {X Z α : Type*} [DecidableEq X] [DecidableEq α]
    {m qD : ℕ} (specs : Fin qD → RoundSpec X Z α m qD) (d r k : ℕ) (hk : k < qD)
    (init : CandState X Z α m qD) :
    runHybridRange specs d r 0 qD (by omega) init =
      runHybridRange specs d r (k + 1) (qD - (k + 1)) (by omega)
        (let ψpre := runSuffixSteps (specs ⟨k, hk⟩).preSteps (runHybridRange specs d r 0 k (by omega) init)
         let ψval := if k < d then (specs ⟨k, hk⟩).valDiag ψpre else (specs ⟨k, hk⟩).valReal ψpre
         if k < r then candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn ψval else ψval) := by
  have hcast : ∀ (n : ℕ) (hn : 0 + n ≤ qD), n = qD →
      runHybridRange specs d r 0 n hn init = runHybridRange specs d r 0 qD (by omega) init := by
    intro _ _ heq; subst heq; rfl
  rw [← hcast (k + (1 + (qD - (k + 1)))) (by omega) (by omega),
    runHybridRange_add specs d r 0 k (1 + (qD - (k + 1))) (by omega) init]
  simp only [zero_add]
  rw [runHybridRange_add specs d r k 1 (qD - (k + 1)) (by omega)]
  simp only [runHybridRange]

/-- Convert a recorder-free diagonal range into a single `runSuffixSteps` list. -/
def diagRangeSteps {X Z α : Type*} {m qD : ℕ} (specs : Fin qD → RoundSpec X Z α m qD) :
    (start len : ℕ) → start + len ≤ qD → List (SuffixStep X Z α m qD)
  | _, 0, _ => []
  | start, len + 1, hle =>
      roundDiagSteps (specs ⟨start, by omega⟩) ++ diagRangeSteps specs (start + 1) len (by omega)

/-- Running `diagRangeSteps` agrees identically with `runHybridRange specs qD 0`. -/
theorem runSuffixSteps_diagRangeSteps {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD)
    (start len : ℕ) (hle : start + len ≤ qD) (ψ : CandState X Z α m qD) :
    runSuffixSteps (diagRangeSteps specs start len hle) ψ =
      runHybridRange specs qD 0 start len hle ψ := by
  induction len generalizing start ψ with
  | zero => rfl
  | succ _ ih =>
    simp [diagRangeSteps, runSuffixSteps_append, roundDiagSteps, runSuffixSteps, ih,
      runHybridRange, show start < qD by omega]

/-- `.H_FO` query count inside rounds `[start, start + len)`. -/
theorem suffixStepsFOQueryCount_diagRangeSteps {X Z α : Type*} {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (start len : ℕ) (hle : start + len ≤ qD) :
    suffixStepsFOQueryCount (diagRangeSteps specs start len hle) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin qD => start ≤ r.val ∧ r.val < start + len),
        suffixStepsFOQueryCount (specs r).preSteps := by
  induction len generalizing start with
  | zero =>
    simp only [diagRangeSteps, suffixStepsFOQueryCount]
    exact (Finset.sum_eq_zero fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega).symm
  | succ len ih =>
    rw [diagRangeSteps, suffixStepsFOQueryCount_append, roundDiagSteps,
      suffixStepsFOQueryCount_append, ih (start + 1) (by omega)]
    have h0 : suffixStepsFOQueryCount ([SuffixStep.commOp (specs ⟨start, by omega⟩).valDiag]) = 0 := rfl
    rw [h0, add_zero, show Finset.univ.filter (fun r : Fin qD => start ≤ r.val ∧ r.val < start + (len + 1)) =
      insert ⟨start, by omega⟩
        (Finset.univ.filter (fun r : Fin qD => start + 1 ≤ r.val ∧ r.val < start + 1 + len)) by
      ext r; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp)]

/-- Full hybrid runner executing all `qD` rounds followed by `finalSteps`. -/
noncomputable def runHybrid {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (finalSteps : List (SuffixStep X Z α m qD))
    (diagCount recCount : ℕ) (init : CandState X Z α m qD) : CandState X Z α m qD :=
  runSuffixSteps finalSteps (runHybridRange specs diagCount recCount 0 qD (by omega) init)

/-- Diagonal-switching hybrid `H_k^{diag}`. -/
noncomputable def hybridDiag {X Z α : Type*} [DecidableEq X] [DecidableEq α] {m qD : ℕ}
    (specs : Fin qD → RoundSpec X Z α m qD) (finalSteps : List (SuffixStep X Z α m qD))
    (k : ℕ) (init : CandState X Z α m qD) : CandState X Z α m qD :=
  runHybrid specs finalSteps k 0 init

/-- Record-insertion hybrid `H_k^{record}`. -/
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
  | succ _ ih =>
    simp only [runHybridRange]; rw [ih]
    have hlt : start < qD := by omega
    have h3 : ∀ φ : CandState X Z α m qD, ‖if start < recCount then candRecordOp ⟨start, hlt⟩
      (specs ⟨start, hlt⟩).candFn φ else φ‖ = ‖φ‖ :=
      fun _ => by split_ifs <;> [exact (candRecordOp_isUnitary _ _).norm_eq _; rfl]
    have h2 : ∀ φ : CandState X Z α m qD, ‖if start < diagCount then (specs ⟨start, hlt⟩).valDiag φ
      else (specs ⟨start, hlt⟩).valReal φ‖ = ‖φ‖ :=
      fun _ => by split_ifs <;> [exact (hdiag_u _).norm_eq _; exact (hreal_u _).norm_eq _]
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
  | succ _ ih =>
    simp only [runHybridRange]; rw [ih]
    have hlt : start < qD := by omega
    have h3 : ∀ u v : CandState X Z α m qD, ‖(if start < recCount then candRecordOp ⟨start, hlt⟩
        (specs ⟨start, hlt⟩).candFn u else u) -
      (if start < recCount then candRecordOp ⟨start, hlt⟩
        (specs ⟨start, hlt⟩).candFn v else v)‖ = ‖u - v‖ :=
      fun _ _ => by split_ifs <;> [exact (candRecordOp_isUnitary _ _).dist_eq _ _; rfl]
    have h2 : ∀ u v : CandState X Z α m qD, ‖(if start < diagCount then (specs ⟨start, hlt⟩).valDiag u
        else (specs ⟨start, hlt⟩).valReal u) -
      (if start < diagCount then (specs ⟨start, hlt⟩).valDiag v
        else (specs ⟨start, hlt⟩).valReal v)‖ = ‖u - v‖ :=
      fun _ _ => by split_ifs <;> [exact (hdiag_u _).dist_eq _ _; exact (hreal_u _).dist_eq _ _]
    rw [h3, h2, (hpre_u _).dist_eq]

/-- Bundles the unitarity, commutativity, and two-valued fiber obligations for the hybrid runner. -/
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
  /-- Per-round real-vs-diagonal validation difference bound. -/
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

private theorem abs_sub_telescope_le (f : ℕ → ℝ) (b : ℕ → ℝ) {n : ℕ}
    (hstep : ∀ k < n, |f k - f (k + 1)| ≤ b k) :
    |f 0 - f n| ≤ ∑ k ∈ Finset.range n, b k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc |f 0 - f (n + 1)|
        = |(f 0 - f n) + (f n - f (n + 1))| := by ring_nf
      _ ≤ |f 0 - f n| + |f n - f (n + 1)| := abs_add_le _ _
      _ ≤ _ := add_le_add (ih fun k hk => hstep k (Nat.lt_succ_of_lt hk))
          (hstep n (Nat.lt_succ_self n))

section HybridTheorems

variable {X Z α : Type*} [Fintype X] [DecidableEq X]
  [Fintype Z] [Fintype α] [DecidableEq α] {m qD : ℕ}
  {specs : Fin qD → RoundSpec X Z α m qD}
  {finalSteps : List (SuffixStep X Z α m qD)}
  {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD} {p : ℝ}

/-- Single diagonal-switch hybrid step bound (`≤ 2 * √(2 * p)`). -/
theorem abs_measProb_hybridDiag_step_le (hv : HybridValid specs finalSteps M p)
    (k : ℕ) (hk : k < qD) {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps k init) -
      measProb M (hybridDiag specs finalSteps (k + 1) init)| ≤
      2 * Real.sqrt (2 * p) := by
  have hpre_eq := runHybridRange_congr_counts specs (d₁ := k) (d₂ := k + 1) (r₁ := 0) (r₂ := 0)
    0 k (by omega) (fun i _ h2 => by omega) (fun _ _ _ => Iff.rfl) init
  have htail_eq := fun ψ => runHybridRange_congr_counts specs (d₁ := k + 1) (d₂ := k)
    (r₁ := 0) (r₂ := 0) (k + 1) (qD - (k + 1)) (by omega)
    (fun i h1 _ => by omega) (fun _ _ _ => Iff.rfl) ψ
  set ψpre := runSuffixSteps (specs ⟨k, hk⟩).preSteps
    (runHybridRange specs k 0 0 k (by omega) init)
  have hψpre_norm : ‖ψpre‖ ≤ 1 := by
    rw [(hv.hpre_u ⟨k, hk⟩).norm_eq,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u k 0 0 k _ init]
    exact hinit
  have hk0 : hybridDiag specs finalSteps k init =
      runSuffixSteps finalSteps (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
        ((specs ⟨k, hk⟩).valReal ψpre)) := by
    unfold hybridDiag runHybrid; rw [runHybridRange_split_at specs k 0 k hk init]
    simp [ψpre]
  have hk1 : hybridDiag specs finalSteps (k + 1) init =
      runSuffixSteps finalSteps (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
        ((specs ⟨k, hk⟩).valDiag ψpre)) := by
    unfold hybridDiag runHybrid; rw [runHybridRange_split_at specs (k + 1) 0 k hk init]
    simp only [Nat.lt_succ_self, Nat.not_lt_zero, ↓reduceIte, ← hpre_eq, htail_eq]; rfl
  rw [hk0, hk1]
  calc _ ≤ ‖runSuffixSteps finalSteps (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
              ((specs ⟨k, hk⟩).valReal ψpre)) -
            runSuffixSteps finalSteps (runHybridRange specs k 0 (k + 1) (qD - (k + 1)) (by omega)
              ((specs ⟨k, hk⟩).valDiag ψpre))‖ :=
          abs_measProb_sub_le_of_norm_eq hv.hM
            (by rw [hv.hfinal_u.norm_eq, hv.hfinal_u.norm_eq,
                norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u,
                norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u,
                (hv.hreal_u ⟨k, hk⟩).norm_eq, (hv.hdiag_u ⟨k, hk⟩).norm_eq])
            (by rw [hv.hfinal_u.norm_eq,
                norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u,
                (hv.hreal_u ⟨k, hk⟩).norm_eq]; exact hψpre_norm)
    _ = ‖(specs ⟨k, hk⟩).valReal ψpre - (specs ⟨k, hk⟩).valDiag ψpre‖ := by
          rw [hv.hfinal_u.dist_eq, dist_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u]
    _ ≤ 2 * Real.sqrt (2 * p) * ‖ψpre‖ := hv.hval_diff ⟨k, hk⟩ ψpre
    _ ≤ 2 * Real.sqrt (2 * p) := by
        have hnn : 0 ≤ 2 * Real.sqrt (2 * p) := by positivity
        nlinarith [norm_nonneg ψpre]

/-- Full telescoping bound across all `qD` diagonal-switching steps. -/
theorem abs_measProb_hybridDiag_le (hv : HybridValid specs finalSteps M p)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridDiag specs finalSteps qD init)| ≤
      (qD : ℝ) * (2 * Real.sqrt (2 * p)) := by
  have h := abs_sub_telescope_le (fun k => measProb M (hybridDiag specs finalSteps k init))
    (fun _ => 2 * Real.sqrt (2 * p)) fun k hk => abs_measProb_hybridDiag_step_le hv k hk hinit
  simpa using h

/-- Single record-insertion hybrid step bound (`≤ suffixFOSince k * 4 * √(2 * p)`). -/
theorem abs_measProb_hybridRecord_step_le (hv : HybridValid specs finalSteps M p)
    (k : ℕ) (hk : k < qD) {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridRecord specs finalSteps (k + 1) init) -
      measProb M (hybridRecord specs finalSteps k init)| ≤
      (suffixFOSince specs finalSteps k : ℝ) * (4 * Real.sqrt (2 * p)) := by
  have hpre_eq := runHybridRange_congr_counts specs (d₁ := qD) (d₂ := qD) (r₁ := k + 1) (r₂ := k)
    0 k (by omega) (fun _ _ _ => Iff.rfl) (fun i _ h2 => by omega) init
  have htail_zero : ∀ rc ≤ k + 1, ∀ ψ,
      runHybridRange specs qD rc (k + 1) (qD - (k + 1)) (by omega) ψ =
      runHybridRange specs qD 0 (k + 1) (qD - (k + 1)) (by omega) ψ :=
    fun rc hrc ψ => runHybridRange_congr_counts specs (d₁ := qD) (d₂ := qD) (r₁ := rc) (r₂ := 0)
      (k + 1) (qD - (k + 1)) (by omega) (fun _ _ _ => Iff.rfl) (fun i h1 _ => by omega) ψ
  set ψpre := (specs ⟨k, hk⟩).valDiag
    (runSuffixSteps (specs ⟨k, hk⟩).preSteps (runHybridRange specs qD k 0 k (by omega) init))
  have hψpre_norm : ‖ψpre‖ ≤ 1 := by
    rw [(hv.hdiag_u ⟨k, hk⟩).norm_eq, (hv.hpre_u ⟨k, hk⟩).norm_eq,
      norm_runHybridRange_eq specs hv.hpre_u hv.hreal_u hv.hdiag_u qD k 0 k _ init]
    exact hinit
  let tailSteps := diagRangeSteps specs (k + 1) (qD - (k + 1)) (by omega) ++ finalSteps
  have htail_valid :
      ValidSuffixSteps (candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn) tailSteps := by
    refine ValidSuffixSteps.append ?_ (hv.hfinal_valid ⟨k, hk⟩)
    have hgen : ∀ (start len : ℕ) (hle : start + len ≤ qD), k < start →
        ValidSuffixSteps (candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn)
          (diagRangeSteps specs start len hle) := fun start len hle hlo => by
      induction len generalizing start with
      | zero => exact trivial
      | succ _ ih =>
        exact ValidSuffixSteps.append
          (ValidSuffixSteps.append (hv.hpre_valid ⟨k, hk⟩ ⟨start, by omega⟩ hlo)
            ⟨hv.hdiag_u ⟨start, by omega⟩, hv.hdiag_comm ⟨k, hk⟩ ⟨start, by omega⟩ hlo, trivial⟩)
          (ih (start + 1) (by omega) (by omega))
    exact hgen (k + 1) (qD - (k + 1)) (by omega) (by omega)
  have hcnt : suffixStepsFOQueryCount tailSteps = suffixFOSince specs finalSteps k := by
    simp only [tailSteps, suffixStepsFOQueryCount_append, suffixStepsFOQueryCount_diagRangeSteps,
      suffixFOSince]
    congr 1; exact Finset.sum_congr (by ext r; have := r.isLt; simp; omega) fun _ _ => rfl
  have hk1 : hybridRecord specs finalSteps (k + 1) init =
      runSuffixSteps tailSteps (candRecordOp ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn ψpre) := by
    unfold hybridRecord runHybrid; rw [runHybridRange_split_at specs qD (k + 1) k hk init]
    simp only [hk, Nat.lt_succ_self, ↓reduceIte, hpre_eq, htail_zero (k + 1) le_rfl,
      ← runSuffixSteps_diagRangeSteps, tailSteps, runSuffixSteps_append]; rfl
  have hk0 : hybridRecord specs finalSteps k init = runSuffixSteps tailSteps ψpre := by
    unfold hybridRecord runHybrid; rw [runHybridRange_split_at specs qD k k hk init]
    simp only [hk, Nat.lt_irrefl, ↓reduceIte, htail_zero k (Nat.le_succ k),
      ← runSuffixSteps_diagRangeSteps, tailSteps, runSuffixSteps_append]; rfl
  rw [hk1, hk0, ← hcnt]
  exact live_suffix_candidate_disturb_le ⟨k, hk⟩ (specs ⟨k, hk⟩).candFn hv.hp_nn
    (hv.htwo ⟨k, hk⟩) tailSteps htail_valid hv.hM (hv.hM_comm ⟨k, hk⟩) hψpre_norm

/-- Full telescoping bound across all `qD` record-insertion steps. -/
theorem abs_measProb_hybridRecord_le (hv : HybridValid specs finalSteps M p)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridRecord specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤
      ∑ k : Fin qD, (suffixFOSince specs finalSteps k.val : ℝ) * (4 * Real.sqrt (2 * p)) := by
  have h := abs_sub_telescope_le (fun k => measProb M (hybridRecord specs finalSteps k init))
    (fun k => (suffixFOSince specs finalSteps k : ℝ) * (4 * Real.sqrt (2 * p)))
    fun k hk => by rw [abs_sub_comm]; exact abs_measProb_hybridRecord_step_le hv k hk hinit
  have hsum_eq : ∑ k ∈ Finset.range qD,
      (suffixFOSince specs finalSteps k : ℝ) * (4 * Real.sqrt (2 * p)) =
      ∑ k : Fin qD, (suffixFOSince specs finalSteps k.val : ℝ) * (4 * Real.sqrt (2 * p)) :=
    (Fin.sum_univ_eq_sum_range
      (fun k => (suffixFOSince specs finalSteps k : ℝ) * (4 * Real.sqrt (2 * p))) qD).symm
  rwa [hsum_eq] at h

/-- Combined live extraction hybrid bound (`≤ 2 * √2 * qD * (1 + 2 * qFO) * √p`). -/
theorem abs_measProb_extract_hybrid_le {qFO : ℕ} (hv : HybridValid specs finalSteps M p)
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
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc _ = |(measProb M (hybridDiag specs finalSteps 0 init) -
              measProb M (hybridDiag specs finalSteps qD init)) +
            (measProb M (hybridRecord specs finalSteps 0 init) -
              measProb M (hybridRecord specs finalSteps qD init))| := by
            rw [hybridDiag_last_eq_hybridRecord_zero]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans <| by
          rw [Real.sqrt_mul (by norm_num)] at h1 hsum_le
          have h2' : |measProb M (hybridRecord specs finalSteps 0 init) -
              measProb M (hybridRecord specs finalSteps qD init)| ≤
              (qD : ℝ) * (qFO : ℝ) * (4 * (Real.sqrt 2 * Real.sqrt p)) := by
            rw [Real.sqrt_mul (by norm_num)] at h2; exact h2.trans hsum_le
          linarith [show (qD : ℝ) * (2 * (Real.sqrt 2 * Real.sqrt p)) +
            (qD : ℝ) * (qFO : ℝ) * (4 * (Real.sqrt 2 * Real.sqrt p)) =
            2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) * Real.sqrt p by ring]

/-- Spread specialization (`p = 2 ^ (-γ)`) of `abs_measProb_extract_hybrid_le`. -/
theorem abs_measProb_extract_hybrid_spread_le {qFO γ : ℕ}
    (hv : HybridValid specs finalSteps M ((2 : ℝ) ^ γ)⁻¹)
    (hqFO : ∀ k : Fin qD, suffixFOSince specs finalSteps k.val ≤ qFO)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤
      2 * Real.sqrt 2 * (qD : ℝ) * (1 + 2 * (qFO : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  simpa [Real.sqrt_inv] using abs_measProb_extract_hybrid_le hv hqFO hinit

end HybridTheorems

/-- Comparison showing the combined extraction bound is dominated by `gammaSpreadError`. -/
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
        _ ≤ 48 * (qD : ℝ) ^ 2 + 24 * (qD : ℝ) * (qFO : ℝ) := by nlinarith
        _ = 24 * (qD : ℝ) * ((qFO : ℝ) + 2 * (qD : ℝ)) := by ring
  nlinarith [mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹),
    show 0 ≤ 4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ by positivity]

end Xiphos.QROM
