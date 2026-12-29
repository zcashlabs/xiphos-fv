module

public import Xiphos.QROM.ImplicitHq
public import Xiphos.QROM.CompressedOracle
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Executable Sparse Database Representation for `D_FO`

Provides a computable association-list representation `SparseDB X m` for the compressed random
oracle database `DB X m := X → Option (BitVec m)` used in `Xiphos.QROM.ImplicitHq`, replacing the
non-computable `Classical.propDecidable` existential scan inside `implicitHqRecordedOracle` with
an executable `List.any` scan whose cost is bounded by the database support size.

## What is here

* `SparseDB`, `SparseDB.empty`, `SparseDB.lookup`, `SparseDB.set`, `SparseDB.NoDupKeys`, and
  `SparseDB.Represents` — executable sparse map with update, lookup, and invariant proofs
  (`noDupKeys_set`, `represents_set`, `length_set_le`, `length_eq_dbSize`).
* `sparseSupport` and `toSparseDB` — finite-set support bridge (`mem_sparseSupport_iff`,
  `sparseSupport_card_eq_dbSize`) connecting `DB X m` to finite, decidable quantification.
* `implicitHqRecordedOracleSparse` and `foMatchChecks` — computable drop-in replacement for
  `implicitHqRecordedOracle` (zero `Classical.propDecidable`, zero `Fintype T.Msg`) with exact
  equality `implicitHqRecordedOracleSparse_eq`, finite-support equivalence
  `implicitHqRecordedOracle_eq_sparseSupport`, and per-query scan bound `foMatchChecks_le_dbSize`.
* `ImplSupportSizeLe` — basis-state support-size invariant proving:
  - `implSupportSizeLe_mixedStateAtAux2_pure`: after `q_FO` calls to `compO m` interleaved with
    database-preserving unitaries, every basis state in the superposition satisfies
    `dbSize D ≤ A.qRO .H_FO` (and hence `|sparseSupport D| ≤ A.qRO .H_FO`).
  - `implSupportSizeLe_implG3StateRaw` and `implSupportSizeLe_implG2bStateRaw` /
    `implSupportSizeLe_implG2bStateBeforeRaw`: because each `.H_ss` step in `ImplicitHq` applies
    `decompPubOp` across `M` published-key coordinates, every basis state in the superposition of
    Game 2b and Game 3 satisfies `dbSize D ≤ A.qRO .H_FO + M * A.qRO .H_ss`.

## Why `H_FO` remains compressed in `ImplicitHq` / `ImplicitHqPoly`

In Game 3, `implicitHqRecordedOracle` inspects the Fourier-domain `some rBits` versus `none` tag
of `D_FO` to reject ciphertexts not matching a recorded query without holding `secretVec`. A static
`polyOraclePMF` sample fixes an output for every `msg : T.Msg` upfront and lacks that unqueried
`none` marker, so online recording stays on the compressed oracle `compO m` rather than switching
to `bitVecPolyOraclePMF`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security

/-! ## Local `Fintype` instances matching `ImplicitHq` -/

local instance instFintypeDecapQuerySDFO (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

local instance instFintypeU12OutcomeSDFO (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Executable sparse database `SparseDB` -/

/-- Computable association-list representation of a sparse compressed database `DB X m`, storing
only populated `(x, y)` pairs. -/
abbrev SparseDB (X : Type*) (m : ℕ) := List (X × BitVec m)

namespace SparseDB

variable {X : Type*} {m : ℕ}

/-- Empty sparse database with zero stored entries. -/
def empty : SparseDB X m := []

/-- Key-uniqueness invariant: no input `x : X` appears twice in `s`. -/
def NoDupKeys (s : SparseDB X m) : Prop := (s.map Prod.fst).Nodup

/-- Lookup the entry for `x` in `s`, returning `none` if absent. -/
def lookup [DecidableEq X] (s : SparseDB X m) (x : X) : Option (BitVec m) :=
  (s.find? fun p => decide (p.1 = x)).map Prod.snd

/-- Update key `x` in `s` to `d` (`none` deletes all entries for `x`; `some y` replaces them with
`(x, y)`). -/
def set [DecidableEq X] (s : SparseDB X m) (x : X) (d : Option (BitVec m)) : SparseDB X m :=
  let rest := s.filter fun p => decide (p.1 ≠ x)
  match d with
  | none => rest
  | some y => (x, y) :: rest

/-- Semantic agreement between a sparse list `s` and a total function database `d : DB X m`. -/
def Represents [DecidableEq X] (s : SparseDB X m) (d : DB X m) : Prop :=
  ∀ x, s.lookup x = d x

/-- `empty` satisfies `NoDupKeys`. -/
theorem noDupKeys_empty : NoDupKeys (empty (X := X) (m := m)) := List.nodup_nil

/-- Looking up any key in `empty` returns `none`. -/
@[simp] theorem lookup_empty [DecidableEq X] (x : X) :
    lookup (empty (X := X) (m := m)) x = none := rfl

/-- `empty` represents `emptyDB X m`. -/
theorem represents_empty [DecidableEq X] : Represents (empty (X := X) (m := m)) (emptyDB X m) :=
  fun _ => rfl

/-- Under `NoDupKeys`, `s.lookup x = some y` iff `(x, y) ∈ s`. -/
theorem lookup_eq_some_iff_mem [DecidableEq X] {s : SparseDB X m} (hnd : NoDupKeys s)
    (x : X) (y : BitVec m) :
    lookup s x = some y ↔ (x, y) ∈ s := by
  induction s with
  | nil => simp [lookup]
  | cons p ps ih =>
    unfold NoDupKeys at hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, htail⟩
    have ih' := ih htail
    unfold lookup
    by_cases hx : p.1 = x
    · simp only [List.find?_cons, hx, decide_true, Option.map_some, Option.some.injEq,
        List.mem_cons]
      constructor
      · intro hy; left; exact Prod.ext hx.symm hy.symm
      · rintro (heq | hmem)
        · exact (congrArg Prod.snd heq).symm
        · exact absurd (hx ▸ List.mem_map_of_mem (f := Prod.fst) hmem) hnotmem
    · simp only [List.find?_cons, hx, decide_false, List.mem_cons]
      constructor
      · intro h; exact Or.inr (ih'.mp h)
      · rintro (heq | hmem)
        · exact absurd (congrArg Prod.fst heq).symm hx
        · exact ih'.mpr hmem

/-- `set` preserves key uniqueness `NoDupKeys`. -/
theorem noDupKeys_set [DecidableEq X] {s : SparseDB X m} (hnd : NoDupKeys s)
    (x : X) (d : Option (BitVec m)) : NoDupKeys (set s x d) := by
  have hrest_nd : ((s.filter fun p => decide (p.1 ≠ x)).map Prod.fst).Nodup := by
    have hsub : ((s.filter fun p => decide (p.1 ≠ x)).map Prod.fst).Sublist (s.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact hsub.nodup hnd
  have hrest_not : x ∉ (s.filter fun p => decide (p.1 ≠ x)).map Prod.fst := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, hpx⟩
    have hne : p.1 ≠ x := by simpa using (List.mem_filter.mp hp).2
    exact hne hpx
  cases d with
  | none => exact hrest_nd
  | some y => exact List.nodup_cons.mpr ⟨hrest_not, hrest_nd⟩

/-- `set s x d` updates `lookup s` at coordinate `x` to `d`. -/
theorem lookup_set [DecidableEq X] (s : SparseDB X m) (x : X) (d : Option (BitVec m)) :
    lookup (set s x d) = Function.update (lookup s) x d := by
  funext x'
  have hfilter : ∀ l : SparseDB X m, x' ≠ x →
      lookup (l.filter fun p => decide (p.1 ≠ x)) x' = lookup l x' := by
    intro l hne
    induction l with
    | nil => rfl
    | cons p ps ih =>
      unfold lookup at ih ⊢
      rw [List.filter_cons]
      by_cases hpx : p.1 = x
      · have hne' : p.1 ≠ x' := fun h => hne (h.symm.trans hpx)
        simp only [hpx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.find?_cons]
        rw [show decide (x = x') = false from decide_eq_false (hpx ▸ hne')]
        exact ih
      · simp only [hpx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.find?_cons]
        by_cases hpx' : p.1 = x'
        · simp [hpx']
        · simp only [hpx', decide_false]
          exact ih
  have hnone : ∀ l : SparseDB X m, lookup (l.filter fun p => decide (p.1 ≠ x)) x = none := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
      unfold lookup at ih ⊢
      rw [List.filter_cons]
      by_cases hpx : p.1 = x
      · simp [hpx]
      · simp [hpx]
  by_cases h : x' = x
  · subst h
    rw [Function.update_self]
    cases d with
    | none => exact hnone s
    | some y => simp [set, lookup]
  · rw [Function.update_of_ne h]
    cases d with
    | none => exact hfilter s h
    | some y =>
      simp only [set, lookup, List.find?_cons, show decide (x = x') = false by simp [Ne.symm h]]
      exact hfilter s h

/-- `set` tracks `Function.update` across `Represents`. -/
theorem represents_set [DecidableEq X] {s : SparseDB X m} {d : DB X m}
    (hr : Represents s d) (x : X) (v : Option (BitVec m)) :
    Represents (set s x v) (Function.update d x v) := fun x' => by
  rw [lookup_set]
  by_cases h : x' = x
  · subst h; simp
  · simp [h, hr x']

/-- Updating one key grows `SparseDB.length` by at most `1`. -/
theorem length_set_le [DecidableEq X] (s : SparseDB X m) (x : X) (d : Option (BitVec m)) :
    (set s x d).length ≤ s.length + 1 := by
  have hfl : (s.filter fun p => decide (p.1 ≠ x)).length ≤ s.length := List.length_filter_le _ _
  cases d with
  | none => exact hfl.trans (Nat.le_succ _)
  | some y => simpa [set] using Nat.succ_le_succ hfl

end SparseDB

/-! ## Finite-support bridge `sparseSupport` -/

/-- Finite set of populated `(x, y)` entries in a compressed database `d : DB X m`. -/
def sparseSupport {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (d : DB X m) : Finset (X × BitVec m) :=
  Finset.univ.biUnion fun x =>
    match d x with
    | none => ∅
    | some y => {(x, y)}

/-- `(x, y) ∈ sparseSupport d` iff `d x = some y`. -/
@[simp] theorem mem_sparseSupport_iff {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (d : DB X m) (x : X) (y : BitVec m) :
    (x, y) ∈ sparseSupport d ↔ d x = some y := by
  unfold sparseSupport
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x', _, hx'⟩
    cases h : d x' with
    | none => simp [h] at hx'
    | some y' =>
      simp only [h, Finset.mem_singleton, Prod.mk.injEq] at hx'
      rcases hx' with ⟨rfl, rfl⟩
      exact h
  · intro h
    refine ⟨x, Finset.mem_univ x, ?_⟩
    simp [h]

/-- The cardinality of `sparseSupport d` equals `dbSize d`. -/
theorem sparseSupport_card_eq_dbSize {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (d : DB X m) : (sparseSupport d).card = dbSize d := by
  unfold dbSize
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    have h := (mem_sparseSupport_iff d x y).mp hxy
    simp [h]
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hx
    dsimp only at hx
    subst hx
    have e₁ := (mem_sparseSupport_iff d x₁ y₁).mp h₁
    have e₂ := (mem_sparseSupport_iff d x₁ y₂).mp h₂
    rw [e₁] at e₂
    exact Prod.ext rfl (Option.some.inj e₂)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
    exact ⟨(x, y), (mem_sparseSupport_iff d x y).mpr hy, rfl⟩

/-- Any duplicate-free sparse list representing `d` has length exactly `dbSize d`. -/
theorem SparseDB.length_eq_dbSize {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    {s : SparseDB X m} {d : DB X m} (hnd : s.NoDupKeys) (hr : s.Represents d) :
    s.length = dbSize d := by
  have hs_nd : s.Nodup := List.Nodup.of_map Prod.fst hnd
  have hfin : s.toFinset = sparseSupport d := by
    ext ⟨x, y⟩
    rw [List.mem_toFinset, mem_sparseSupport_iff, ← hr x]
    exact (SparseDB.lookup_eq_some_iff_mem hnd x y).symm
  rw [← sparseSupport_card_eq_dbSize d, ← hfin, List.toFinset_card_of_nodup hs_nd]

/-- Convert a finite-domain `DB X m` into a duplicate-free `SparseDB X m` (noncomputable due to
`Finset.toList`). -/
noncomputable def toSparseDB {X : Type*} [Fintype X] {m : ℕ} (d : DB X m) : SparseDB X m :=
  Finset.univ.toList.filterMap fun x => (d x).map (x, ·)

/-- `toSparseDB d` has no duplicate keys. -/
theorem toSparseDB_noDupKeys {X : Type*} [Fintype X] {m : ℕ} (d : DB X m) :
    (toSparseDB d).NoDupKeys := by
  unfold SparseDB.NoDupKeys toSparseDB
  have hsub : (((Finset.univ : Finset X).toList.filterMap fun x => (d x).map (x, ·)).map Prod.fst).Sublist
      (Finset.univ : Finset X).toList := by
    generalize (Finset.univ : Finset X).toList = l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filterMap_cons]
      cases d x with
      | none => exact ih.trans (List.sublist_cons_self x xs)
      | some y => simpa using ih.cons_cons x
  exact hsub.nodup (Finset.nodup_toList _)

/-- `toSparseDB d` represents `d`. -/
theorem toSparseDB_represents {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} (d : DB X m) :
    (toSparseDB d).Represents d := fun x => by
  have hnd := toSparseDB_noDupKeys d
  cases h : d x with
  | none =>
    cases hl : (toSparseDB d).lookup x with
    | none => rfl
    | some y =>
      have hmem := (SparseDB.lookup_eq_some_iff_mem hnd x y).mp hl
      rcases List.mem_filterMap.mp hmem with ⟨x', _, hx'⟩
      cases hx : d x' with
      | none => simp [hx] at hx'
      | some y' =>
        simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        rcases hx' with ⟨rfl, _⟩
        rw [h] at hx; cases hx
  | some y =>
    refine (SparseDB.lookup_eq_some_iff_mem hnd x y).mpr ?_
    exact List.mem_filterMap.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), by simp [h]⟩

/-- `(toSparseDB d).length = dbSize d`. -/
theorem toSparseDB_length_eq_dbSize {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (d : DB X m) : (toSparseDB d).length = dbSize d :=
  SparseDB.length_eq_dbSize (toSparseDB_noDupKeys d) (toSparseDB_represents d)

/-! ## Computable sparse recorded oracle and lookup-cost bound -/

section SparseOracle

variable {T : XiphosTypes} {M m : ℕ}

/-- Computable sparse-database version of `implicitHqRecordedOracle`. Scans only the recorded
entries `sFO : SparseDB (T.Msg × T.PkHash) m` via `List.any` with zero `Classical.propDecidable`
and zero `Fintype T.Msg` dependency. -/
def implicitHqRecordedOracleSparse (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (sFO : SparseDB (T.Msg × T.PkHash) m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.PkHash := T.decEqPkHash
  if q.ctX = qStar.ctX then .botStage1
  else
    let ssX := cfg.codec.toSharedSecretEquiv (hQ q.ctX)
    let kEnc := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => .botStage1
      | some j =>
        let pkhJ := cfg.codec.toPkHashEquiv (hPk (pubKeys j))
        let pkJ := pubKeys j
        if sFO.any fun entry =>
            decide (entry.1.2 = pkhJ ∧
              cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv entry.2) pkJ entry.1.1 = q.ctX) then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- **Exact equivalence of sparse and functional recorded oracles.** Whenever `sFO` has no
duplicate keys and represents `dFO`, `implicitHqRecordedOracleSparse` agrees identically with
`implicitHqRecordedOracle`. -/
theorem implicitHqRecordedOracleSparse_eq (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    {sFO : SparseDB (T.Msg × T.PkHash) m} {dFO : DB (T.Msg × T.PkHash) m}
    (hnd : sFO.NoDupKeys) (hr : sFO.Represents dFO) (q : DecapQuery T) :
    implicitHqRecordedOracleSparse cfg pubKeys qStar hQ hPk hKdf sFO q =
      implicitHqRecordedOracle cfg pubKeys qStar hQ hPk hKdf dFO q := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold implicitHqRecordedOracleSparse implicitHqRecordedOracle
  by_cases hct : q.ctX = qStar.ctX
  · simp [hct]
  · simp only [hct, ↓reduceIte]
    cases cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, cfg.codec.toSharedSecretEquiv (hQ q.ctX))))
        q.aeadCt with
    | none => rfl
    | some pt =>
      dsimp only
      cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => rfl
      | some j =>
        dsimp only
        set pkhJ := cfg.codec.toPkHashEquiv (hPk (pubKeys j))
        set pkJ := pubKeys j
        have hiff : (sFO.any fun entry =>
              decide (entry.1.2 = pkhJ ∧
                cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv entry.2) pkJ entry.1.1 = q.ctX)) = true ↔
            ∃ (msg : T.Msg) (rBits : BitVec m),
              dFO (msg, pkhJ) = some rBits ∧
              cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) pkJ msg = q.ctX := by
          rw [List.any_eq_true]
          constructor
          · rintro ⟨⟨⟨msg, pkh⟩, rBits⟩, hmem, hdec⟩
            simp only [decide_eq_true_eq] at hdec
            rcases hdec with ⟨rfl, henc⟩
            exact ⟨msg, rBits, (hr (msg, pkhJ)).symm.trans
              ((SparseDB.lookup_eq_some_iff_mem hnd (msg, pkhJ) rBits).mpr hmem), henc⟩
          · rintro ⟨msg, rBits, hd, henc⟩
            have hmem := (SparseDB.lookup_eq_some_iff_mem hnd (msg, pkhJ) rBits).mp
              ((hr (msg, pkhJ)).trans hd)
            exact ⟨((msg, pkhJ), rBits), hmem, decide_eq_true ⟨rfl, henc⟩⟩
        by_cases h : ∃ (msg : T.Msg) (rBits : BitVec m),
            dFO (msg, pkhJ) = some rBits ∧
            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) pkJ msg = q.ctX
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; rfl
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- **Decidable finite-support equivalence.** Rewrites `implicitHqRecordedOracle`'s existential
search over `T.Msg` into a bounded quantifier over `sparseSupport dFO` (using
`Finset.decidableExistsFinset` rather than `Classical.propDecidable`). -/
theorem implicitHqRecordedOracle_eq_sparseSupport
    [Fintype T.Msg] [Fintype T.PkHash]
    (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (dFO : DB (T.Msg × T.PkHash) m) (q : DecapQuery T) :
    letI : DecidableEq T.Ct := T.decEqCt
    letI : DecidableEq T.Msg := T.decEqMsg
    letI : DecidableEq T.PkHash := T.decEqPkHash
    implicitHqRecordedOracle cfg pubKeys qStar hQ hPk hKdf dFO q =
      if q.ctX = qStar.ctX then .botStage1
      else
        let ssX := cfg.codec.toSharedSecretEquiv (hQ q.ctX)
        let kEnc := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
        match cfg.alg.aeadDecrypt kEnc q.aeadCt with
        | none => .botStage1
        | some pt =>
          match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
          | none => .botStage1
          | some j =>
            let pkhJ := cfg.codec.toPkHashEquiv (hPk (pubKeys j))
            if ∃ entry ∈ sparseSupport dFO,
                entry.1.2 = pkhJ ∧
                cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv entry.2) (pubKeys j) entry.1.1 = q.ctX then
              match cfg.alg.checkNote cfg.ivkC q.epk pt with
              | none => .botStage2
              | some n => .note n
            else .botStage1 := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold implicitHqRecordedOracle
  by_cases hct : q.ctX = qStar.ctX
  · simp [hct]
  · simp only [hct, ↓reduceIte]
    cases cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, cfg.codec.toSharedSecretEquiv (hQ q.ctX))))
        q.aeadCt with
    | none => rfl
    | some pt =>
      dsimp only
      cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => rfl
      | some j =>
        dsimp only
        set pkhJ := cfg.codec.toPkHashEquiv (hPk (pubKeys j))
        have hiff : (∃ (msg : T.Msg) (rBits : BitVec m),
              dFO (msg, pkhJ) = some rBits ∧
              cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) msg = q.ctX) ↔
            ∃ entry ∈ sparseSupport dFO,
              entry.1.2 = pkhJ ∧
              cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv entry.2) (pubKeys j) entry.1.1 = q.ctX := by
          constructor
          · rintro ⟨msg, rBits, hd, henc⟩
            exact ⟨((msg, pkhJ), rBits), (mem_sparseSupport_iff dFO (msg, pkhJ) rBits).mpr hd,
              rfl, henc⟩
          · rintro ⟨⟨⟨msg, pkh⟩, rBits⟩, hmem, rfl, henc⟩
            exact ⟨msg, rBits, (mem_sparseSupport_iff dFO (msg, pkhJ) rBits).mp hmem, henc⟩
        by_cases h : ∃ entry ∈ sparseSupport dFO,
            entry.1.2 = pkhJ ∧
            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv entry.2) (pubKeys j) entry.1.1 = q.ctX
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; rfl
        · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Number of entry predicate checks performed by the short-circuit `List.any` scan in
`implicitHqRecordedOracleSparse` for candidate index `j` and ciphertext `ctX`. -/
def foMatchChecks (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (ctX : T.Ct) (j : Fin M) :
    SparseDB (T.Msg × T.PkHash) m → ℕ
  | [] => 0
  | entry :: rest =>
    letI : DecidableEq T.Ct := T.decEqCt
    letI : DecidableEq T.PkHash := T.decEqPkHash
    let pkhJ := cfg.codec.toPkHashEquiv (hPk (pubKeys j))
    if decide (entry.1.2 = pkhJ ∧
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv entry.2) (pubKeys j) entry.1.1 = ctX) then 1
    else 1 + foMatchChecks cfg pubKeys hPk ctX j rest

/-- `foMatchChecks` inspects at most `sFO.length` entries. -/
theorem foMatchChecks_le_length (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (ctX : T.Ct) (j : Fin M)
    (sFO : SparseDB (T.Msg × T.PkHash) m) :
    foMatchChecks cfg pubKeys hPk ctX j sFO ≤ sFO.length := by
  induction sFO with
  | nil => simp [foMatchChecks]
  | cons entry rest ih =>
    unfold foMatchChecks
    dsimp only
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- For any duplicate-free sparse representation of `dFO`, `foMatchChecks` is at most `dbSize dFO`. -/
theorem foMatchChecks_le_dbSize [Fintype T.Msg] [Fintype T.PkHash]
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (ctX : T.Ct) (j : Fin M)
    {sFO : SparseDB (T.Msg × T.PkHash) m} {dFO : DB (T.Msg × T.PkHash) m}
    (hnd : sFO.NoDupKeys) (hr : sFO.Represents dFO) :
    foMatchChecks cfg pubKeys hPk ctX j sFO ≤ dbSize dFO :=
  (foMatchChecks_le_length cfg pubKeys hPk ctX j sFO).trans_eq (SparseDB.length_eq_dbSize hnd hr)

end SparseOracle

/-! ## Quantum-state support-size bounds on `D_FO` -/

section QuantumSupportSize

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Every basis state in the support of `ψ` carries a compressed database `D_FO` with at most
`k` populated entries (`dbSize D_FO ≤ k`). -/
def ImplSupportSizeLe (k : ℕ) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) : Prop :=
  ∀ t : ImplBasis T m qD W, ψ t ≠ 0 → dbSize t.2.2.2 ≤ k

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  [Fintype W] [DecidableEq W] in
/-- Monotonicity of `ImplSupportSizeLe` in `k`. -/
theorem ImplSupportSizeLe.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (h : ImplSupportSizeLe k₁ ψ) :
    ImplSupportSizeLe k₂ ψ :=
  fun t ht => (h t ht).trans hk

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  [Fintype W] [DecidableEq W] in
/-- Any `involUnitary` that leaves the `D_FO` register unchanged preserves `ImplSupportSizeLe`. -/
private theorem implSupportSizeLe_invol_db_id {k : ℕ}
    (σ : ImplBasis T m qD W → ImplBasis T m qD W)
    (hdb : ∀ t, (σ t).2.2.2 = t.2.2.2)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : ImplSupportSizeLe k ψ) :
    ImplSupportSizeLe k (involUnitary σ ψ) := fun t ht => by
  rw [involUnitary_apply] at ht
  simpa only [hdb t] using hψ (σ t) ht

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  [Fintype W] [DecidableEq W] in
/-- `liftAdvOp` acts only on the adversary register and preserves `ImplSupportSizeLe`. -/
private theorem implSupportSizeLe_liftAdvOp {k : ℕ}
    (U : QState (xiphosQDom T .H_FO × BitVec m ×
      MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
        (DecapQuery T) (U12Outcome T.Note) qD) →ₗ[ℂ]
      QState (xiphosQDom T .H_FO × BitVec m ×
        MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
          (DecapQuery T) (U12Outcome T.Note) qD))
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : ImplSupportSizeLe k ψ) :
    ImplSupportSizeLe k (liftAdvOp (m := m) U ψ) := by
  intro ⟨a, b, z, D⟩ hne
  by_contra hgt
  refine hne ?_
  have hzero : ∀ p : xiphosQDom T .H_FO × BitVec m ×
      MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD,
      ψ (p.1, p.2.1, p.2.2, D) = 0 := fun p => by
    by_contra hz
    exact hgt (hψ (p.1, p.2.1, p.2.2, D) hz)
  have hvec : (WithLp.toLp 2 fun p : xiphosQDom T .H_FO × BitVec m ×
      MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD =>
      ψ (p.1, p.2.1, p.2.2, D)) = 0 := by ext p; exact hzero p
  change (U (WithLp.toLp 2 fun p => ψ (p.1, p.2.1, p.2.2, D))) (a, b, z) = 0
  rw [hvec, map_zero]; rfl

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `mixedInitState` initializes `D_FO = emptyDB`, so its support size is `0`. -/
theorem implSupportSizeLe_mixedInitState (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash) :
    ImplSupportSizeLe 0 (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) := by
  intro ⟨a, b, z, D⟩ hne
  by_cases hD : D = emptyDB (T.Msg × T.PkHash) m
  · subst hD; simp
  · exfalso; refine hne ?_
    simp [mixedInitState, tensorDB_apply, QState.basis, EuclideanSpace.single, Ne.symm hD]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  [Fintype W] [DecidableEq W] in
/-- One call to the compressed random oracle `compO m` increases `dbSize D_FO` by at most `1`. -/
theorem implSupportSizeLe_compO {k : ℕ}
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : ImplSupportSizeLe k ψ) :
    ImplSupportSizeLe (k + 1) (compO m ψ) := by
  intro ⟨x, y, z, D⟩ hne
  by_contra hgt
  refine hne ?_
  have hzero : ∀ p : BitVec m × Option (BitVec m),
      ψ (x, p.1, z, Function.update D x p.2) = 0 := by
    intro ⟨y', d'⟩
    by_contra hz
    have hle1 : dbSize (Function.update D x d') ≤ k := hψ _ hz
    have hD_eq : D = Function.update (Function.update D x d') x (D x) := by
      funext x'; by_cases h : x' = x <;> simp [h]
    have hle2 : dbSize D ≤ dbSize (Function.update D x d') + 1 := by
      have h := dbSize_update_le (Function.update D x d') x (D x)
      rwa [← hD_eq] at h
    exact hgt (hle2.trans (Nat.add_le_add_right hle1 1))
  have hvec : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 := by ext p; exact hzero p
  change (compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2))) (y, D x) = 0
  rw [hvec, map_zero]; rfl

/-- Applying `decompAtDBOpt m coord?` can only populate coordinates in the image of `coord?`. -/
private theorem decompAtDBOpt_support_subset
    {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (coord? : A → Option X) (S : A → Finset X)
    (hS : ∀ a x, coord? a = some x → x ∈ S a)
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m)
    (hne : decompAtDBOpt m coord? ψ (a, D) ≠ 0) :
    ∃ D₀ : DB X m, ψ (a, D₀) ≠ 0 ∧
      ∀ x : X, (D x).isSome → (D₀ x).isSome ∨ x ∈ S a := by
  cases hc : coord? a with
  | none =>
    refine ⟨D, ?_, fun x hx => Or.inl hx⟩
    change (match coord? a with | none => ψ (a, D) | some _ => _) ≠ 0 at hne
    rwa [hc] at hne
  | some x₀ =>
    change (match coord? a with
      | none => _
      | some x =>
        ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' * ψ (a, Function.update D x d')) ≠ 0 at hne
    rw [hc] at hne
    obtain ⟨d', _, hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨Function.update D x₀ d', right_ne_zero_of_mul hd', fun x hx => ?_⟩
    by_cases hxx : x = x₀
    · exact Or.inr (hxx ▸ hS a x₀ hc)
    · exact Or.inl (by simpa [Function.update_of_ne hxx] using hx)

/-- `decompOptList` only populates coordinates contained in the union `S a`. -/
private theorem decompOptList_support_subset
    {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (S : A → Finset X) :
    ∀ (cs : List (A → Option X)),
      (∀ c ∈ cs, ∀ a x, c a = some x → x ∈ S a) →
      ∀ (ψ : QState (A × DB X m)) (a : A) (D : DB X m),
        decompOptList m cs ψ (a, D) ≠ 0 →
        ∃ D₀ : DB X m, ψ (a, D₀) ≠ 0 ∧
          ∀ x : X, (D x).isSome → (D₀ x).isSome ∨ x ∈ S a
  | [], _, ψ, a, D, hne => ⟨D, hne, fun _ hx => Or.inl hx⟩
  | c :: cs, hcs, ψ, a, D, hne => by
    have hmem_c : ∀ a x, c a = some x → x ∈ S a := hcs c List.mem_cons_self
    have hmem_cs : ∀ c' ∈ cs, ∀ a x, c' a = some x → x ∈ S a :=
      fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    obtain ⟨D₁, hD₁, hsub₁⟩ :=
      decompAtDBOpt_support_subset c S hmem_c (decompOptList m cs ψ) a D hne
    obtain ⟨D₀, hD₀, hsub₀⟩ :=
      decompOptList_support_subset S cs hmem_cs ψ a D₁ hD₁
    exact ⟨D₀, hD₀, fun x hx => (hsub₁ x hx).elim (hsub₀ x) Or.inr⟩

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  [DecidableEq W] in
/-- One `implCompHssStepOpt` call touches at most the `M` published-key coordinates for the active
`.H_ss` message, so it increases `dbSize D_FO` by at most `M` (even though `decompPubOp` is applied
both before and after `stdHssXorOpOpt`). -/
theorem implSupportSizeLe_implCompHssStepOpt
    (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    {k : ℕ} {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : ImplSupportSizeLe k ψ) :
    ImplSupportSizeLe (k + M)
      (implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ) := by
  let S (p : ImplPref T m qD W) : Finset (T.Msg × T.PkHash) :=
    Finset.univ.image fun j : Fin M =>
      ((p.2.2.1.1 .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))
  have hS_card : ∀ p, (S p).card ≤ M := fun p =>
    Finset.card_image_le.trans (by simp)
  have hcs : ∀ c ∈ pubCoordList cfg pubKeys hPk skipStar?,
      ∀ p x, c p = some x → x ∈ S p := by
    intro c hc p x hx
    rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
    dsimp only [pubCoordFn] at hx
    split_ifs at hx with heq
    cases hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hdp_sub : ∀ (φ : ISt (T := T) (m := m) (qD := qD) (W := W)) (a b z D),
      decompPubOp cfg pubKeys hPk skipStar? φ (a, b, z, D) ≠ 0 →
      ∃ D₀ : DB (T.Msg × T.PkHash) m, φ (a, b, z, D₀) ≠ 0 ∧
        ∀ x, (D x).isSome → (D₀ x).isSome ∨ x ∈ S (a, b, z) :=
    fun φ a b z D hne =>
      decompOptList_support_subset S (pubCoordList cfg pubKeys hPk skipStar?) hcs
        (WithLp.toLp 2 fun q => φ (q.1.1, q.1.2.1, q.1.2.2, q.2)) (a, b, z) D hne
  intro ⟨a, b, z, D⟩ hne
  obtain ⟨D₂, hD₂, hsub₂⟩ := hdp_sub _ a b z D hne
  have hD₁ : decompPubOp cfg pubKeys hPk skipStar? ψ
      (a, b, ((Function.update z.1.1 .H_ss
        ((z.1.1 .H_ss).1, (z.1.1 .H_ss).2 ^^^ ssFn D₂ (z.1.1 .H_ss).1), z.1.2), z.2), D₂) ≠ 0 := by
    simpa [stdHssXorOpOpt, involUnitary_apply] using hD₂
  let z' := ((Function.update z.1.1 .H_ss
    ((z.1.1 .H_ss).1, (z.1.1 .H_ss).2 ^^^ ssFn D₂ (z.1.1 .H_ss).1), z.1.2), z.2)
  obtain ⟨D₀, hD₀, hsub₀⟩ := hdp_sub ψ a b z' D₂ hD₁
  have hS_eq : S (a, b, z') = S (a, b, z) := by
    dsimp only [S, z']; simp [Function.update_self]
  have hdb_sub : (Finset.univ.filter fun x => (D x).isSome) ⊆
      (Finset.univ.filter fun x => (D₀ x).isSome) ∪ S (a, b, z) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hsub₂ x hx with h2 | hS2
    · rcases hsub₀ x h2 with h0 | hS0
      · exact Finset.mem_union_left _ (by simp [h0])
      · exact Finset.mem_union_right _ (hS_eq ▸ hS0)
    · exact Finset.mem_union_right _ hS2
  calc dbSize D
      ≤ ((Finset.univ.filter fun x => (D₀ x).isSome) ∪ S (a, b, z)).card :=
        Finset.card_le_card hdb_sub
    _ ≤ dbSize D₀ + (S (a, b, z)).card := Finset.card_union_le _ _
    _ ≤ k + M := Nat.add_le_add (hψ _ hD₀) (hS_card (a, b, z))

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `implRecUnitary` modifies only the classical decap record `rc`, preserving `ImplSupportSizeLe`. -/
theorem implSupportSizeLe_implRecUnitary (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) (r : Fin qD)
    {k : ℕ} {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : ImplSupportSizeLe k ψ) :
    ImplSupportSizeLe k (implRecUnitary A pv resp r ψ) :=
  implSupportSizeLe_invol_db_id _ (fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl) hψ

/-- Rewrites a schedule degree-bump sum with `dStep` for `.H_FO` and `.H_ss`. -/
private theorem sum_dStep_fo_ss (sched : Fin (qD + 1) → List XiphosOracleId) (dSs : ℕ) :
    (∑ b : Fin (qD + 1), ((sched b).map fun j =>
      if j = .H_FO then 1 else if j = .H_ss then dSs else 0).sum) =
    totalQueryCount sched .H_FO + dSs * totalQueryCount sched .H_ss := by
  have hlist : ∀ (L : List XiphosOracleId),
      (L.map fun j => if j = .H_FO then 1 else if j = .H_ss then dSs else 0).sum =
        L.count .H_FO + dSs * L.count .H_ss := fun L => by
    induction L with
    | nil => simp
    | cons j rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      cases j <;> simp <;> ring
  simp_rw [hlist, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Generic `ImplSupportSizeLe` propagation through `mixedBlockOpAux2`. -/
private theorem implSupportSizeLe_mixedBlockOpAux2
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)) (dSs : ℕ)
    (hfo : ∀ k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe (k + 1) (foOp ψ))
    (hhss : ∀ k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe (k + dSs) (hssOp ψ))
    (r : Fin (qD + 1)) :
    let dStep : XiphosOracleId → ℕ := fun j => if j = .H_FO then 1 else if j = .H_ss then dSs else 0
    ∀ (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length) (k : ℕ)
      (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      ImplSupportSizeLe k ψ →
      ImplSupportSizeLe (k + ((((A.toInteractiveQAlg pv).sched r).take n).map dStep).sum)
        (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn ψ)
  | 0, _, k, ψ, hψ => by
    simpa [mixedBlockOpAux2] using implSupportSizeLe_liftAdvOp _ hψ
  | n + 1, hn, k, ψ, hψ => by
    let dStep : XiphosOracleId → ℕ := fun j => if j = .H_FO then 1 else if j = .H_ss then dSs else 0
    have hn' : n ≤ ((A.toInteractiveQAlg pv).sched r).length := Nat.le_of_succ_le hn
    have ih := implSupportSizeLe_mixedBlockOpAux2 A pv xStar H_rest foOp hssOp dSs hfo hhss r n hn' k ψ hψ
    have htake : ((A.toInteractiveQAlg pv).sched r).take (n + 1) =
        ((A.toInteractiveQAlg pv).sched r).take n ++ [((A.toInteractiveQAlg pv).sched r)[n]] :=
      List.take_succ_eq_append_getElem hn
    have hsum : ((((A.toInteractiveQAlg pv).sched r).take (n + 1)).map dStep).sum =
        ((((A.toInteractiveQAlg pv).sched r).take n).map dStep).sum +
          dStep ((A.toInteractiveQAlg pv).sched r)[n] := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hsum, ← Nat.add_assoc]
    refine implSupportSizeLe_liftAdvOp _ ?_
    unfold mixedOracleStep2
    by_cases h1 : ((A.toInteractiveQAlg pv).sched r)[n] = .H_FO
    · simp only [dStep, h1, ↓reduceIte, ↓reduceDIte, LinearMap.comp_apply]
      exact implSupportSizeLe_liftAdvOp _ (hfo _ _ (implSupportSizeLe_liftAdvOp _ ih))
    · by_cases h2 : ((A.toInteractiveQAlg pv).sched r)[n] = .H_ss
      · simp only [dStep, h2, ↓reduceIte, ↓reduceDIte, reduceCtorEq, LinearMap.comp_apply]
        exact hhss _ _ ih
      · simp only [dStep, h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_zero, LinearMap.comp_apply]
        exact implSupportSizeLe_liftAdvOp _ ih

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Generic `ImplSupportSizeLe` propagation through `mixedStateAtAux2`. -/
theorem implSupportSizeLe_mixedStateAtAux2
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W)) (dSs : ℕ)
    (hinit : ImplSupportSizeLe 0 init)
    (hfo : ∀ k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe (k + 1) (foOp ψ))
    (hhss : ∀ k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe (k + dSs) (hssOp ψ))
    (hrec : ∀ r k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe k (recOp r ψ)) :
    let dStep : XiphosOracleId → ℕ := fun j => if j = .H_FO then 1 else if j = .H_ss then dSs else 0
    ∀ (r : ℕ) (hr : r ≤ qD),
      ImplSupportSizeLe
        (∑ b ∈ Finset.univ.filter (fun b : Fin (qD + 1) => b.val ≤ r),
          (((A.toInteractiveQAlg pv).sched b).map dStep).sum)
        (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init r hr)
  | 0, _ => by
    let dStep : XiphosOracleId → ℕ := fun j => if j = .H_FO then 1 else if j = .H_ss then dSs else 0
    have hf : (Finset.univ.filter fun b : Fin (qD + 1) => b.val ≤ 0) =
        {⟨0, Nat.zero_lt_succ qD⟩} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hdeg : (∑ b ∈ Finset.univ.filter (fun b : Fin (qD + 1) => b.val ≤ 0),
        (((A.toInteractiveQAlg pv).sched b).map dStep).sum) =
        0 + (((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).map dStep).sum := by
      rw [hf, Finset.sum_singleton, zero_add]
    rw [hdeg]
    simpa only [List.take_length, mixedStateAtAux2] using
      implSupportSizeLe_mixedBlockOpAux2 A pv xStar H_rest foOp hssOp dSs hfo hhss
        ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) 0 init hinit
  | r + 1, hr => by
    let dStep : XiphosOracleId → ℕ := fun j => if j = .H_FO then 1 else if j = .H_ss then dSs else 0
    have ih := implSupportSizeLe_mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init dSs
      hinit hfo hhss hrec r (Nat.le_of_succ_le hr)
    have hrec_st := hrec ⟨r, hr⟩ _ _ ih
    have hb := implSupportSizeLe_mixedBlockOpAux2 A pv xStar H_rest foOp hssOp dSs hfo hhss
      ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _ _ hrec_st
    have hset : (Finset.univ.filter fun b : Fin (qD + 1) => b.val ≤ r + 1) =
        insert ⟨r + 1, Nat.lt_succ_of_le hr⟩ (Finset.univ.filter fun b : Fin (qD + 1) => b.val ≤ r) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hdeg : (∑ b ∈ Finset.univ.filter (fun b : Fin (qD + 1) => b.val ≤ r + 1),
        (((A.toInteractiveQAlg pv).sched b).map dStep).sum) =
        (∑ b ∈ Finset.univ.filter (fun b : Fin (qD + 1) => b.val ≤ r),
          (((A.toInteractiveQAlg pv).sched b).map dStep).sum) +
          (((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).map dStep).sum := by
      rw [hset, Finset.sum_insert (by simp), add_comm]
    rw [hdeg]
    simpa only [List.take_length, mixedStateAtAux2] using hb

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Pure compressed-oracle support bound (`≤ q_FO`).** Starting from `emptyDB`, after `q_FO`
calls to `compO m` interleaved with arbitrary database-preserving `.H_ss` and decryption operators,
every basis state in the superposition satisfies `dbSize D_FO ≤ A.qRO .H_FO`. -/
theorem implSupportSizeLe_mixedStateAtAux2_pure
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (hhss : ∀ k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe k (hssOp ψ))
    (hrec : ∀ r k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe k (recOp r ψ)) :
    ImplSupportSizeLe (A.qRO .H_FO)
      (mixedStateAtAux2 A pv xStar H_rest (compO m) hssOp recOp
        (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) qD (le_refl qD)) := by
  have h := implSupportSizeLe_mixedStateAtAux2 A pv xStar H_rest (compO m) hssOp recOp
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) 0
    (implSupportSizeLe_mixedInitState A pv xStar)
    (fun _ _ hψ => implSupportSizeLe_compO hψ)
    (fun k ψ hψ => by simpa only [Nat.add_zero] using hhss k ψ hψ)
    hrec qD (le_refl qD)
  have hfilt : (Finset.univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = Finset.univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, sum_dStep_fo_ss, zero_mul, add_zero] at h
  exact h

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Game 3 sparse `D_FO` support-size bound (`≤ q_FO + M * q_ss`).** Every basis state with
nonzero amplitude in `implG3StateRaw` satisfies `dbSize D_FO ≤ A.qRO .H_FO + M * A.qRO .H_ss`. -/
theorem implSupportSizeLe_implG3StateRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) :
    ImplSupportSizeLe (A.qRO .H_FO + M * A.qRO .H_ss)
      (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  have h := implSupportSizeLe_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (compO m)
    (implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf))
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)) M
    (implSupportSizeLe_mixedInitState A pv (dummyAnchor cfg))
    (fun _ _ hψ => implSupportSizeLe_compO hψ)
    (fun _ _ hψ => implSupportSizeLe_implCompHssStepOpt _ _ _ _ _ hψ)
    (fun r _ _ hψ => implSupportSizeLe_implRecUnitary _ _ _ r hψ) qD (le_refl qD)
  have hfilt : (Finset.univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = Finset.univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, sum_dStep_fo_ss] at h
  exact h

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.CtHash] in
/-- **Game 2b prefix sparse `D_FO` support-size bound (`≤ q_FO + M * q_ss`).** Every basis state
with nonzero amplitude in `implG2bStateBeforeRaw` satisfies
`dbSize D_FO ≤ A.qRO .H_FO + M * A.qRO .H_ss`. -/
theorem implSupportSizeLe_implG2bStateBeforeRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) (pos : Fin (qD + 1) × ℕ) :
    ImplSupportSizeLe (A.qRO .H_FO + M * A.qRO .H_ss)
      (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let dStep : XiphosOracleId → ℕ := fun j => if j = .H_FO then 1 else if j = .H_ss then M else 0
  let foOp : IOp (T := T) (m := m) (qD := qD) (W := W) := compO m
  let hssOp : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg)
  let init : ISt (T := T) (m := m) (qD := qD) (W := W) :=
    mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)
  have hpref : ImplSupportSizeLe
      (∑ b' ∈ Finset.univ.filter (fun b' : Fin (qD + 1) => b'.val ≤ pos.1.val),
        (((A.toInteractiveQAlg pv).sched b').map dStep).sum)
      (mixedStateBeforePos A pv (dummyAnchor cfg)
        (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp recOp init pos) := by
    unfold mixedStateBeforePos
    rcases pos with ⟨⟨pv1, hlt1⟩, pv2⟩
    have hprev : ImplSupportSizeLe
        (match pv1, hlt1 with
          | 0, _ => 0
          | k + 1, _ => ∑ b' ∈ Finset.univ.filter (fun b' : Fin (qD + 1) => b'.val ≤ k),
              (((A.toInteractiveQAlg pv).sched b').map dStep).sum)
        (match pv1, hlt1 with
          | 0, _ => init
          | k + 1, hlt' => recOp ⟨k, by omega⟩
              (mixedStateAtAux2 A pv (dummyAnchor cfg)
                (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp recOp init k (by omega))) := by
      cases pv1 with
      | zero => exact implSupportSizeLe_mixedInitState A pv (dummyAnchor cfg)
      | succ k =>
        exact implSupportSizeLe_implRecUnitary A pv _ ⟨k, by omega⟩
          (implSupportSizeLe_mixedStateAtAux2 A pv (dummyAnchor cfg)
            (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp recOp init M
            (implSupportSizeLe_mixedInitState A pv (dummyAnchor cfg))
            (fun _ _ hψ => implSupportSizeLe_compO hψ)
            (fun _ _ hψ => implSupportSizeLe_implCompHssStepOpt _ _ _ _ _ hψ)
            (fun r _ _ hψ => implSupportSizeLe_implRecUnitary _ _ _ r hψ) k (by omega))
    have htake_le : ∀ n : ℕ,
        ((((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).take n).map dStep).sum ≤
          (((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).map dStep).sum := fun n => by
      have hsub : (((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).take n).Sublist
          ((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩) := List.take_sublist _ _
      exact (hsub.map dStep).sum_le_sum fun _ _ => Nat.zero_le _
    dsimp only
    let prevDeg := match pv1, hlt1 with
      | 0, _ => 0
      | k + 1, _ => ∑ b' ∈ Finset.univ.filter (fun b' : Fin (qD + 1) => b'.val ≤ k),
          (((A.toInteractiveQAlg pv).sched b').map dStep).sum
    let ψprev := match pv1, hlt1 with
      | 0, _ => init
      | k + 1, hlt' => recOp ⟨k, by omega⟩
          (mixedStateAtAux2 A pv (dummyAnchor cfg)
            (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp recOp init k (by omega))
    have hprev' : ImplSupportSizeLe prevDeg ψprev := hprev
    have hsum_eq' : prevDeg + (((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).map dStep).sum =
        ∑ b' ∈ Finset.univ.filter (fun b' : Fin (qD + 1) => b'.val ≤ pv1),
          (((A.toInteractiveQAlg pv).sched b').map dStep).sum := by
      dsimp only [prevDeg]
      cases pv1 with
      | zero =>
        have hf : (Finset.univ.filter fun b' : Fin (qD + 1) => b'.val ≤ 0) =
            {⟨0, hlt1⟩} := by
          ext b'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hf, Finset.sum_singleton, zero_add]
      | succ k =>
        have hset : (Finset.univ.filter fun b' : Fin (qD + 1) => b'.val ≤ k + 1) =
            insert ⟨k + 1, hlt1⟩ (Finset.univ.filter fun b' : Fin (qD + 1) => b'.val ≤ k) := by
          ext b'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hset, Finset.sum_insert (by simp), add_comm]
    by_cases hn : pv2 < ((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).length
    · rw [dite_eq_left hn]
      have hb := implSupportSizeLe_mixedBlockOpAux2 A pv (dummyAnchor cfg)
        (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp M
        (fun _ _ hψ => implSupportSizeLe_compO hψ)
        (fun _ _ hψ => implSupportSizeLe_implCompHssStepOpt _ _ _ _ _ hψ)
        ⟨pv1, hlt1⟩ pv2 (Nat.le_of_lt hn) prevDeg ψprev hprev'
      exact hb.mono ((Nat.add_le_add_left (htake_le pv2) prevDeg).trans_eq hsum_eq')
    · rw [dite_eq_right hn]
      exact hprev'.mono ((Nat.le_add_right prevDeg _).trans_eq hsum_eq')
  refine hpref.mono ?_
  calc ∑ b' ∈ Finset.univ.filter (fun b' : Fin (qD + 1) => b'.val ≤ pos.1.val),
          (((A.toInteractiveQAlg pv).sched b').map dStep).sum
      ≤ ∑ b' : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b').map dStep).sum :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = A.qRO .H_FO + M * A.qRO .H_ss := sum_dStep_fo_ss _ M

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.CtHash] in
/-- **Game 2b sparse `D_FO` support-size bound (`≤ q_FO + M * q_ss`).** Every basis state with
nonzero amplitude in `implG2bStateRaw` satisfies `dbSize D_FO ≤ A.qRO .H_FO + M * A.qRO .H_ss`. -/
theorem implSupportSizeLe_implG2bStateRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) :
    ImplSupportSizeLe (A.qRO .H_FO + M * A.qRO .H_ss)
      (implG2bStateRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  have h := implSupportSizeLe_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
    (compO m)
    (implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg))
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)) M
    (implSupportSizeLe_mixedInitState A pv (dummyAnchor cfg))
    (fun _ _ hψ => implSupportSizeLe_compO hψ)
    (fun _ _ hψ => implSupportSizeLe_implCompHssStepOpt _ _ _ _ _ hψ)
    (fun r _ _ hψ => implSupportSizeLe_implRecUnitary _ _ _ r hψ) qD (le_refl qD)
  have hfilt : (Finset.univ.filter fun b' : Fin (qD + 1) => b'.val ≤ qD) = Finset.univ := by
    ext b'; simp [Nat.le_of_lt_succ b'.isLt]
  rw [hfilt, sum_dStep_fo_ss] at h
  exact h

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Combined pure compressed-oracle sparse-lookup corollary: after `q_FO` calls to `compO m`
interleaved with database-preserving `.H_ss` and decryption operators, every basis state in the
support has `(sparseSupport D_FO).card ≤ A.qRO .H_FO`, and every duplicate-free sparse
representation performs at most `A.qRO .H_FO` checks per decryption query. -/
theorem pure_compO_sparse_cost_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (hhss : ∀ k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe k (hssOp ψ))
    (hrec : ∀ r k ψ, ImplSupportSizeLe k ψ → ImplSupportSizeLe k (recOp r ψ))
    (t : ImplBasis T m qD W)
    (ht : mixedStateAtAux2 A pv xStar H_rest (compO m) hssOp recOp
      (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) qD (le_refl qD) t ≠ 0)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m) (j : Fin M) (ctX : T.Ct)
    (sFO : SparseDB (T.Msg × T.PkHash) m) (hnd : sFO.NoDupKeys) (hr : sFO.Represents t.2.2.2) :
    (sparseSupport t.2.2.2).card ≤ A.qRO .H_FO ∧
      foMatchChecks cfg pubKeys hPk ctX j sFO ≤ A.qRO .H_FO := by
  have hdb := implSupportSizeLe_mixedStateAtAux2_pure A pv xStar H_rest hssOp recOp hhss hrec t ht
  exact ⟨(sparseSupport_card_eq_dbSize t.2.2.2).trans_le hdb,
    (foMatchChecks_le_dbSize cfg pubKeys hPk ctX j hnd hr).trans hdb⟩

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Combined Game 3 sparse-lookup corollary: every basis state `t` in the support of
`implG3StateRaw` has `(sparseSupport t.2.2.2).card ≤ A.qRO .H_FO + M * A.qRO .H_ss`, and every
duplicate-free sparse representation `sFO` of `t.2.2.2` executes at most that many `pkeEncrypt`
checks per decryption query. -/
theorem implG3StateRaw_sparse_cost_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) (t : ImplBasis T m qD W)
    (ht : implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ t ≠ 0)
    (j : Fin M) (ctX : T.Ct)
    (sFO : SparseDB (T.Msg × T.PkHash) m) (hnd : sFO.NoDupKeys) (hr : sFO.Represents t.2.2.2) :
    (sparseSupport t.2.2.2).card ≤ A.qRO .H_FO + M * A.qRO .H_ss ∧
      foMatchChecks cfg pubKeys hPk ctX j sFO ≤ A.qRO .H_FO + M * A.qRO .H_ss := by
  have hdb := implSupportSizeLe_implG3StateRaw cfg A pubKeys ctStar cStar
    hDiv hCt hSs hFb hPk hKdf hQ t ht
  exact ⟨(sparseSupport_card_eq_dbSize t.2.2.2).trans_le hdb,
    (foMatchChecks_le_dbSize cfg pubKeys hPk ctX j hnd hr).trans hdb⟩

end QuantumSupportSize

end Xiphos.QROM
