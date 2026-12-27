module

public import Xiphos.QROM.InteractiveQROM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous 3-Oracle Compressed Execution and Hop 1 → 2 / Game 0 Discharge

Applies Zhandry's compressed random oracle (`Xiphos.QROM.CompressedOracle`) to the three
equal-codomain oracles `(H_ct, H_pk, H_FO)` simultaneously by packing them into a single
disjoint-union domain `CompDom3 D₁ D₂ D₃ := D₁ ⊕ D₂ ⊕ D₃` with shared codomain `BitVec m`.
Because all three oracles output `BitVec m`, every Hilbert-space theorem from `CompressedOracle`
(`compO_isUnitary`, `compressed_oracle_equiv_uniform`, `norm_comm_dbPropProj_compO_le`,
`commutator_extract_error_bound`, `online_extract_error_bound`) applies verbatim on
`DB (CompDom3 D₁ D₂ D₃) m` with zero duplicated Hilbert-space machinery.

## What is here

* **Disjoint-union domain and slices**: `CompDom3`, `XiphosCompDom3`, `compDom3TableEquiv`,
  slice accessors (`dbSlice1`, `dbSlice2`, `dbSlice3`), slice size, slice collision, and slice
  relation projectors (`dbSliceCollProj`, `dbSliceRelProj`, `dbSliceCollOrProj`).
* **Tight slice commutator bounds**: `commutator_sliceCollision_bound` and
  `commutator_sliceRel_bound`, with exact commutation outside the target slice.
* **Three-oracle router and simultaneous compressed execution**: `threeOracleRouter`,
  `projectToThreeOracles`, `runInteractiveCompressed`, and `interactive_compressed3_equiv_uniform`
  proving exact equivalence with uniform random `(H₁, H₂, H₃)`.
* **Simultaneous Hop 1 → 2 discharge**:
  - `interactive_compressed3_coll1_prob_le` (`≤ 8 * q₁ ^ 3 / 2 ^ m`)
  - `interactive_compressed3_coll2_prob_le` (`≤ 8 * q₂ ^ 3 / 2 ^ m`)
  - `interactive_compressed3_noColl_proj_prob_le` (joint no-collision projection on the single
    `CompDom3` state, discharging `hCollStep` with zero extra hypotheses)
  - `interactive_compressed3_slice3_extract_error_bound` and
    `sum_fo_extract_disturbance_le_gammaSpreadError` (DFMS22 extraction disturbance on `H_FO`)
  - `unqueried_fo_enc_prob_le` (single-point uniform unqueried `H_FO` fiber bound `≤ Γ / 2 ^ m`)
* **Game 0 `H_FO(m*, pkh*)` decoupling**: `game0_hfo_replace_indep_semiclassical_prob_le`
  (semi-classical O2H + classical-oracle telescoping) and
  `game0_hfo_replace_indep_hidden_msg_prob_le` (`2 * q_FO / √|Msg|` for hidden `m*`).
* **End-to-end theorems and deployed capstones**: `CompressedClosureFoResidual`,
  `xiphos_full_interactive_qrom_u12_zero_s_leakage_prob_le`,
  `xiphos_full_interactive_qrom_ind_cca2_u12_prob_le`,
  `xiphos768_full_interactive_qrom_capstone`, and
  `xiphos1024_full_interactive_qrom_capstone`.

## Honesty ledger

* **Discharged internally (zero residual hypothesis)**:
  - Uniform-`(H_ct, H_pk, H_FO)` averaged game chain `probGame0Avg3 → probGame1Avg3 →
    probNoCollAvg3`, `probGame2Avg3 → probGame3Avg3 → probGame4Avg3`, and Game 4 AEAD
    (`aeadIndCpaGame_buildInteractiveAeadAdvAvg3_eq`) — no `hGame1AvgMatch` assumption needed.
  - Simultaneous 3-oracle compressed purification equivalence (`interactive_compressed3_equiv_uniform`,
    `xiphosComp3_equiv_uniform`).
  - `hCollStep`: projecting the single `DB (XiphosCompDom3 T) m` state onto the joint
    collision-free subspace on `.inl` (`H_ct`) and `.inr ∘ .inl` (`H_pk`), bounded tightly by
    `qromCollBound (A.qRO .H_ct) m + qromCollBound (A.qRO .H_pk) m`.
  - Per-round and `qD`-summed DFMS22 extraction disturbance on the `.inr ∘ .inr` (`H_FO`) slice,
    plus single-point uniform unqueried `H_FO` encryption-fiber bound.
  - Game 0 `H_FO(m*, pkh*)` decoupling in both quantum `H_FO` and classical `O_dec` oracles.
* **Explicit remaining residual side-conditions** (`CompressedClosureFoResidual`):
  - `hExtResidual`: coupling the live adaptive multi-round `D_FO`-extracted no-collision
    `CompDom3` state (where classical `O_dec` in the real game reads the live decompressed
    `(H_ct, H_pk, H_FO)` registers while `probGame1Avg3` holds classical `O_dec` fixed on
    `E.baseTables`) to `.unextractedValidCt`, `.unpublishedDivForge`, `ε_ik`, `γ`-spreadness,
    and `aeadForge`.
  - `hFfpResidual`: coupling the multi-round `.ffpWitness` event probability to
    `2 * (qD + 1) * mFfpNgAdvantage` (since `MFfpNgAdversary` is a non-interactive `H_FO`-only
    algorithm outputting a single `(j, msg)` pair).
  - Standard computational and key-independent residual terms remain explicit: `M-FFP-NG`, `ε_ik`,
    `γ`-spreadness, `M`-key OW-CPA, Multi-Sample Decision-MLWR, AEAD Q-IND-CPA/forgery, and
    `mat_seed` secrecy (Finding F-01).
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security Xiphos.QROM.Capstones
open scoped InnerProductSpace

/-- Local `Fintype` instance for `DecapQuery T`. -/
local instance instFintypeDecapQueryMC (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α`. -/
local instance instFintypeU12OutcomeMC (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-- An involutive basis permutation induces a unitary operator on `QState α`. -/
private theorem involUnitary_isUnitary' {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-! ## Disjoint-union domain `CompDom3` and database slices -/

/-- Disjoint union of three oracle domains sharing codomain `BitVec m`. -/
abbrev CompDom3 (D₁ D₂ D₃ : Type) := D₁ ⊕ D₂ ⊕ D₃

/-- Xiphos specialization packing `(H_ct, H_pk, H_FO)` into one `CompDom3` domain. -/
abbrev XiphosCompDom3 (T : XiphosTypes) := CompDom3 T.Ct T.Pk (T.Msg × T.PkHash)

/-- Slice `1` (`.inl`) of a `CompDom3` compressed database. -/
def dbSlice1 {D₁ D₂ D₃ : Type} {m : ℕ} (D : DB (CompDom3 D₁ D₂ D₃) m) : DB D₁ m :=
  fun x => D (Sum.inl x)

/-- Slice `2` (`.inr ∘ .inl`) of a `CompDom3` compressed database. -/
def dbSlice2 {D₁ D₂ D₃ : Type} {m : ℕ} (D : DB (CompDom3 D₁ D₂ D₃) m) : DB D₂ m :=
  fun x => D (Sum.inr (Sum.inl x))

/-- Slice `3` (`.inr ∘ .inr`) of a `CompDom3` compressed database. -/
def dbSlice3 {D₁ D₂ D₃ : Type} {m : ℕ} (D : DB (CompDom3 D₁ D₂ D₃) m) : DB D₃ m :=
  fun x => D (Sum.inr (Sum.inr x))

/-- Bijection between a single `CompDom3` table and a triple of component tables. -/
def compDom3TableEquiv (D₁ D₂ D₃ : Type) (m : ℕ) :
    (CompDom3 D₁ D₂ D₃ → BitVec m) ≃
      (D₁ → BitVec m) × (D₂ → BitVec m) × (D₃ → BitVec m) where
  toFun H := (fun x => H (Sum.inl x),
              fun x => H (Sum.inr (Sum.inl x)),
              fun x => H (Sum.inr (Sum.inr x)))
  invFun t := Sum.elim t.1 (Sum.elim t.2.1 t.2.2)
  left_inv H := funext fun x => by rcases x with _ | (_ | _) <;> rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

/-- Number of populated entries in the slice selected by `emb : S → X`. -/
def dbSliceSize {S X : Type*} [Fintype S] {m : ℕ} (emb : S → X) (D : DB X m) : ℕ :=
  (Finset.univ.filter fun s : S => (D (emb s)).isSome).card

/-- `emptyDB` has slice size `0` for every slice embedding. -/
@[simp] theorem dbSliceSize_emptyDB {S X : Type*} [Fintype S] (m : ℕ) (emb : S → X) :
    dbSliceSize emb (emptyDB X m) = 0 := by simp [dbSliceSize, emptyDB]

/-- Updating `D` outside `Set.range emb` leaves `dbSliceSize emb D` unchanged. -/
theorem dbSliceSize_update_of_not_mem {S X : Type*} [Fintype S] [DecidableEq X] {m : ℕ}
    (emb : S → X) (D : DB X m) {x : X} (hx : ∀ s : S, emb s ≠ x) (d : Option (BitVec m)) :
    dbSliceSize emb (Function.update D x d) = dbSliceSize emb D := by
  unfold dbSliceSize
  congr 1; ext s; simp [Function.update_of_ne (hx s)]

/-- Updating `D` at `emb s₀` increases `dbSliceSize emb D` by at most `1` when `emb` is injective. -/
theorem dbSliceSize_update_le {S X : Type*} [Fintype S] [DecidableEq S] [DecidableEq X] {m : ℕ}
    {emb : S → X} (hemb : Function.Injective emb) (D : DB X m) (s₀ : S) (d : Option (BitVec m)) :
    dbSliceSize emb (Function.update D (emb s₀) d) ≤ dbSliceSize emb D + 1 := by
  unfold dbSliceSize
  have hsub : (Finset.univ.filter fun s : S => (Function.update D (emb s₀) d (emb s)).isSome) ⊆
      insert s₀ (Finset.univ.filter fun s : S => (D (emb s)).isSome) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    by_cases h : s = s₀
    · subst h; exact Finset.mem_insert_self _ _
    · have hne : emb s ≠ emb s₀ := fun e => h (hemb e)
      rw [Function.update_of_ne hne] at hs
      exact Finset.mem_insert_of_mem (by simp [hs])
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- `ψ` is supported on databases whose `emb`-slice has at most `k` populated entries. -/
def dbSliceSupportLe {S X Z : Type*} [Fintype S] {m : ℕ} (emb : S → X) (k : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ x y z D, k < dbSliceSize emb D → ψ (x, y, z, D) = 0

/-- Support predicate stating that the query register `x` lies in `Set.range emb`. -/
def queryInSlice {S X Z : Type*} {m : ℕ} (emb : S → X)
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ x y z D, (∀ s : S, emb s ≠ x) → ψ (x, y, z, D) = 0

/-- Support predicate stating that the query register `x` lies outside `Set.range emb`. -/
def queryOutsideSlice {S X Z : Type*} {m : ℕ} (emb : S → X)
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ x y z D, (∃ s : S, emb s = x) → ψ (x, y, z, D) = 0

/-- Collision predicate restricted to the slice `emb : S → X`. -/
def dbHasSliceCollision {S X : Type*} {m : ℕ} (emb : S → X) (D : DB X m) : Prop :=
  ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ ∃ y : BitVec m, D (emb s₁) = some y ∧ D (emb s₂) = some y

/-- Decidability of `dbHasSliceCollision`. -/
instance instDecidablePredDbHasSliceCollision {S X : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (emb : S → X) : DecidablePred (dbHasSliceCollision emb (m := m)) :=
  fun _ => Fintype.decidableExistsFintype

/-- Orthogonal projector onto databases with a collision on the `emb`-slice. -/
def dbSliceCollProj {S X Z : Type*} [Fintype S] [DecidableEq S] {m : ℕ} (emb : S → X) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbPropProj (dbHasSliceCollision emb (m := m))

/-- `dbSliceCollProj emb` is an orthogonal projector. -/
theorem dbSliceCollProj_isProj {S X Z : Type*} [Fintype S] [DecidableEq S] [Fintype X]
    [DecidableEq X] [Fintype Z] {m : ℕ} (emb : S → X) :
    IsProj (dbSliceCollProj (Z := Z) (m := m) emb) :=
  dbPropProj_isProj _

/-- Lift a slice relation `R : S → BitVec m → Prop` to the full domain `X`. -/
def liftSliceRel {S X : Type*} {m : ℕ} (emb : S → X) (R : S → BitVec m → Prop) :
    X → BitVec m → Prop :=
  fun x y => ∃ s : S, emb s = x ∧ R s y

/-- Decidability of `liftSliceRel emb R`. -/
instance instDecidableRelLiftSliceRel {S X : Type*} [Fintype S] [DecidableEq X] {m : ℕ}
    (emb : S → X) (R : S → BitVec m → Prop) [DecidableRel R] :
    DecidableRel (liftSliceRel emb R) :=
  fun _ _ => Fintype.decidableExistsFintype

/-- For injective `emb`, `liftSliceRel emb R` has fiber cardinality bounded by `Γ_R`. -/
theorem liftSliceRel_fiber_card_le {S X : Type*} [Fintype S] [DecidableEq X] {m : ℕ}
    {emb : S → X} (hemb : Function.Injective emb) (R : S → BitVec m → Prop) [DecidableRel R]
    (Γ_R : ℕ) (hΓ : ∀ s : S, (Finset.univ.filter (R s)).card ≤ Γ_R) (x : X) :
    (Finset.univ.filter (liftSliceRel emb R x)).card ≤ Γ_R := by
  by_cases hx : ∃ s : S, emb s = x
  · rcases hx with ⟨s₀, rfl⟩
    refine (Finset.card_le_card fun y hy => ?_).trans (hΓ s₀)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftSliceRel] at hy ⊢
    rcases hy with ⟨s, hs, hR⟩
    rwa [hemb hs] at hR
  · have hemp : Finset.univ.filter (liftSliceRel emb R x) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, liftSliceRel]
      exact fun ⟨s, hs, _⟩ => hx ⟨s, hs⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le Γ_R

/-- Orthogonal projector onto databases containing a `liftSliceRel emb R` entry. -/
def dbSliceRelProj {S X Z : Type*} [Fintype S] [Fintype X] [DecidableEq X] {m : ℕ}
    (emb : S → X) (R : S → BitVec m → Prop) [DecidableRel R] :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbRelProj (liftSliceRel emb R)

/-- Joint collision projector for two slices `emb₁` and `emb₂`. -/
def dbSliceCollOrProj {S₁ S₂ X Z : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] {m : ℕ} (emb₁ : S₁ → X) (emb₂ : S₂ → X) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbPropProj fun D => dbHasSliceCollision emb₁ D ∨ dbHasSliceCollision emb₂ D

/-- `dbSliceCollOrProj` is an orthogonal projector. -/
theorem dbSliceCollOrProj_isProj {S₁ S₂ X Z : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (emb₁ : S₁ → X) (emb₂ : S₂ → X) :
    IsProj (dbSliceCollOrProj (Z := Z) (m := m) emb₁ emb₂) :=
  dbPropProj_isProj _

/-- Union bound: `measProb (dbSliceCollOrProj emb₁ emb₂) ψ ≤ measProb (dbSliceCollProj emb₁) ψ +
measProb (dbSliceCollProj emb₂) ψ`. -/
theorem measProb_dbSliceCollOrProj_le {S₁ S₂ X Z : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (emb₁ : S₁ → X) (emb₂ : S₂ → X) (ψ : QState (X × BitVec m × Z × DB X m)) :
    measProb (dbSliceCollOrProj emb₁ emb₂) ψ ≤
      measProb (dbSliceCollProj emb₁) ψ + measProb (dbSliceCollProj emb₂) ψ := by
  unfold measProb
  rw [QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  change ‖if dbHasSliceCollision emb₁ t.2.2.2 ∨ dbHasSliceCollision emb₂ t.2.2.2
      then ψ t else 0‖ ^ 2 ≤
    ‖if dbHasSliceCollision emb₁ t.2.2.2 then ψ t else 0‖ ^ 2 +
    ‖if dbHasSliceCollision emb₂ t.2.2.2 then ψ t else 0‖ ^ 2
  by_cases h1 : dbHasSliceCollision emb₁ t.2.2.2 <;>
    by_cases h2 : dbHasSliceCollision emb₂ t.2.2.2 <;> simp [h1, h2]

/-- Joint no-collision projection disturbance on a `CompDom3` state. -/
theorem noColl_or_proj_disturb_le {S₁ S₂ X Z : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (emb₁ : S₁ → X) (emb₂ : S₂ → X)
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)} (hP : IsProj P)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    let Q := dbSliceCollOrProj (Z := Z) (m := m) emb₁ emb₂
    |measProb (liftAdvOp P) ψ - measProb (liftAdvOp P) (ψ - Q ψ)| ≤
      measProb (dbSliceCollProj emb₁) ψ + measProb (dbSliceCollProj emb₂) ψ := by
  intro Q
  have hPl := liftAdvOp_isProj (m := m) hP
  have hQ := dbSliceCollOrProj_isProj (Z := Z) (m := m) emb₁ emb₂
  have hpy := hQ.pythagoras (liftAdvOp P ψ)
  rw [show Q (liftAdvOp P ψ) = liftAdvOp P (Q ψ) from
    liftAdvOp_comm_dbPropProj _ P ψ, ← map_sub] at hpy
  calc |measProb (liftAdvOp P) ψ - measProb (liftAdvOp P) (ψ - Q ψ)|
      = ‖liftAdvOp P (Q ψ)‖ ^ 2 := by
          unfold measProb
          rw [show ‖liftAdvOp P ψ‖ ^ 2 - ‖liftAdvOp P (ψ - Q ψ)‖ ^ 2 =
            ‖liftAdvOp P (Q ψ)‖ ^ 2 by linarith, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ‖Q ψ‖ ^ 2 := hPl.norm_sq_le _
    _ ≤ measProb (dbSliceCollProj emb₁) ψ + measProb (dbSliceCollProj emb₂) ψ :=
          measProb_dbSliceCollOrProj_le emb₁ emb₂ ψ

/-! ## Tight slice-support and commutator lemmas reusing `CompressedOracle` -/

/-- `compO m` preserves `dbSliceSupportLe emb k` on states querying outside `Set.range emb`. -/
theorem compO_dbSliceSupportLe_of_outside {S X Z : Type*} [Fintype S] [DecidableEq X] {m k : ℕ}
    (emb : S → X) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hsupp : dbSliceSupportLe emb k ψ) (hout : queryOutsideSlice emb ψ) :
    dbSliceSupportLe emb k (compO m ψ) := by
  intro x y z D hD
  by_cases hx : ∃ s : S, emb s = x
  · have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
      ext ⟨y', d'⟩; exact hout x y' z _ hx
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [hz, map_zero]; rfl
  · push Not at hx
    have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
      ext ⟨y', d'⟩
      refine hsupp x y' z (Function.update D x d') ?_
      rwa [dbSliceSize_update_of_not_mem emb D hx]
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [hz, map_zero]; rfl

/-- `compO m` grows `dbSliceSupportLe emb k` by at most `1` on any state. -/
theorem compO_dbSliceSupportLe {S X Z : Type*} [Fintype S] [DecidableEq S] [DecidableEq X]
    {m k : ℕ} {emb : S → X} (hemb : Function.Injective emb)
    {ψ : QState (X × BitVec m × Z × DB X m)} (hsupp : dbSliceSupportLe emb k ψ) :
    dbSliceSupportLe emb (k + 1) (compO m ψ) := by
  intro x y z D hD
  have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
    ext ⟨y', d'⟩
    refine hsupp x y' z (Function.update D x d') ?_
    by_cases hx : ∃ s : S, emb s = x
    · rcases hx with ⟨s₀, rfl⟩
      have hupd : D = Function.update (Function.update D (emb s₀) d') (emb s₀) (D (emb s₀)) := by
        funext x'; by_cases h : x' = emb s₀ <;> simp [h]
      have hle : dbSliceSize emb D ≤ dbSliceSize emb (Function.update D (emb s₀) d') + 1 := by
        conv_lhs => rw [hupd]
        exact dbSliceSize_update_le hemb _ s₀ _
      omega
    · push Not at hx
      rw [dbSliceSize_update_of_not_mem emb D hx]; omega
  change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
  rw [hz, map_zero]; rfl

/-- `liftAdvOp U` preserves `dbSliceSupportLe emb k`. -/
theorem liftAdvOp_dbSliceSupportLe {S X Z : Type*} [Fintype S] {m k : ℕ} (emb : S → X)
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hsupp : dbSliceSupportLe emb k ψ) :
    dbSliceSupportLe emb k (liftAdvOp U ψ) := by
  intro x y z D hD
  rw [liftAdvOp_apply,
    show (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D)) = 0 by
      ext ⟨x', y', z'⟩; exact hsupp x' y' z' D hD, map_zero]; rfl

/-- Exact commutation: `dbPropProj P` commutes with `compO m` on any state querying outside the
coordinates `P` depends on. -/
theorem dbPropProj_compO_comm_of_outside {S X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m : ℕ} (emb : S → X) (P : DB X m → Prop) [DecidablePred P]
    (hP_indep : ∀ x, (∀ s : S, emb s ≠ x) → ∀ (D_rest : DBRest X m x) d₁ d₂,
      P (dbMerge x D_rest d₁) ↔ P (dbMerge x D_rest d₂))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hout : queryOutsideSlice emb ψ) :
    dbPropProj P (compO m ψ) = compO m (dbPropProj P ψ) := by
  have h0 : ‖dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)‖ ≤ 0 := by
    have h := norm_comm_dbPropProj_compO_le P 0 ψ fun x z D_rest hnz => by
      left
      have hx : ∀ s : S, emb s ≠ x := fun s heq => by
        rcases hnz with ⟨y, d, hne⟩; exact hne (hout x y z _ ⟨s, heq⟩)
      exact hP_indep x hx D_rest
    simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- `dbSliceCollProj emb` commutes exactly with `compO m` on states querying outside `emb`. -/
theorem dbSliceCollProj_compO_comm_of_outside {S X Z : Type*} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ} (emb : S → X)
    {ψ : QState (X × BitVec m × Z × DB X m)} (hout : queryOutsideSlice emb ψ) :
    dbSliceCollProj emb (compO m ψ) = compO m (dbSliceCollProj emb ψ) :=
  dbPropProj_compO_comm_of_outside emb (dbHasSliceCollision emb)
    (fun _ hx _ _ _ =>
      ⟨fun ⟨s₁, s₂, hne, y, h1, h2⟩ =>
         ⟨s₁, s₂, hne, y, by rw [dbMerge_ne (hx s₁)] at h1 ⊢; exact h1,
                          by rw [dbMerge_ne (hx s₂)] at h2 ⊢; exact h2⟩,
       fun ⟨s₁, s₂, hne, y, h1, h2⟩ =>
         ⟨s₁, s₂, hne, y, by rw [dbMerge_ne (hx s₁)] at h1 ⊢; exact h1,
                          by rw [dbMerge_ne (hx s₂)] at h2 ⊢; exact h2⟩⟩) hout

/-- `dbSliceRelProj emb R` commutes exactly with `compO m` on states querying outside `emb`. -/
theorem dbSliceRelProj_compO_comm_of_outside {S X Z : Type*} [Fintype S] [Fintype X]
    [DecidableEq X] [Fintype Z] {m : ℕ} (emb : S → X) (R : S → BitVec m → Prop) [DecidableRel R]
    {ψ : QState (X × BitVec m × Z × DB X m)} (hout : queryOutsideSlice emb ψ) :
    dbSliceRelProj emb R (compO m ψ) = compO m (dbSliceRelProj emb R ψ) :=
  dbPropProj_compO_comm_of_outside emb (dbHasRel (liftSliceRel emb R))
    (fun _ hx _ _ _ =>
      ⟨fun ⟨_, y, h1, s, hs, hR⟩ =>
         ⟨emb s, y, by subst hs; rw [dbMerge_ne (hx s)] at h1 ⊢; exact h1, s, rfl, hR⟩,
       fun ⟨_, y, h1, s, hs, hR⟩ =>
         ⟨emb s, y, by subst hs; rw [dbMerge_ne (hx s)] at h1 ⊢; exact h1, s, rfl, hR⟩⟩) hout

/-- **Tight slice collision commutator bound.** Reuses `CompressedOracle.norm_comm_dbPropProj_compO_le`
verbatim on the `emb`-slice with size bound `k`. -/
theorem commutator_sliceCollision_bound {S X Z : Type*} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] [Fintype Z] {m k : ℕ} {emb : S → X} (hemb : Function.Injective emb)
    {ψ : QState (X × BitVec m × Z × DB X m)} (hsupp : dbSliceSupportLe emb k ψ) :
    ‖dbSliceCollProj emb (compO m ψ) - compO m (dbSliceCollProj emb ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine norm_comm_dbPropProj_compO_le (dbHasSliceCollision emb) k ψ fun x z D_rest hnz => ?_
  by_cases hx : ∃ s : S, emb s = x
  · rcases hx with ⟨s₀, rfl⟩
    have hrest_le : (Finset.univ.filter fun s : {s : S // s ≠ s₀} =>
        (D_rest ⟨emb s.1, fun e => s.2 (hemb e)⟩).isSome).card ≤ k := by
      rcases hnz with ⟨y, d, hne⟩
      have hsz : dbSliceSize emb (dbMerge (emb s₀) D_rest d) ≤ k := by
        by_contra hgt; push Not at hgt; exact hne (hsupp _ y z _ hgt)
      refine (Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)).trans hsz
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      simpa [dbMerge_ne (fun e => u.2 (hemb e))] using hu
    by_cases hcoll : ∃ u₁ u₂ : {s : S // s ≠ s₀}, u₁ ≠ u₂ ∧ ∃ y : BitVec m,
        D_rest ⟨emb u₁.1, fun e => u₁.2 (hemb e)⟩ = some y ∧
        D_rest ⟨emb u₂.1, fun e => u₂.2 (hemb e)⟩ = some y
    · left; intro d₁ d₂
      rcases hcoll with ⟨u₁, u₂, hne, y, h1, h2⟩
      have hw : ∀ d, dbHasSliceCollision emb (dbMerge (emb s₀) D_rest d) := fun _ =>
        ⟨u₁.1, u₂.1, fun h => hne (Subtype.ext h), y,
          by simpa [dbMerge_ne (fun e => u₁.2 (hemb e))] using h1,
          by simpa [dbMerge_ne (fun e => u₂.2 (hemb e))] using h2⟩
      exact ⟨fun _ => hw d₂, fun _ => hw d₁⟩
    · right
      set T : Finset (BitVec m) := Finset.univ.filter fun v =>
        ∃ u : {s : S // s ≠ s₀}, D_rest ⟨emb u.1, fun e => u.2 (hemb e)⟩ = some v
      have hTcard : T.card ≤ k := by
        have hsub : T.image Option.some ⊆
            (Finset.univ.filter fun u : {s : S // s ≠ s₀} =>
              (D_rest ⟨emb u.1, fun e => u.2 (hemb e)⟩).isSome).image
              (fun u => D_rest ⟨emb u.1, fun e => u.2 (hemb e)⟩) := by
          intro d hd; rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
          rcases (Finset.mem_filter.mp hv).2 with ⟨u, hu⟩
          exact Finset.mem_image.mpr ⟨u, by simp [hu], hu⟩
        calc T.card = (T.image Option.some).card :=
              (Finset.card_image_of_injective T (Option.some_injective _)).symm
          _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_image_le
          _ ≤ k := hrest_le
      refine ⟨T, hTcard, fun d => ?_⟩
      cases d with
      | none =>
        simp only [inSubsetOpt, iff_false]
        rintro ⟨s₁, s₂, hne, y, h1, h2⟩
        by_cases hs1 : s₁ = s₀
        · subst hs1; simp at h1
        · by_cases hs2 : s₂ = s₀
          · subst hs2; simp at h2
          · exact hcoll ⟨⟨s₁, hs1⟩, ⟨s₂, hs2⟩, fun h => hne (congrArg Subtype.val h), y,
              by simpa [dbMerge_ne (fun e => hs1 (hemb e))] using h1,
              by simpa [dbMerge_ne (fun e => hs2 (hemb e))] using h2⟩
      | some v =>
        simp only [inSubsetOpt, T, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨s₁, s₂, hne, y, h1, h2⟩ => ?_,
                fun ⟨u, hu⟩ => ⟨s₀, u.1, u.2.symm, v, by simp,
                  by simpa [dbMerge_ne (fun e => u.2 (hemb e))] using hu⟩⟩
        by_cases hs1 : s₁ = s₀
        · subst hs1; simp only [dbMerge_self, Option.some.injEq] at h1; subst h1
          exact ⟨⟨s₂, hne.symm⟩, by simpa [dbMerge_ne (fun e => hne.symm (hemb e))] using h2⟩
        · by_cases hs2 : s₂ = s₀
          · subst hs2; simp only [dbMerge_self, Option.some.injEq] at h2; subst h2
            exact ⟨⟨s₁, hs1⟩, by simpa [dbMerge_ne (fun e => hs1 (hemb e))] using h1⟩
          · exact absurd ⟨⟨s₁, hs1⟩, ⟨s₂, hs2⟩, fun h => hne (congrArg Subtype.val h), y,
              by simpa [dbMerge_ne (fun e => hs1 (hemb e))] using h1,
              by simpa [dbMerge_ne (fun e => hs2 (hemb e))] using h2⟩ hcoll
  · push Not at hx
    left; intro d₁ d₂
    exact ⟨fun ⟨s₁, s₂, hne, y, h1, h2⟩ =>
             ⟨s₁, s₂, hne, y, by rw [dbMerge_ne (hx s₁)] at h1 ⊢; exact h1,
                              by rw [dbMerge_ne (hx s₂)] at h2 ⊢; exact h2⟩,
           fun ⟨s₁, s₂, hne, y, h1, h2⟩ =>
             ⟨s₁, s₂, hne, y, by rw [dbMerge_ne (hx s₁)] at h1 ⊢; exact h1,
                              by rw [dbMerge_ne (hx s₂)] at h2 ⊢; exact h2⟩⟩

/-- **Tight slice extraction commutator bound.** Direct corollary of
`CompressedOracle.commutator_extract_error_bound` on `liftSliceRel emb R`. -/
theorem commutator_sliceRel_bound {S X Z : Type*} [Fintype S] [Fintype X] [DecidableEq X]
    [Fintype Z] {m : ℕ} {emb : S → X} (hemb : Function.Injective emb)
    (R : S → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ s : S, (Finset.univ.filter (R s)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbSliceRelProj emb R (compO m ψ) - compO m (dbSliceRelProj emb R ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ :=
  commutator_extract_error_bound (liftSliceRel emb R) Γ_R
    (liftSliceRel_fiber_card_le hemb R Γ_R hΓ) ψ

/-! ## Three-oracle table splitting and `threeOracleRouter` -/

/-- All oracle tables except `i₁`, `i₂`, and `i₃`. -/
abbrev OtherTables3 (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) (i₁ i₂ i₃ : ι) :=
  (j : {j : ι // j ≠ i₁ ∧ j ≠ i₂ ∧ j ≠ i₃}) → (dom j.1 → BitVec (outBits j.1))

/-- Drop three oracles `i₁, i₂, i₃` from a full table family. -/
def dropOracle3 {ι : Type} {dom : ι → Type} {outBits : ι → ℕ}
    (H : MultiTables ι dom outBits) (i₁ i₂ i₃ : ι) : OtherTables3 ι dom outBits i₁ i₂ i₃ :=
  fun j => H j.1

/-- Merge `H_rest3` with three oracle tables `(H₁, H₂, H₃)`. -/
def mergeTables3 {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ i₃ : ι) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁))
    (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) : MultiTables ι dom outBits := fun j =>
  if h1 : j = i₁ then h1 ▸ H₁
  else if h2 : j = i₂ then h2 ▸ H₂
  else if h3 : j = i₃ then h3 ▸ H₃
  else H_rest3 ⟨j, h1, h2, h3⟩

/-- Reading oracle `i₁` from `mergeTables3` yields `H₁`. -/
@[simp] theorem mergeTables3_one {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ i₃ : ι) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) :
    mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃ i₁ = H₁ := by simp [mergeTables3]

/-- Reading oracle `i₂` from `mergeTables3` yields `H₂`. -/
@[simp] theorem mergeTables3_two {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) :
    mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃ i₂ = H₂ := by simp [mergeTables3, h12.symm]

/-- Reading oracle `i₃` from `mergeTables3` yields `H₃`. -/
@[simp] theorem mergeTables3_three {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ i₃ : ι} (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) :
    mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃ i₃ = H₃ := by simp [mergeTables3, h13.symm, h23.symm]

/-- Reading any oracle outside `{i₁, i₂, i₃}` from `mergeTables3` yields `H_rest3`. -/
@[simp] theorem mergeTables3_other {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    {i₁ i₂ i₃ j : ι} (h1 : j ≠ i₁) (h2 : j ≠ i₂) (h3 : j ≠ i₃)
    (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁)) (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) :
    mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃ j = H_rest3 ⟨j, h1, h2, h3⟩ := by
  simp [mergeTables3, h1, h2, h3]

/-- Joint Hilbert-space basis routing three equal-width oracles into `CompDom3`. -/
abbrev ThreeOracleState {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q : Type) (qD m : ℕ)
    (i₁ i₂ i₃ : ι) :=
  CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m × PurifiedReg dom outBits W Q qD

/-- Involutive unitary routing oracle `k` (with `outBits k = m`) into `CompDom3` via `inj`. -/
def routeOracleTo3 {ι : Type} [DecidableEq ι] {dom : ι → Type} [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ i₃ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃)) :
    QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) :=
  involUnitary fun ⟨a, b, ⟨reg, w⟩, rc⟩ =>
    (swapVal (Sum.inl x₁₀) (inj (reg k).1) a, hk ▸ (reg k).2,
      (Function.update reg k ((reg k).1, hk.symm ▸ b), w), rc)

/-- `routeOracleTo3` is unitary because it permutes basis states by an involution. -/
theorem routeOracleTo3_isUnitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q] {qD m : ℕ}
    (i₁ i₂ i₃ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃)) :
    IsUnitary (routeOracleTo3 (W := W) (Q := Q) (qD := qD) i₁ i₂ i₃ k hk x₁₀ inj) := by
  subst hk
  exact involUnitary_isUnitary' fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Executing `routeOracleTo3`, `bitVecXorOracle Hjoint`, and `routeOracleTo3` on an
ancilla-embedded state implements `multiXorOracle k Hk` and restores `(inl x₁₀, 0)`. -/
theorem routeOracleTo3_jointOracle_ancillaEmbed {ι : Type} [DecidableEq ι]
    {dom : ι → Type} [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ i₃ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (Hjoint : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m)
    (Hk : dom k → BitVec (outBits k))
    (hmatch : ∀ x : dom k, Hjoint (inj x) = hk ▸ Hk x)
    (ψ : QState (PurifiedReg dom outBits W Q qD)) :
    routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj
      (bitVecXorOracle Hjoint
        (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj (ancillaEmbed (Sum.inl x₁₀) (0#m) ψ))) =
      ancillaEmbed (Sum.inl x₁₀) (0#m) (liftLeft (multiXorOracle k Hk) ψ) := by
  subst hk; ext ⟨a, b, ⟨reg, w⟩, rc⟩
  simp only [routeOracleTo3, involUnitary_apply, bitVecXorOracle_apply,
    Function.update_self, Function.update_idem, swapVal_involutive]
  by_cases h : a = Sum.inl x₁₀ ∧ b = 0#(outBits k)
  · rcases h with ⟨rfl, rfl⟩
    simp [ancillaEmbed, liftLeft_apply, multiXorOracle_apply, swapVal_left, hmatch]
  · simp [ancillaEmbed, h]

/-- Routing `k` through `routeOracleTo3` puts any ancilla-clean compressed-oracle state into
`queryInSlice inj`. -/
theorem routeOracleTo3_queryInSlice {ι : Type} [DecidableEq ι]
    {dom : ι → Type} [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ i₃ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (ψ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m))
    (hclean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ (a, b, s, D) = 0) :
    queryInSlice inj (liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj) ψ) := by
  subst hk
  intro a b ⟨⟨reg, w⟩, rc⟩ D ha
  rw [liftAdvOp_apply]
  change ψ (swapVal (Sum.inl x₁₀) (inj (reg k).1) a, (reg k).2,
    ((Function.update reg k ((reg k).1, b), w), rc), D) = 0
  refine hclean _ _ _ _ (Or.inl ?_)
  intro hEq
  have h1 := congrArg (swapVal (Sum.inl x₁₀) (inj (reg k).1)) hEq
  rw [swapVal_involutive, swapVal_left] at h1
  exact ha (reg k).1 h1.symm

/-- Routing `k` through `routeOracleTo3` with `inj` disjoint from `emb` puts any ancilla-clean
compressed-oracle state into `queryOutsideSlice emb`. -/
theorem routeOracleTo3_queryOutsideSlice {S : Type*} {ι : Type} [DecidableEq ι]
    {dom : ι → Type} [∀ j, DecidableEq (dom j)] {outBits : ι → ℕ} {W Q : Type} {qD m : ℕ}
    (i₁ i₂ i₃ k : ι) (hk : outBits k = m) (x₁₀ : dom i₁)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (emb : S → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (hdisj : ∀ s x, emb s ≠ inj x)
    (ψ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m))
    (hclean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ (a, b, s, D) = 0) :
    queryOutsideSlice emb (liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj) ψ) := by
  intro a b s D ⟨s₀, hs₀⟩
  exact routeOracleTo3_queryInSlice i₁ i₂ i₃ k hk x₁₀ inj ψ hclean a b s D
    fun x hEq => hdisj s₀ x (hs₀.trans hEq.symm)

/-- Three-oracle `OracleRouter` projecting three distinct equal-width oracles `i₁, i₂, i₃` onto
`CompDom3 (dom i₁) (dom i₂) (dom i₃)`. -/
def threeOracleRouter {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q : Type} [Fintype W] [Fintype Q] {qD m : ℕ}
    {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (h3 : outBits i₃ = m)
    (x₁₀ : dom i₁) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁))
    (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) :
    OracleRouter ι dom outBits W Q qD (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) where
  H := mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃
  targetOracle := bitVecXorOracle
    (Sum.elim (fun x => h1 ▸ H₁ x) (Sum.elim (fun x => h2 ▸ H₂ x) (fun x => h3 ▸ H₃ x)))
  embed := ancillaEmbed (Sum.inl x₁₀) (0#m)
  lift := liftRight2
  lift_unitary h := liftRight2_isUnitary h
  lift_embed U ψ := liftRight2_ancillaEmbed _ _ U ψ
  isTarget j := decide (j = i₁) || decide (j = i₂) || decide (j = i₃)
  stepOf j :=
    if hj1 : j = i₁ then
      let r1 := routeOracleTo3 i₁ i₂ i₃ i₁ h1 x₁₀ Sum.inl
      [.fixedU r1, .targetOracle, .fixedU r1]
    else if hj2 : j = i₂ then
      let r2 := routeOracleTo3 i₁ i₂ i₃ i₂ h2 x₁₀ (Sum.inr ∘ Sum.inl)
      [.fixedU r2, .targetOracle, .fixedU r2]
    else if hj3 : j = i₃ then
      let r3 := routeOracleTo3 i₁ i₂ i₃ i₃ h3 x₁₀ (Sum.inr ∘ Sum.inr)
      [.fixedU r3, .targetOracle, .fixedU r3]
    else [.fixedU (liftRight2 (liftLeft (multiXorOracle j (H_rest3 ⟨j, hj1, hj2, hj3⟩))))]
  stepOf_unitary j U hU := by
    dsimp only at hU
    split_ifs at hU with hj1 hj2 hj3
    · simp only [List.mem_cons, List.not_mem_nil, or_false,
        FlatStep.fixedU.injEq, reduceCtorEq, false_or] at hU
      rcases hU with rfl | rfl <;> exact routeOracleTo3_isUnitary _ _ _ _ _ _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false,
        FlatStep.fixedU.injEq, reduceCtorEq, false_or] at hU
      rcases hU with rfl | rfl <;> exact routeOracleTo3_isUnitary _ _ _ _ _ _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false,
        FlatStep.fixedU.injEq, reduceCtorEq, false_or] at hU
      rcases hU with rfl | rfl <;> exact routeOracleTo3_isUnitary _ _ _ _ _ _ _
    · simp only [List.mem_singleton, FlatStep.fixedU.injEq] at hU
      subst hU; exact liftRight2_isUnitary (liftLeft_isUnitary (multiXorOracle_isUnitary _ _))
  stepOf_count j := by
    by_cases hj1 : j = i₁
    · subst hj1; simp [countTarget]
    · by_cases hj2 : j = i₂
      · subst hj2; simp [h12.symm, countTarget]
      · by_cases hj3 : j = i₃
        · subst hj3; simp [h13.symm, h23.symm, countTarget]
        · simp [hj1, hj2, hj3, countTarget]
  stepOf_run j ψ := by
    by_cases hj1 : j = i₁
    · subst hj1; simp only [↓reduceDIte, runFlat, LinearMap.id_comp, LinearMap.comp_apply,
        mergeTables3_one]
      exact routeOracleTo3_jointOracle_ancillaEmbed _ _ _ _ h1 x₁₀ Sum.inl _ H₁ (fun _ => rfl) ψ
    · by_cases hj2 : j = i₂
      · subst hj2; simp only [h12.symm, ↓reduceDIte, runFlat, LinearMap.id_comp,
          LinearMap.comp_apply, mergeTables3_two h12]
        exact routeOracleTo3_jointOracle_ancillaEmbed _ _ _ _ h2 x₁₀ (Sum.inr ∘ Sum.inl) _ H₂
          (fun _ => rfl) ψ
      · by_cases hj3 : j = i₃
        · subst hj3; simp only [h13.symm, h23.symm, ↓reduceDIte, runFlat, LinearMap.id_comp,
            LinearMap.comp_apply, mergeTables3_three h13 h23]
          exact routeOracleTo3_jointOracle_ancillaEmbed _ _ _ _ h3 x₁₀ (Sum.inr ∘ Sum.inr) _ H₃
            (fun _ => rfl) ψ
        · simp [hj1, hj2, hj3, runFlat, liftRight2_ancillaEmbed]

section ThreeProj

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
  (h1 : outBits i₁ = m) (h2 : outBits i₂ = m) (h3 : outBits i₃ = m)
  (x₁₀ : dom i₁) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃) (O_dec : Fin qD → Q → Resp)

include h12 h13 h23 in
/-- Summing `countP` over `{i₁, i₂, i₃}` equals the sum of the three per-oracle query counts. -/
theorem sum_countP_three_eq_total :
    ∑ k : Fin (qD + 1),
        (A.sched ⟨k.val, k.isLt⟩).countP
          (fun j => decide (j = i₁) || decide (j = i₂) || decide (j = i₃)) =
      totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃ := by
  unfold totalQueryCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.count_eq_countP, List.count_eq_countP, List.count_eq_countP]
  induction (A.sched ⟨k.val, k.isLt⟩) with
  | nil => simp
  | cons a rest ih =>
    simp only [List.countP_cons, beq_iff_eq]
    by_cases ha1 : a = i₁
    · simp [ha1, h12, h13, ih]; omega
    · by_cases ha2 : a = i₂
      · simp [ha2, h12.symm, h23, ih]; omega
      · by_cases ha3 : a = i₃
        · simp [ha3, h13.symm, h23.symm, ih]; omega
        · simp [ha1, ha2, ha3, ih]

/-- **Three-Oracle Joint Projection (`projectToThreeOracles`).** Compiles an interactive
multi-oracle adversary into a single `QAlg` querying `CompDom3 (dom i₁) (dom i₂) (dom i₃)` with
codomain `BitVec m`. -/
def projectToThreeOracles :
    QAlg (CompDom3 (dom i₁) (dom i₂) (dom i₃)) (BitVec m) (PurifiedReg dom outBits W Q qD)
      (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃) where
  initState := ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A)
  initState_norm := by rw [norm_ancillaEmbed, norm_purifiedInit]
  step k :=
    let R := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
      (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
    let steps := compileRoutedAux A O_dec R qD (le_refl qD)
    let hcnt : countTarget steps =
        totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃ :=
      (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans
        (sum_countP_three_eq_total A h12 h13 h23)
    foldUnitaries steps (k.cast (by rw [hcnt]))
  step_unitary k := foldUnitaries_isUnitary _
    (fun U hU => compileRoutedAux_isUnitary A O_dec _ qD (le_refl qD) U hU) _

omit i₁ i₂ i₃ in
/-- Final output projector for `projectToThreeOracles`. -/
def projectThreeOutProj (i₁ i₂ i₃ : ι) (O_dec : Fin qD → Q → Resp) :
    QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) →ₗ[ℂ]
      QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) :=
  liftRight2 (purifiedOutProj A O_dec)

omit i₁ i₂ i₃ in
/-- `projectThreeOutProj` is an orthogonal projector. -/
theorem projectThreeOutProj_isProj (i₁ i₂ i₃ : ι) (O_dec : Fin qD → Q → Resp) :
    IsProj (projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec) :=
  liftRight2_isProj (purifiedOutProj_isProj A O_dec)

private theorem foldUnitaries_cast_eq' {P : Type*} {l₁ l₂ : List (FlatStep P)} {q : ℕ}
    (hl : l₁ = l₂) (h₁ : countTarget l₁ = q) (h₂ : countTarget l₂ = q) (k : Fin (q + 1)) :
    foldUnitaries l₁ (k.cast (by rw [h₁])) = foldUnitaries l₂ (k.cast (by rw [h₂])) := by
  subst hl; rfl

/-- **Three-Oracle Probability Identity.** -/
theorem measProb_projectToThreeOracles_eq_interactiveProb
    (H₁ : dom i₁ → BitVec (outBits i₁))
    (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) :
    let Hjoint : CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m :=
      Sum.elim (fun x => h1 ▸ H₁ x) (Sum.elim (fun x => h2 ▸ H₂ x) (fun x => h3 ▸ H₃ x))
    measProb (projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec)
        (runQAlgBitVec (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec) Hjoint) =
      interactiveProb A (mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃) O_dec := by
  intro Hjoint
  let R₀ := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
    (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
  let R := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 H₁ H₂ H₃
  have hsteps : compileRoutedAux A O_dec R₀ qD (le_refl qD) =
      compileRoutedAux A O_dec R qD (le_refl qD) :=
    compileRoutedAux_congr A O_dec R₀ R (fun _ => rfl) (fun _ => rfl) qD (le_refl qD)
  let steps := compileRoutedAux A O_dec R qD (le_refl qD)
  let hcnt₀ : countTarget (compileRoutedAux A O_dec R₀ qD (le_refl qD)) =
      totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃ :=
    (countTarget_compileRoutedAux A O_dec R₀ qD (le_refl qD)).trans
      (sum_countP_three_eq_total A h12 h13 h23)
  let hcnt : countTarget steps =
      totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃ :=
    (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans
      (sum_countP_three_eq_total A h12 h13 h23)
  have hrun :
      runQAlgBitVec (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec) Hjoint =
        ancillaEmbed (Sum.inl x₁₀) (0#m)
          (purifiedFinalState A (mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃) O_dec) := by
    unfold runQAlgBitVec runQAlgWith stateBeforeQueryWith
    rw [← runSeqAux_eq_stateBeforeQueryWithAux]
    change runSeqAux (fun k => foldUnitaries (compileRoutedAux A O_dec R₀ qD (le_refl qD))
          (k.cast (by rw [hcnt₀])))
        (bitVecXorOracle Hjoint) (ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A))
        (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃)
        (le_refl _) = _
    have hcast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
        (V : Fin (q₁ + 1) → (QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) →ₗ[ℂ]
          QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃)))
        (O ψ), runSeqAux (fun k : Fin (q₂ + 1) => V (k.cast (by rw [hq]))) O ψ q₂ (le_refl q₂) =
          runSeqAux V O ψ q₁ (le_refl q₁) := by
      intro q₁ q₂ hq; subst hq; intros; rfl
    rw [show (fun k : Fin (totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ +
            totalQueryCount A.sched i₃ + 1) =>
          foldUnitaries (compileRoutedAux A O_dec R₀ qD (le_refl qD)) (k.cast (by rw [hcnt₀]))) =
        fun k => foldUnitaries steps (k.cast (by rw [hcnt])) from
        funext fun k => foldUnitaries_cast_eq' hsteps hcnt₀ hcnt k,
      hcast hcnt (foldUnitaries steps), runSeqAux_foldUnitaries_eq_runFlat]
    exact runFlat_compileRoutedAux A O_dec R qD (le_refl qD)
  rw [hrun, projectThreeOutProj, measProb, liftRight2_ancillaEmbed, norm_ancillaEmbed]
  exact measProb_purified_eq_interactiveProb A (mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃) O_dec

/-- **Simultaneous 3-oracle compressed execution (`runInteractiveCompressed`).** Runs `A`
simultaneously against a single `compO m` on `DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m`. -/
noncomputable def runInteractiveCompressed :=
  runCompAlg (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)

/-- **Simultaneous 3-Oracle Compressed-Oracle Purification Equivalence.** Measuring
`liftAdvOp (projectThreeOutProj ...)` on `runInteractiveCompressed` equals averaging
`interactiveProb` uniformly over all triples `(H₁, H₂, H₃)`. -/
theorem interactive_compressed3_equiv_uniform :
    measProb (liftAdvOp (projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec))
        (runInteractiveCompressed A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec) =
      (∑ H₁ : dom i₁ → BitVec (outBits i₁),
        ∑ H₂ : dom i₂ → BitVec (outBits i₂),
          ∑ H₃ : dom i₃ → BitVec (outBits i₃),
            interactiveProb A (mergeTables3 i₁ i₂ i₃ H_rest3 H₁ H₂ H₃) O_dec) /
        ((Fintype.card (dom i₁ → BitVec (outBits i₁)) : ℝ) *
         (Fintype.card (dom i₂ → BitVec (outBits i₂)) : ℝ) *
         (Fintype.card (dom i₃ → BitVec (outBits i₃)) : ℝ)) := by
  unfold runInteractiveCompressed
  rw [compressed_oracle_equiv_uniform]
  let e1 : BitVec (outBits i₁) ≃ BitVec m := h1 ▸ Equiv.refl _
  let e2 : BitVec (outBits i₂) ≃ BitVec m := h2 ▸ Equiv.refl _
  let e3 : BitVec (outBits i₃) ≃ BitVec m := h3 ▸ Equiv.refl _
  let eAll : (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) ≃
      (dom i₁ → BitVec (outBits i₁)) × (dom i₂ → BitVec (outBits i₂)) ×
        (dom i₃ → BitVec (outBits i₃)) :=
    (compDom3TableEquiv (dom i₁) (dom i₂) (dom i₃) m).trans
      ((Equiv.arrowCongr (Equiv.refl _) e1.symm).prodCongr
        ((Equiv.arrowCongr (Equiv.refl _) e2.symm).prodCongr
          (Equiv.arrowCongr (Equiv.refl _) e3.symm)))
  have heAll_symm : ∀ (H₁ : dom i₁ → BitVec (outBits i₁))
      (H₂ : dom i₂ → BitVec (outBits i₂)) (H₃ : dom i₃ → BitVec (outBits i₃)),
      eAll.symm (H₁, H₂, H₃) =
        Sum.elim (fun x => h1 ▸ H₁ x) (Sum.elim (fun x => h2 ▸ H₂ x) (fun x => h3 ▸ H₃ x)) := by
    have hcast : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (v : BitVec n₁),
        (hn ▸ Equiv.refl (BitVec n₁) : BitVec n₁ ≃ BitVec n₂) v = hn ▸ v := by
      intro n₁ n₂ hn v; subst hn; rfl
    intro H₁ H₂ H₃; funext x
    rcases x with x | (x | x)
    · exact hcast h1 (H₁ x)
    · exact hcast h2 (H₂ x)
    · exact hcast h3 (H₃ x)
  have hcard :
      (Fintype.card (CompDom3 (dom i₁) (dom i₂) (dom i₃) → BitVec m) : ℝ) =
        (Fintype.card (dom i₁ → BitVec (outBits i₁)) : ℝ) *
        (Fintype.card (dom i₂ → BitVec (outBits i₂)) : ℝ) *
        (Fintype.card (dom i₃ → BitVec (outBits i₃)) : ℝ) := by
    rw [Fintype.card_congr eAll]
    simp only [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard]; congr 1
  rw [Fintype.sum_equiv eAll _
    (fun t => measProb (projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec)
      (runQAlgBitVec (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)
        (eAll.symm t)))
    (fun H => by simp only [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H₂ _ => Finset.sum_congr rfl fun H₃ _ => ?_
  rw [heAll_symm]
  exact measProb_projectToThreeOracles_eq_interactiveProb A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
    O_dec H₁ H₂ H₃

/-! ## Exact flat compressed execution for tight per-slice bounds -/

/-- Execute a flat circuit on the compressed-oracle Hilbert space using `liftAdvOp` and `compO m`. -/
noncomputable def runFlatComp {X Z : Type*} [DecidableEq X] {m : ℕ} :
    List (FlatStep (X × BitVec m × Z)) →
      QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m)
  | [] => LinearMap.id
  | .fixedU U :: rest => (runFlatComp rest).comp (liftAdvOp U)
  | .targetOracle :: rest => (runFlatComp rest).comp (compO m)

/-- `runFlatComp` turns list append into reversed composition. -/
@[simp] theorem runFlatComp_append {X Z : Type*} [DecidableEq X] {m : ℕ}
    (l₁ l₂ : List (FlatStep (X × BitVec m × Z))) :
    runFlatComp (m := m) (l₁ ++ l₂) = (runFlatComp (m := m) l₂).comp (runFlatComp (m := m) l₁) := by
  induction l₁ with
  | nil => simp [runFlatComp]
  | cons s rest ih => cases s <;> simp [runFlatComp, ih, LinearMap.comp_assoc]

/-- Running `runFlatComp` matches `runSeqAux` on `liftAdvOp ∘ foldUnitaries`. -/
theorem runFlatComp_eq_runSeqAux {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ} :
    ∀ (steps : List (FlatStep (X × BitVec m × Z))) (init : QState (X × BitVec m × Z × DB X m)),
      runFlatComp (m := m) steps init =
        runSeqAux (fun k => liftAdvOp (foldUnitaries steps k)) (compO m) init
          (countTarget steps) (le_refl _)
  | [], _ => rfl
  | .fixedU U :: rest, init => by
    have hpre :
        runSeqAux (fun k => liftAdvOp (foldUnitaries (.fixedU U :: rest) k)) (compO m) init
            (countTarget (.fixedU U :: rest)) (le_refl _) =
          runSeqAux (fun k => liftAdvOp (foldUnitaries rest k)) (compO m) (liftAdvOp U init)
            (countTarget rest) (le_refl _) := by
      have haux : ∀ (V : Fin (countTarget rest + 1) → _) (n : ℕ) (hn : n ≤ countTarget rest),
          runSeqAux (fun k => liftAdvOp (if k.val = 0 then (V 0).comp U else V k)) (compO m)
              init n hn =
            runSeqAux (fun k => liftAdvOp (V k)) (compO m) (liftAdvOp U init) n hn := by
        intro V n; induction n with
        | zero =>
          intro _
          change liftAdvOp ((V 0).comp U) init = liftAdvOp (V 0) (liftAdvOp U init)
          ext ⟨x, y, z, D⟩; rfl
        | succ n ih =>
          intro hn
          simp only [runSeqAux, Nat.succ_ne_zero, ↓reduceIte]
          rw [ih (Nat.le_of_succ_le hn)]
      exact haux (foldUnitaries rest) (countTarget rest) (le_refl _)
    exact (runFlatComp_eq_runSeqAux rest (liftAdvOp U init)).trans hpre.symm
  | .targetOracle :: rest, init => by
    have hpre :
        runSeqAux (fun k => liftAdvOp (foldUnitaries (.targetOracle :: rest) k)) (compO m) init
            (countTarget (.targetOracle :: rest)) (le_refl _) =
          runSeqAux (fun k => liftAdvOp (foldUnitaries rest k)) (compO m) (compO m init)
            (countTarget rest) (le_refl _) := by
      have haux : ∀ (V : Fin (countTarget rest + 1) → _) (n : ℕ) (hn : n ≤ countTarget rest),
          runSeqAux (fun k : Fin (countTarget rest + 2) =>
            liftAdvOp (if k.val = 0 then LinearMap.id
              else V ⟨k.val - 1, by have hk := k.isLt; omega⟩))
            (compO m) init (n + 1) (Nat.succ_le_succ hn) =
          runSeqAux (fun k => liftAdvOp (V k)) (compO m) (compO m init) n hn := by
        intro V n; induction n with
        | zero =>
          intro _
          change liftAdvOp (V 0) (compO m (liftAdvOp LinearMap.id init)) =
            liftAdvOp (V 0) (compO m init)
          have hid : liftAdvOp (m := m) (LinearMap.id : QState (X × BitVec m × Z) →ₗ[ℂ] _) init =
              init := by ext ⟨x, y, z, D⟩; rfl
          rw [hid]
        | succ n ih =>
          intro hn
          simp only [runSeqAux, Nat.succ_ne_zero, ↓reduceIte]
          exact congrArg (fun v => liftAdvOp (V ⟨n + 1, Nat.lt_succ_of_le hn⟩) (compO m v))
            (ih (Nat.le_of_succ_le hn))
      exact haux (foldUnitaries rest) (countTarget rest) (le_refl _)
    exact (runFlatComp_eq_runSeqAux rest (compO m init)).trans hpre.symm

private theorem runSeqAux_liftAdvOp_eq_purifiedStateAux {X Z : Type*} [Fintype X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (O init) :
    ∀ (n : ℕ) (hn : n ≤ q),
      runSeqAux (fun k => liftAdvOp (A.step k)) O init n hn = purifiedStateAux A O init n hn
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [runSeqAux, purifiedStateAux]
    rw [runSeqAux_liftAdvOp_eq_purifiedStateAux A O init n (Nat.le_of_succ_le hn)]

/-- `runInteractiveCompressed` equals `runFlatComp` applied to `compileRoutedAux`. -/
theorem runInteractiveCompressed_eq_runFlatComp :
    let R := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
      (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
    runInteractiveCompressed A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec =
      runFlatComp (m := m) (compileRoutedAux A O_dec R qD (le_refl qD))
        (compInitState (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)) := by
  intro R
  let steps := compileRoutedAux A O_dec R qD (le_refl qD)
  let hcnt : countTarget steps =
      totalQueryCount A.sched i₁ + totalQueryCount A.sched i₂ + totalQueryCount A.sched i₃ :=
    (countTarget_compileRoutedAux A O_dec R qD (le_refl qD)).trans
      (sum_countP_three_eq_total A h12 h13 h23)
  let init := compInitState (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)
  change purifiedStateAux (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)
      (compO m) init _ (le_refl _) = runFlatComp (m := m) steps init
  rw [← runSeqAux_liftAdvOp_eq_purifiedStateAux, runFlatComp_eq_runSeqAux]
  change runSeqAux (fun k => liftAdvOp (foldUnitaries steps (k.cast (by rw [hcnt]))))
      (compO m) init _ (le_refl _) = _
  have hcast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
      (V : Fin (q₁ + 1) → (QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) →ₗ[ℂ]
        QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃))),
      runSeqAux (fun k : Fin (q₂ + 1) => liftAdvOp (V (k.cast (by rw [hq]))))
          (compO m) init q₂ (le_refl q₂) =
        runSeqAux (fun k => liftAdvOp (V k)) (compO m) init q₁ (le_refl q₁) := by
    intro q₁ q₂ hq; subst hq; intros; rfl
  exact hcast hcnt (foldUnitaries steps)

/-- Invariant for tight per-slice collision induction along `compileRoutedAux` on `CompDom3`. -/
private structure SliceCollInv {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (ψ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m))
    (cnt kMax : ℕ) : Prop where
  clean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ (a, b, s, D) = 0
  norm_eq : ‖ψ‖ = 1
  supp : dbSliceSupportLe emb cnt ψ
  coll_le : ‖dbSliceCollProj emb ψ‖ ≤
    2 * Real.sqrt 2 * (cnt : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ))

omit [DecidableEq W] [DecidableEq Q] in
private theorem sliceCollInv_liftRight2 {S : Type*} [Fintype S] [DecidableEq S]
    {emb : S → CompDom3 (dom i₁) (dom i₂) (dom i₃)} {ψ} {cnt kMax : ℕ}
    (x₁₀ : dom i₁)
    (hI : SliceCollInv (dom := dom) (outBits := outBits) (W := W) (Q := Q) (qD := qD)
      (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀) emb ψ cnt kMax)
    {U : QState (PurifiedReg dom outBits W Q qD) →ₗ[ℂ] QState (PurifiedReg dom outBits W Q qD)}
    (hU : IsUnitary U) :
    SliceCollInv (dom := dom) (outBits := outBits) (W := W) (Q := Q) (qD := qD)
      (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀)
      emb (liftAdvOp (liftRight2 U) ψ) cnt kMax where
  clean a b s D ha := by
    rw [liftAdvOp_apply]
    change U (WithLp.toLp 2 fun p' => ψ (a, b, p', D)) s = 0
    have hz : (WithLp.toLp 2 fun p' => ψ (a, b, p', D)) = 0 := by
      ext p'; exact hI.clean a b p' D ha
    rw [hz, map_zero]; rfl
  norm_eq := by rw [(liftAdvOp_isUnitary (liftRight2_isUnitary hU)).norm_eq, hI.norm_eq]
  supp := liftAdvOp_dbSliceSupportLe emb (liftRight2 U) hI.supp
  coll_le := by
    rw [show dbSliceCollProj emb (liftAdvOp (liftRight2 U) ψ) =
        liftAdvOp (liftRight2 U) (dbSliceCollProj emb ψ) from liftAdvOp_comm_dbPropProj _ _ _,
      (liftAdvOp_isUnitary (liftRight2_isUnitary hU)).norm_eq]
    exact hI.coll_le

omit [Fintype ι] [(j : ι) → Fintype (dom j)] [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] in
private theorem routeOracleTo3_compO_restores_clean (x₁₀ : dom i₁) (k : ι) (hk : outBits k = m)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    (φ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m))
    (hclean : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → φ (a, b, s, D) = 0) :
    ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) →
      liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj)
        (compO m (liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k hk x₁₀ inj) φ)) (a, b, s, D) = 0 := by
  subst hk
  intro a b ⟨⟨reg, w⟩, rc⟩ D ha
  rw [liftAdvOp_apply]
  set a' := swapVal (Sum.inl x₁₀) (inj (reg k).1) a
  set b' := (reg k).2
  set reg' := Function.update reg k ((reg k).1, b)
  change compOLocal (outBits k) (WithLp.toLp 2 fun p =>
    liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k rfl x₁₀ inj) φ
      (a', p.1, ((reg', w), rc), Function.update D a' p.2)) (b', D a') = 0
  have hz : (WithLp.toLp 2 fun p : BitVec (outBits k) × Option (BitVec (outBits k)) =>
      liftAdvOp (routeOracleTo3 i₁ i₂ i₃ k rfl x₁₀ inj) φ
        (a', p.1, ((reg', w), rc), Function.update D a' p.2)) = 0 := by
    ext ⟨y, d⟩
    rw [liftAdvOp_apply]
    change φ (swapVal (Sum.inl x₁₀) (inj (reg' k).1) a', (reg' k).2,
      ((Function.update reg' k ((reg' k).1, y), w), rc), Function.update D a' d) = 0
    have hregk : reg' k = ((reg k).1, b) := Function.update_self k _ reg
    rw [hregk]
    dsimp only [a']
    rw [swapVal_involutive]
    exact hclean a b _ _ ha
  rw [hz, map_zero]; rfl

omit [DecidableEq W] [DecidableEq Q] in
private theorem sliceCollInv_routed_step {S : Type*} [Fintype S] [DecidableEq S]
    {emb : S → CompDom3 (dom i₁) (dom i₂) (dom i₃)} (hemb : Function.Injective emb)
    {ψ} {cnt kMax : ℕ}
    (hI : SliceCollInv (dom := dom) (outBits := outBits) (W := W) (Q := Q) (qD := qD)
      (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀) emb ψ cnt kMax)
    (k : ι) (hk : outBits k = m)
    (inj : dom k → CompDom3 (dom i₁) (dom i₂) (dom i₃)) :
    let rU := routeOracleTo3 (W := W) (Q := Q) (qD := qD) i₁ i₂ i₃ k hk x₁₀ inj
    let ψ' := runFlatComp (m := m) [.fixedU rU, .targetOracle, .fixedU rU] ψ
    ((∀ s x, emb s ≠ inj x) →
      SliceCollInv (dom := dom) (outBits := outBits) (W := W) (Q := Q) (qD := qD)
        (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀) emb ψ' cnt kMax) ∧
    (cnt < kMax →
      SliceCollInv (dom := dom) (outBits := outBits) (W := W) (Q := Q) (qD := qD)
        (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀) emb ψ' (cnt + 1) kMax) := by
  intro rU ψ'
  have hrU : IsUnitary rU := routeOracleTo3_isUnitary _ _ _ _ _ _ _
  have hL : IsUnitary (liftAdvOp (m := m) rU) := liftAdvOp_isUnitary hrU
  have hnorm : ‖ψ'‖ = 1 := by
    change ‖liftAdvOp rU (compO m (liftAdvOp rU ψ))‖ = 1
    rw [hL.norm_eq, (compO_isUnitary m).norm_eq, hL.norm_eq, hI.norm_eq]
  have hclean' : ∀ a b s D, (a ≠ Sum.inl x₁₀ ∨ b ≠ 0#m) → ψ' (a, b, s, D) = 0 :=
    routeOracleTo3_compO_restores_clean (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (qD := qD) (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) x₁₀ k hk inj ψ hI.clean
  refine ⟨fun hdisj => ?_, fun hlt => ?_⟩
  · have hout := routeOracleTo3_queryOutsideSlice i₁ i₂ i₃ k hk x₁₀ inj emb hdisj ψ hI.clean
    refine ⟨hclean', hnorm,
      liftAdvOp_dbSliceSupportLe emb rU
        (compO_dbSliceSupportLe_of_outside emb (liftAdvOp_dbSliceSupportLe emb rU hI.supp) hout),
      ?_⟩
    change ‖dbSliceCollProj emb (liftAdvOp rU (compO m (liftAdvOp rU ψ)))‖ ≤ _
    rw [show dbSliceCollProj emb (liftAdvOp rU (compO m (liftAdvOp rU ψ))) =
          liftAdvOp rU (dbSliceCollProj emb (compO m (liftAdvOp rU ψ))) from
          liftAdvOp_comm_dbPropProj _ _ _,
      hL.norm_eq, dbSliceCollProj_compO_comm_of_outside emb hout,
      (compO_isUnitary m).norm_eq,
      show dbSliceCollProj emb (liftAdvOp rU ψ) = liftAdvOp rU (dbSliceCollProj emb ψ) from
          liftAdvOp_comm_dbPropProj _ _ _,
      hL.norm_eq]
    exact hI.coll_le
  · refine ⟨hclean', hnorm,
      liftAdvOp_dbSliceSupportLe emb rU
        (compO_dbSliceSupportLe hemb (liftAdvOp_dbSliceSupportLe emb rU hI.supp)),
      ?_⟩
    set φ := liftAdvOp (m := m) rU ψ
    have hcomm := commutator_sliceCollision_bound hemb (liftAdvOp_dbSliceSupportLe emb rU hI.supp)
    rw [hL.norm_eq, hI.norm_eq, mul_one] at hcomm
    have hmono : Real.sqrt ((cnt : ℝ) / (2 ^ m : ℝ)) ≤
        Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) := by
      gcongr
    have hcomm' : ‖dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ)‖ ≤
        2 * Real.sqrt 2 * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) :=
      hcomm.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    change ‖dbSliceCollProj emb (liftAdvOp rU (compO m φ))‖ ≤ _
    rw [show dbSliceCollProj emb (liftAdvOp rU (compO m φ)) =
          liftAdvOp rU (dbSliceCollProj emb (compO m φ)) from
          liftAdvOp_comm_dbPropProj _ _ _, hL.norm_eq]
    calc ‖dbSliceCollProj emb (compO m φ)‖
        = ‖compO m (dbSliceCollProj emb φ) +
            (dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ))‖ :=
          by congr 1; abel
      _ ≤ ‖compO m (dbSliceCollProj emb φ)‖ +
          ‖dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ)‖ :=
          norm_add_le _ _
      _ = ‖dbSliceCollProj emb ψ‖ +
          ‖dbSliceCollProj emb (compO m φ) - compO m (dbSliceCollProj emb φ)‖ := by
          rw [(compO_isUnitary m).norm_eq,
            show dbSliceCollProj emb φ = liftAdvOp rU (dbSliceCollProj emb ψ) from
              liftAdvOp_comm_dbPropProj _ _ _, hL.norm_eq]
      _ ≤ 2 * Real.sqrt 2 * (cnt : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) +
          2 * Real.sqrt 2 * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) :=
          add_le_add hI.coll_le hcomm'
      _ = 2 * Real.sqrt 2 * ((cnt + 1 : ℕ) : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ)) := by
          push_cast; ring

/-- Generic tight collision bound for any of the three slices of `runInteractiveCompressed`. -/
private theorem interactive_compressed3_slice_coll_prob_le {S : Type*} [Fintype S] [DecidableEq S]
    (emb : S → CompDom3 (dom i₁) (dom i₂) (dom i₃)) (hemb : Function.Injective emb)
    (target : ι) (htgt : target = i₁ ∨ target = i₂ ∨ target = i₃)
    (hdisj : ∀ j, j ≠ target →
      (j = i₁ → ∀ s x, emb s ≠ Sum.inl x) ∧
      (j = i₂ → ∀ s x, emb s ≠ Sum.inr (Sum.inl x)) ∧
      (j = i₃ → ∀ s x, emb s ≠ Sum.inr (Sum.inr x))) :
    measProb (dbSliceCollProj emb)
        (runInteractiveCompressed A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec) ≤
      8 * (totalQueryCount A.sched target : ℝ) ^ 3 / (2 ^ m : ℝ) := by
  let R := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
    (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
  set kMax := totalQueryCount A.sched target
  let Inv := fun ψ cnt =>
    SliceCollInv (dom := dom) (outBits := outBits) (W := W) (Q := Q) (qD := qD)
      (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀) emb ψ cnt kMax
  have hstep : ∀ j ψ cnt, Inv ψ cnt → cnt + (if j = target then 1 else 0) ≤ kMax →
      Inv (runFlatComp (m := m) (R.stepOf j) ψ) (cnt + (if j = target then 1 else 0)) := by
    intro j ψ cnt hI hle
    dsimp only [R, threeOracleRouter]
    by_cases hj1 : j = i₁
    · subst hj1; simp only [↓reduceDIte]
      have hs := sliceCollInv_routed_step (i₁ := j) (i₂ := i₂) (i₃ := i₃) (x₁₀ := x₁₀)
        hemb hI j h1 Sum.inl
      by_cases ht : j = target
      · simp only [ht, ↓reduceIte] at hle ⊢; exact hs.2 (by omega)
      · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 ((hdisj j ht).1 rfl)
    · by_cases hj2 : j = i₂
      · subst hj2; simp only [h12.symm, ↓reduceDIte]
        have hs := sliceCollInv_routed_step (i₁ := i₁) (i₂ := j) (i₃ := i₃) (x₁₀ := x₁₀)
          hemb hI j h2 (Sum.inr ∘ Sum.inl)
        by_cases ht : j = target
        · simp only [ht, ↓reduceIte] at hle ⊢; exact hs.2 (by omega)
        · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 ((hdisj j ht).2.1 rfl)
      · by_cases hj3 : j = i₃
        · subst hj3; simp only [h13.symm, h23.symm, ↓reduceDIte]
          have hs := sliceCollInv_routed_step (i₁ := i₁) (i₂ := i₂) (i₃ := j) (x₁₀ := x₁₀)
            hemb hI j h3 (Sum.inr ∘ Sum.inr)
          by_cases ht : j = target
          · simp only [ht, ↓reduceIte] at hle ⊢; exact hs.2 (by omega)
          · simp only [ht, ↓reduceIte, add_zero]; exact hs.1 ((hdisj j ht).2.2 rfl)
        · have ht : j ≠ target := by rcases htgt with rfl | rfl | rfl <;> assumption
          simp only [hj1, hj2, hj3, ht, ↓reduceDIte, ↓reduceIte, add_zero]
          exact sliceCollInv_liftRight2 x₁₀ hI (liftLeft_isUnitary (multiXorOracle_isUnitary _ _))
  have hblk : ∀ r n (hn : n ≤ (A.sched r).length) ψ cnt, Inv ψ cnt →
      cnt + ((A.sched r).take n).count target ≤ kMax →
      Inv (runFlatComp (m := m) (compileBlockRoutedAux A O_dec R r n hn) ψ)
        (cnt + ((A.sched r).take n).count target) := by
    intro r n; induction n with
    | zero =>
      intro _ ψ cnt hI _
      simpa [compileBlockRoutedAux, runFlatComp, R, threeOracleRouter] using
        sliceCollInv_liftRight2 x₁₀ hI (ctrlBlockUnitary_isUnitary A O_dec r _)
    | succ n ih =>
      intro hn ψ cnt hI hle
      have htake : (A.sched r).take (n + 1) = (A.sched r).take n ++ [(A.sched r)[n]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hn]; rfl
      have hcnt_eq : ((A.sched r).take (n + 1)).count target =
          ((A.sched r).take n).count target + (if (A.sched r)[n] = target then 1 else 0) := by
        rw [htake, List.count_append, List.count_singleton]
        by_cases h : (A.sched r)[n] = target <;> simp [h]
      rw [hcnt_eq] at hle ⊢
      have h1 := ih (Nat.le_of_succ_le hn) ψ cnt hI (by omega)
      have h2 := hstep (A.sched r)[n] _ _ h1 (by omega)
      have h3 := sliceCollInv_liftRight2 x₁₀ h2
        (ctrlBlockUnitary_isUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩)
      simp only [compileBlockRoutedAux, runFlatComp_append, LinearMap.comp_apply, runFlatComp,
        LinearMap.id_comp]
      change SliceCollInv x₁₀ emb
        (liftAdvOp (liftRight2 (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
          (runFlatComp (R.stepOf (A.sched r)[n])
            (runFlatComp (compileBlockRoutedAux A O_dec R r n (Nat.le_of_succ_le hn)) ψ)))
        (cnt + (((A.sched r).take n).count target + if (A.sched r)[n] = target then 1 else 0)) kMax
      rw [← add_assoc]
      exact h3
  have hall : ∀ r (hr : r ≤ qD) ψ cnt, Inv ψ cnt →
      cnt + (∑ k : Fin (r + 1),
        (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count target) ≤ kMax →
      Inv (runFlatComp (m := m) (compileRoutedAux A O_dec R r hr) ψ)
        (cnt + (∑ k : Fin (r + 1),
          (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count target)) := by
    intro r; induction r with
    | zero =>
      intro _ ψ cnt hI hle
      simpa [compileRoutedAux, compileBlockRouted, List.take_length] using
        hblk ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) ψ cnt hI (by simpa [List.take_length] using hle)
    | succ r ih =>
      intro hr ψ cnt hI hle
      have hsum_eq :
          (∑ k : Fin (r + 2),
            (A.sched ⟨k.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.isLt) hr)⟩).count target) =
          (∑ k : Fin (r + 1),
            (A.sched ⟨k.val, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt_succ k.isLt) (Nat.le_of_succ_le hr))⟩).count target) +
          (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count target :=
        Fin.sum_univ_castSucc _
      rw [hsum_eq] at hle ⊢
      have h1 := ih (Nat.le_of_succ_le hr) ψ cnt hI (by omega)
      have h2 := sliceCollInv_liftRight2 x₁₀ h1
        (recordQueryUnitary_isUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩)
      have h3 := hblk ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _) _ _ h2
        (by rw [List.take_length]; omega)
      simp only [compileRoutedAux, runFlatComp_append, LinearMap.comp_apply, runFlatComp,
        LinearMap.id_comp, compileBlockRouted]
      simp only [List.take_length] at h3
      change Inv
        (runFlatComp (compileBlockRoutedAux A O_dec R ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _))
          (liftAdvOp (liftRight2 (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩))
            (runFlatComp (compileRoutedAux A O_dec R r (Nat.le_of_succ_le hr)) ψ)))
        (cnt + ((∑ k : Fin (r + 1),
          (A.sched ⟨k.val, Nat.lt_succ_of_le
            (Nat.le_trans (Nat.le_of_lt_succ k.isLt) (Nat.le_of_succ_le hr))⟩).count target) +
          (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count target))
      rw [← add_assoc]
      exact h3
  have hinit : Inv
      (compInitState (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)) 0 := by
    refine ⟨?_, norm_compInitState _, ?_, ?_⟩
    · intro a b s D ha
      simp only [compInitState, tensorDB_apply]
      have : ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A) (a, b, s) = 0 := by
        change (if a = Sum.inl x₁₀ ∧ b = 0#m then purifiedInit A s else 0) = 0
        rcases ha with ha | hb
        · simp [ha]
        · simp [hb]
      change ancillaEmbed (Sum.inl x₁₀) (0#m) (purifiedInit A) (a, b, s) * _ = 0
      simp [this]
    · intro x y z D hD
      have hne : emptyDB _ m ≠ D := fun h => by subst h; simp at hD
      simp [compInitState, QState.basis, EuclideanSpace.single, hne]
    · have hzero : dbSliceCollProj emb
          (compInitState (projectToThreeOracles A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)) = 0 := by
        ext ⟨x, y, z, D⟩
        by_cases hD : dbHasSliceCollision emb D
        · have hne : emptyDB _ m ≠ D := fun h => by
            subst h; rcases hD with ⟨_, _, _, _, h1, _⟩; cases h1
          change (if dbHasSliceCollision emb D then _ * QState.basis (emptyDB _ m) D else 0) = 0
          simp [hD, QState.basis, EuclideanSpace.single, hne]
        · change (if dbHasSliceCollision emb D then _ else 0) = 0; simp [hD]
      rw [hzero, norm_zero]; positivity
  have hfinal := hall qD (le_refl qD) _ 0 hinit (by simp [kMax, totalQueryCount])
  rw [runInteractiveCompressed_eq_runFlatComp]
  have hle := hfinal.coll_le
  simp only [zero_add] at hle
  calc measProb (dbSliceCollProj emb) _
      ≤ (2 * Real.sqrt 2 * (kMax : ℝ) * Real.sqrt ((kMax : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 8 * (kMax : ℝ) ^ 3 / (2 ^ m : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring

/-- **Tight collision bound on slice `1` (`.inl`, `H_ct`)** of the single `CompDom3` state. -/
theorem interactive_compressed3_coll1_prob_le :
    measProb (dbSliceCollProj Sum.inl)
        (runInteractiveCompressed A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec) ≤
      8 * (totalQueryCount A.sched i₁ : ℝ) ^ 3 / (2 ^ m : ℝ) :=
  interactive_compressed3_slice_coll_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec
    Sum.inl Sum.inl_injective i₁ (Or.inl rfl)
    fun j hj => ⟨fun h => absurd h hj, fun _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- **Tight collision bound on slice `2` (`.inr ∘ .inl`, `H_pk`)** of the single `CompDom3` state. -/
theorem interactive_compressed3_coll2_prob_le :
    measProb (dbSliceCollProj (Sum.inr ∘ Sum.inl))
        (runInteractiveCompressed A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec) ≤
      8 * (totalQueryCount A.sched i₂ : ℝ) ^ 3 / (2 ^ m : ℝ) :=
  interactive_compressed3_slice_coll_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec
    (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective) i₂ (Or.inr (Or.inl rfl))
    fun j hj => ⟨fun _ _ _ => by simp, fun h => absurd h hj, fun _ _ _ => by simp⟩

/-- **Simultaneous joint no-collision projection bound (`hCollStep` discharged internally).**
Projecting `runInteractiveCompressed` onto the subspace free of collisions in both slice `1`
(`H_ct`) and slice `2` (`H_pk`) disturbs the output probability by at most
`8 * q₁ ^ 3 / 2 ^ m + 8 * q₂ ^ 3 / 2 ^ m` with zero extra hypotheses. -/
theorem interactive_compressed3_noColl_proj_prob_le :
    let ψ := runInteractiveCompressed A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec
    let P := liftAdvOp (m := m) (projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec)
    let Q := dbSliceCollOrProj (Z := PurifiedReg dom outBits W Q qD) (m := m)
      (Sum.inl : dom i₁ → CompDom3 (dom i₁) (dom i₂) (dom i₃))
      (Sum.inr ∘ Sum.inl : dom i₂ → CompDom3 (dom i₁) (dom i₂) (dom i₃))
    |measProb P ψ - measProb P (ψ - Q ψ)| ≤
      8 * (totalQueryCount A.sched i₁ : ℝ) ^ 3 / (2 ^ m : ℝ) +
      8 * (totalQueryCount A.sched i₂ : ℝ) ^ 3 / (2 ^ m : ℝ) :=
  (noColl_or_proj_disturb_le Sum.inl (Sum.inr ∘ Sum.inl)
    (projectThreeOutProj_isProj (m := m) A i₁ i₂ i₃ O_dec) _).trans
    (add_le_add
      (interactive_compressed3_coll1_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec)
      (interactive_compressed3_coll2_prob_le A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec))

/-- Compile the interactive suffix strictly after round `start` targeting `CompDom3`. -/
def compileSuffix3FromAux (start : ℕ) (_hstart : start ≤ qD) :
    List (FlatStep (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃)) :=
  if hlt : start < qD then
    let R := threeOracleRouter (W := W) (Q := Q) (qD := qD) h12 h13 h23 h1 h2 h3 x₁₀ H_rest3
      (fun _ => 0#(outBits i₁)) (fun _ => 0#(outBits i₂)) (fun _ => 0#(outBits i₃))
    [.fixedU (liftRight2 (recordQueryUnitary (A.queryExtract ⟨start, hlt⟩) ⟨start, hlt⟩))] ++
      compileBlockRouted A O_dec R ⟨start + 1, Nat.lt_succ_of_le hlt⟩ ++
      compileSuffix3FromAux (start + 1) hlt
  else []
termination_by qD - start

/-- Every `.fixedU` in `compileSuffix3FromAux` is unitary. -/
theorem compileSuffix3FromAux_isUnitary (start : ℕ) (hstart : start ≤ qD) :
    ∀ U, FlatStep.fixedU U ∈ compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec
        start hstart → IsUnitary U := by
  intro U hU; unfold compileSuffix3FromAux at hU
  split_ifs at hU with hlt
  · simp only [List.mem_append, List.mem_singleton, FlatStep.fixedU.injEq] at hU
    rcases hU with (hrec | hblk) | hsuf
    · subst hrec; exact liftRight2_isUnitary (recordQueryUnitary_isUnitary _ _)
    · exact compileBlockRoutedAux_isUnitary A O_dec _ _ _ _ U hblk
    · exact compileSuffix3FromAux_isUnitary (start + 1) hlt U hsuf
  · cases hU
termination_by qD - start

/-- Number of `CompDom3` queries strictly after round `start`. -/
def suffix3QueryCount (start : ℕ) (hstart : start ≤ qD) : ℕ :=
  countTarget (compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart)

/-- Folded unitary transition sequence for the 3-oracle suffix strictly after round `start`. -/
def projectSuffix3Steps (start : ℕ) (hstart : start ≤ qD) :
    Fin (suffix3QueryCount A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart + 1) →
      (QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃) →ₗ[ℂ]
        QState (ThreeOracleState dom outBits W Q qD m i₁ i₂ i₃)) :=
  foldUnitaries (compileSuffix3FromAux A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart)

/-- Every transition in `projectSuffix3Steps` is unitary. -/
theorem projectSuffix3Steps_isUnitary (start : ℕ) (hstart : start ≤ qD) :
    ∀ k, IsUnitary (projectSuffix3Steps A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart k) :=
  foldUnitaries_isUnitary _
    (compileSuffix3FromAux_isUnitary A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart)

/-- **DFMS22 Online Extraction Disturbance on the `.inr ∘ .inr` slice of `CompDom3`.** Reuses
`CompressedOracle.online_extract_error_bound` verbatim with `liftSliceRel (Sum.inr ∘ Sum.inr) R`. -/
theorem interactive_compressed3_slice3_extract_error_bound
    (start : ℕ) (hstart : start ≤ qD)
    (R : dom i₃ → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ s : dom i₃, (Finset.univ.filter (R s)).card ≤ Γ_R)
    {ψ : QState (CompDom3 (dom i₁) (dom i₂) (dom i₃) × BitVec m ×
      PurifiedReg dom outBits W Q qD × DB (CompDom3 (dom i₁) (dom i₂) (dom i₃)) m)}
    (hψ : ‖ψ‖ ≤ 1) :
    let step := projectSuffix3Steps A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart
    let P := projectThreeOutProj (m := m) A i₁ i₂ i₃ O_dec
    let Q_R := dbSliceRelProj (Z := PurifiedReg dom outBits W Q qD)
      (Sum.inr ∘ Sum.inr : dom i₃ → CompDom3 (dom i₁) (dom i₂) (dom i₃)) R
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (Q_R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - Q_R ψ)))| ≤
      8 * (suffix3QueryCount A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) :=
  online_extract_error_bound _
    (projectSuffix3Steps_isUnitary A h12 h13 h23 h1 h2 h3 x₁₀ H_rest3 O_dec start hstart)
    (liftSliceRel (Sum.inr ∘ Sum.inr) R) Γ_R
    (liftSliceRel_fiber_card_le (Sum.inr_injective.comp Sum.inr_injective) R Γ_R hΓ)
    (projectThreeOutProj_isProj (m := m) A i₁ i₂ i₃ O_dec) hψ

/-- Summing per-round DFMS22 extraction disturbance across all `qD` classical rounds fits strictly
inside `gammaSpreadError qD qFO γ`. -/
theorem sum_fo_extract_disturbance_le_gammaSpreadError {qFO γ : ℕ}
    (qSuf : Fin qD → ℕ) (hq : ∀ r : Fin qD, qSuf r ≤ qFO) :
    ∑ r : Fin qD, 8 * (qSuf r : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ ≤
      gammaSpreadError qD qFO γ := by
  have h1 : ∑ r : Fin qD, 8 * (qSuf r : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ ≤
      8 * (qD : ℝ) * (qFO : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
    calc _ ≤ ∑ _r : Fin qD, 8 * (qFO : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ :=
          Finset.sum_le_sum fun r _ => by have := Nat.cast_le (α := ℝ).mpr (hq r); gcongr
      _ = 8 * (qD : ℝ) * (qFO : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold gammaSpreadError
  have hnn : 0 ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by positivity
  have hnn2 : 0 ≤ 4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹ := by positivity
  have hcoef : 8 * (qD : ℝ) * (qFO : ℝ) ≤ 24 * (qD : ℝ) * ((qFO : ℝ) + 2 * (qD : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) qD, Nat.cast_nonneg (α := ℝ) qFO]
  nlinarith [mul_le_mul_of_nonneg_right hcoef hnn]

end ThreeProj

/-! ## Single-point uniform unqueried `H_FO` encryption-fiber bound -/

/-- For an unqueried `H_FO` entry (`r : BitVec m` uniform), the probability that `pkeEncrypt
(toFoRand r) pk msg = ct` is at most `Γ / 2 ^ m ≤ (2 ^ γ)⁻¹`. -/
theorem unqueried_fo_enc_prob_le {T : XiphosTypes} {m γ : ℕ}
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pk : T.Pk) (msg : T.Msg) (ct : T.Ct) (Γ : ℕ)
    (hspread : (Finset.univ.filter fun r : BitVec m =>
      letI : DecidableEq T.Ct := T.decEqCt
      alg.pkeEncrypt (toFoRand r) pk msg = ct).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹) :
    letI : DecidableEq T.Ct := T.decEqCt
    ((Finset.univ.filter fun r : BitVec m =>
      alg.pkeEncrypt (toFoRand r) pk msg = ct).card : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹ := by
  have hle : ((Finset.univ.filter fun r : BitVec m =>
      alg.pkeEncrypt (toFoRand r) pk msg = ct).card : ℝ) / (2 ^ m : ℝ) ≤ (Γ : ℝ) / (2 ^ m : ℝ) := by
    gcongr
  exact hle.trans hγ

/-! ## Xiphos 7-oracle specialization of simultaneous 3-oracle compressed execution -/

section XiphosComp3

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
  (H_rest3 : OtherTables3 XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct .H_pk .H_FO)
  (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)

/-- `H_ct` and `H_pk` are distinct Xiphos oracle identifiers. -/
theorem xiphos_ct_ne_pk : (XiphosOracleId.H_ct : XiphosOracleId) ≠ .H_pk := by decide

/-- `H_ct` and `H_FO` are distinct Xiphos oracle identifiers. -/
theorem xiphos_ct_ne_fo : (XiphosOracleId.H_ct : XiphosOracleId) ≠ .H_FO := by decide

/-- `H_pk` and `H_FO` are distinct Xiphos oracle identifiers. -/
theorem xiphos_pk_ne_fo : (XiphosOracleId.H_pk : XiphosOracleId) ≠ .H_FO := by decide

/-- **Xiphos simultaneous `(H_ct, H_pk, H_FO)` compressed-oracle equivalence.** Holding
`(H_div, H_ss, H_fb, H_KDF)` fixed, measuring `runInteractiveCompressed` equals averaging
`interactiveProb` uniformly over `(H_ct, H_pk, H_FO)`. -/
theorem xiphosComp3_equiv_uniform :
    measProb
        (liftAdvOp (m := m)
          (projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec))
        (runInteractiveCompressed (A.toInteractiveQAlg pv)
          xiphos_ct_ne_pk xiphos_ct_ne_fo xiphos_pk_ne_fo
          rfl rfl rfl pv.challenge.ctX H_rest3 O_dec) =
      (∑ H_ct : xiphosQDom T .H_ct → BitVec m,
        ∑ H_pk : xiphosQDom T .H_pk → BitVec m,
          ∑ H_FO : xiphosQDom T .H_FO → BitVec m,
            interactiveProb (A.toInteractiveQAlg pv)
              (mergeTables3 .H_ct .H_pk .H_FO H_rest3 H_ct H_pk H_FO) O_dec) /
        ((Fintype.card (xiphosQDom T .H_ct → BitVec m) : ℝ) *
         (Fintype.card (xiphosQDom T .H_pk → BitVec m) : ℝ) *
         (Fintype.card (xiphosQDom T .H_FO → BitVec m) : ℝ)) := by
  exact interactive_compressed3_equiv_uniform (A.toInteractiveQAlg pv)
    xiphos_ct_ne_pk xiphos_ct_ne_fo xiphos_pk_ne_fo
    rfl rfl rfl pv.challenge.ctX H_rest3 O_dec

/-- **Xiphos simultaneous `(H_ct, H_pk)` no-collision projection bound (`hCollStep` closed).**
On the single `DB (XiphosCompDom3 T) m` state, projecting out collisions in either `H_ct` or
`H_pk` changes the acceptance probability by at most
`qromCollBound (A.qRO .H_ct) m + qromCollBound (A.qRO .H_pk) m`. -/
theorem xiphosComp3_noColl_proj_prob_le :
    let ψ := runInteractiveCompressed (A.toInteractiveQAlg pv)
      xiphos_ct_ne_pk xiphos_ct_ne_fo xiphos_pk_ne_fo
      rfl rfl rfl pv.challenge.ctX H_rest3 O_dec
    let P := liftAdvOp (m := m)
      (projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec)
    let Q := dbSliceCollOrProj
      (Z := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) (m := m)
      (Sum.inl : xiphosQDom T .H_ct →
        CompDom3 (xiphosQDom T .H_ct) (xiphosQDom T .H_pk) (xiphosQDom T .H_FO))
      (Sum.inr ∘ Sum.inl : xiphosQDom T .H_pk →
        CompDom3 (xiphosQDom T .H_ct) (xiphosQDom T .H_pk) (xiphosQDom T .H_FO))
    |measProb P ψ - measProb P (ψ - Q ψ)| ≤
      qromCollBound (A.qRO .H_ct) m + qromCollBound (A.qRO .H_pk) m := by
  dsimp only [qromCollBound, InteractiveXiphosQAdv.qRO]
  exact interactive_compressed3_noColl_proj_prob_le (A.toInteractiveQAlg pv)
    xiphos_ct_ne_pk xiphos_ct_ne_fo xiphos_pk_ne_fo
    rfl rfl rfl pv.challenge.ctX H_rest3 O_dec

/-- **Xiphos simultaneous DFMS22 extraction disturbance on the `H_FO` slice of `CompDom3`.** -/
theorem xiphosComp3_fo_extract_error_bound {γ : ℕ}
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      letI : DecidableEq T.Ct := T.decEqCt
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹)
    (start : ℕ) (hstart : start ≤ qD)
    {ψ : QState (XiphosCompDom3 T × BitVec m ×
      PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD × DB (XiphosCompDom3 T) m)}
    (hψ : ‖ψ‖ ≤ 1) :
    let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
    let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
    let step := projectSuffix3Steps (A.toInteractiveQAlg pv) (by decide) (by decide) (by decide)
      rfl rfl rfl pv.challenge.ctX H_rest3 O_dec start hstart
    let P := projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec
    let Q_R := dbSliceRelProj
      (Z := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (Sum.inr ∘ Sum.inr : (T.Msg × T.PkHash) → XiphosCompDom3 T)
      (foEncRel alg toFoRand pubKeys pubPkh ct)
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (Q_R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - Q_R ψ)))| ≤
      8 * (suffix3QueryCount (A.toInteractiveQAlg pv) (by decide) (by decide) (by decide)
        rfl rfl rfl pv.challenge.ctX H_rest3 O_dec start hstart : ℝ) *
        (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  intro _ _ _ _
  have hbase := interactive_compressed3_slice3_extract_error_bound (A.toInteractiveQAlg pv)
    (by decide) (by decide) (by decide) rfl rfl rfl pv.challenge.ctX H_rest3 O_dec
    start hstart (foEncRel alg toFoRand pubKeys pubPkh ct) Γ
    (foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread) hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ :=
    (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_inv _)
  exact hbase.trans (by gcongr)

end XiphosComp3

/-! ## Game 0 `H_FO(m*, pkh*)` decoupling via semi-classical and hidden-message O2H -/

section Game0FoWiring

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
  (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)

/-- Reprogram `H_FO` at the single challenge point `(m*, pkh*) ↦ r*`. -/
def foReprog (H_base : T.Msg × T.PkHash → BitVec m)
    (mStar : T.Msg) (pkhStar : T.PkHash) (rStar : BitVec m) (p : T.Msg × T.PkHash) : BitVec m :=
  letI : DecidableEq T.Msg := T.decEqMsg; letI : DecidableEq T.PkHash := T.decEqPkHash
  if p.1 = mStar ∧ p.2 = pkhStar then rStar else H_base p

/-- **Game 0 `H_FO(m*, pkh*)` decoupling (semi-classical O2H + classical-oracle telescoping).**
Replaces `r* = H_FO(m*, pkh*)` with an independent `r*` in both the quantum `H_FO` oracle and the
classical decryption oracle `O_dec`, valid even when `pv` embeds `ct*_X = Enc(r*, pk*, m*)`. -/
theorem game0_hfo_replace_indep_semiclassical_prob_le
    (H_base : T.Msg × T.PkHash → BitVec m)
    (mStar : T.Msg) (pkhStar : T.PkHash) (rStar : BitVec m)
    (O_coupled O_indep : DecapQuery T → U12Outcome T.Note) :
    let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
    let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
    let S : Set (T.Msg × T.PkHash) := {p | p.1 = mStar ∧ p.2 = pkhStar}
    |interactiveProb (A.toInteractiveQAlg pv)
        (mergeTables .H_FO H_rest (foReprog H_base mStar pkhStar rStar)) (fun _ => O_coupled) -
      interactiveProb (A.toInteractiveQAlg pv)
        (mergeTables .H_FO H_rest H_base) (fun _ => O_indep)| ≤
      2 * Real.sqrt ((A.qRO .H_FO : ℝ) *
        puncturedFindProbBitVec
          (projectToSingleOracle (A.toInteractiveQAlg pv) .H_FO H_rest (fun _ => O_coupled))
          H_base S) +
      ∑ r : Fin qD,
        roundDisagreeProb (A.toInteractiveQAlg pv) (mergeTables .H_FO H_rest H_base)
          O_coupled O_indep r := by
  intro _ _ _ _ S
  have hQ := multi_semiclassical_o2h_lift_prob_le (A.toInteractiveQAlg pv) .H_FO H_rest
    (foReprog H_base mStar pkhStar rStar) H_base (fun _ => O_coupled) (S := S)
    fun p hp => by simp [foReprog, show ¬ (p.1 = mStar ∧ p.2 = pkhStar) from hp]
  have hC := multi_round_disagree_prob_le (A.toInteractiveQAlg pv)
    (mergeTables .H_FO H_rest H_base) O_coupled O_indep
  exact (abs_sub_le _ _ _).trans (add_le_add hQ hC)

/-- **Game 0 `H_FO(m*, pkh*)` decoupling for a uniform hidden challenge message `m*`.**
When `pv` and `O_dec` do not depend on `m*`, replacing `H_FO(m*, pkh*) ↦ r*` by `H_base` shifts
`interactiveProb` by at most `2 * q_FO / √|Msg|` (`2 * q_FO / 2 ^ 128` for 256-bit `m*`). -/
theorem game0_hfo_replace_indep_hidden_msg_prob_le
    (H_base : T.Msg × T.PkHash → BitVec m) (pkhStar : T.PkHash) (rStar : BitVec m)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    let _ : Fintype T.Msg := T.fintypeMsg
    |((∑ mStar : T.Msg,
        interactiveProb (A.toInteractiveQAlg pv)
          (mergeTables .H_FO H_rest (foReprog H_base mStar pkhStar rStar)) O_dec) /
        (Fintype.card T.Msg : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) (mergeTables .H_FO H_rest H_base) O_dec| ≤
      2 * (A.qRO .H_FO : ℝ) / Real.sqrt (Fintype.card T.Msg : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : Nonempty T.Msg := T.nonemptyMsg
  exact multi_hidden_fiber_lift_prob_le (A.toInteractiveQAlg pv) .H_FO Prod.fst H_rest
    (fun mStar => foReprog H_base mStar pkhStar rStar) H_base O_dec
    fun mStar p hp => by simp [foReprog, hp]

/-- Concrete 256-bit specialization of `game0_hfo_replace_indep_hidden_msg_prob_le`. -/
theorem game0_hfo_replace_indep_256_prob_le
    (hMsg : @Fintype.card T.Msg T.fintypeMsg = 2 ^ 256)
    (H_base : T.Msg × T.PkHash → BitVec m) (pkhStar : T.PkHash) (rStar : BitVec m)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    let _ : Fintype T.Msg := T.fintypeMsg
    |((∑ mStar : T.Msg,
        interactiveProb (A.toInteractiveQAlg pv)
          (mergeTables .H_FO H_rest (foReprog H_base mStar pkhStar rStar)) O_dec) /
        (Fintype.card T.Msg : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) (mergeTables .H_FO H_rest H_base) O_dec| ≤
      2 * (A.qRO .H_FO : ℝ) / (2 ^ 128 : ℝ) := by
  have h := game0_hfo_replace_indep_hidden_msg_prob_le A pv H_rest H_base pkhStar rStar O_dec
  have hsqrt : Real.sqrt (@Fintype.card T.Msg T.fintypeMsg : ℝ) = (2 ^ 128 : ℝ) := by
    rw [hMsg, sqrt_two_pow_256_eq]
  simpa only [hsqrt] using h

end Game0FoWiring

/-! ## Uniform-`(H_ct, H_pk, H_FO)` averaged games and full end-to-end theorems -/

section FullInteractive

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
  (A : InteractiveXiphosQAdv T M m qD W)

/-- Uniform average over all `(H_ct, H_pk, H_FO)` table triples (packed as `XiphosCompDom3 T → BitVec m`). -/
noncomputable def avgCompDom3 (f : (XiphosCompDom3 T → BitVec m) → ℝ) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  (∑ H : XiphosCompDom3 T → BitVec m, f H) /
    (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)

/-- Replace `(H_ct, H_pk, H_FO)` slots of `H` with the three slices of `H3`. -/
def spliceTables3 (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (H3 : XiphosCompDom3 T → BitVec m) : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) :=
  mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO)
    (fun c => H3 (Sum.inl c))
    (fun p => H3 (Sum.inr (Sum.inl p)))
    (fun x => H3 (Sum.inr (Sum.inr x)))

/-- **Uniform-`(H_ct, H_pk, H_FO)` Game 0 probability** (`H_div(mat_seed,·)` and `H_fb(z,·)` coupled;
classical `O_dec` fixed on `E.baseTables`). -/
noncomputable def InteractiveXiphosEnv.probGame0Avg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  avgCompDom3 fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
          (fun _ => E.realDecapOracle s.2.2 ss pv)) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **Uniform-`(H_ct, H_pk, H_FO)` Game 1 probability** (`mat_seed` and `z` decoupled; quantum
`(H_ct, H_pk, H_FO)` uniform; classical `O_dec` fixed on `E.baseTables`). -/
noncomputable def InteractiveXiphosEnv.probGame1Avg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
      let O_dec : Fin qD → DecapQuery T → U12Outcome T.Note :=
        fun _ => E.realDecapOracle s.2.2 ss pv
      measProb (liftAdvOp (projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec))
        (runInteractiveCompressed (A.toInteractiveQAlg pv) (by decide) (by decide) (by decide)
          rfl rfl rfl pv.challenge.ctX H_rest3 O_dec)) /
    (Fintype.card T.SharedSecret : ℝ))

/-- Exact equality between `probGame1Avg3` (computed on `CompDom3`) and the explicit uniform
average over `(H_ct, H_pk, H_FO)`. -/
theorem probGame1Avg3_eq_avgCompDom3 (b : Bool) :
    E.probGame1Avg3 A b =
      letI : Fintype T.AeadKey := T.fintypeAeadKey
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      avgCompDom3 fun H3 =>
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game2Tables s.2.2 ss) H3)
              (fun _ => E.realDecapOracle s.2.2 ss pv)) /
          (Fintype.card T.SharedSecret : ℝ)) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold InteractiveXiphosEnv.probGame1Avg3 avgCompDom3
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hpull :
      (∑ H3 : XiphosCompDom3 T → BitVec m, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game2Tables s.2.2 ss) H3)
              (fun _ => E.realDecapOracle s.2.2 ss pv)) /
          (Fintype.card T.SharedSecret : ℝ))) /
        (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) =
      (E.gameRealSampleDist s).toReal *
        ((∑ ss : T.SharedSecret,
          (∑ H3 : XiphosCompDom3 T → BitVec m,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game2Tables s.2.2 ss) H3)
              (fun _ => E.realDecapOracle s.2.2 ss pv)) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)) /
        (Fintype.card T.SharedSecret : ℝ)) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
    congr 1
    rw [div_right_comm, ← Finset.sum_div, Finset.sum_comm]
  rw [hpull]
  congr 2; refine Finset.sum_congr rfl fun ss _ => ?_
  have heq := interactive_compressed3_equiv_uniform (A.toInteractiveQAlg
      (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
    (by decide : (XiphosOracleId.H_ct : XiphosOracleId) ≠ .H_pk)
    (by decide : (XiphosOracleId.H_ct : XiphosOracleId) ≠ .H_FO)
    (by decide : (XiphosOracleId.H_pk : XiphosOracleId) ≠ .H_FO)
    rfl rfl rfl (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))).challenge.ctX
    (dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO)
    (fun _ => E.realDecapOracle s.2.2 ss
      (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
  rw [heq]
  have hcard :
      (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) =
        (Fintype.card (T.Ct → BitVec m) : ℝ) *
        (Fintype.card (T.Pk → BitVec m) : ℝ) *
        (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
    rw [Fintype.card_congr (compDom3TableEquiv T.Ct T.Pk (T.Msg × T.PkHash) m)]
    simp only [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard]; congr 1
  have hre :
      (∑ H3 : XiphosCompDom3 T → BitVec m,
        interactiveProb (A.toInteractiveQAlg
          (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (spliceTables3 (E.game2Tables s.2.2 ss) H3)
          (fun _ => E.realDecapOracle s.2.2 ss
            (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) =
      ∑ t : (T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Msg × T.PkHash → BitVec m),
        interactiveProb (A.toInteractiveQAlg
          (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO)
            t.1 t.2.1 t.2.2)
          (fun _ => E.realDecapOracle s.2.2 ss
            (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0)))) :=
    Fintype.sum_equiv (compDom3TableEquiv T.Ct T.Pk (T.Msg × T.PkHash) m) _ _ fun _ => rfl
  rw [hre]; simp_rw [Fintype.sum_prod_type]

/-- **Joint collision-free Game 1 probability** defined directly by projecting the simultaneous
`CompDom3` state `runInteractiveCompressed` onto the subspace free of `H_ct` and `H_pk`
collisions. -/
noncomputable def InteractiveXiphosEnv.probNoCollAvg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : DecidableEq T.Ct := T.decEqCt; letI : DecidableEq T.Pk := T.decEqPk
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
      let O_dec : Fin qD → DecapQuery T → U12Outcome T.Note :=
        fun _ => E.realDecapOracle s.2.2 ss pv
      let ψ := runInteractiveCompressed (A.toInteractiveQAlg pv) (by decide) (by decide) (by decide)
        rfl rfl rfl pv.challenge.ctX H_rest3 O_dec
      let P := liftAdvOp (m := m)
        (projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec)
      let Q := dbSliceCollOrProj
        (Z := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) (m := m)
        (Sum.inl : T.Ct → XiphosCompDom3 T)
        (Sum.inr ∘ Sum.inl : T.Pk → XiphosCompDom3 T)
      measProb P (ψ - Q ψ)) /
    (Fintype.card T.SharedSecret : ℝ))

/-- Self-inverse bijection proving that averaging over uniform `(r*, H)` with `(m*, pkh*)`
reprogrammed to `r*` equals averaging over uniform `H`. -/
theorem avg_foReprog_eq_avg_unif {T : XiphosTypes} {m : ℕ}
    (mStar : T.Msg) (pkhStar : T.PkHash) (f : (T.Msg × T.PkHash → BitVec m) → ℝ) :
    letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
    (∑ rStar : BitVec m, ∑ H : T.Msg × T.PkHash → BitVec m,
        f (foReprog H mStar pkhStar rStar)) /
      ((Fintype.card (BitVec m) : ℝ) * (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)) =
    (∑ H : T.Msg × T.PkHash → BitVec m, f H) /
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  have hinv : Function.Involutive
      (fun p : BitVec m × (T.Msg × T.PkHash → BitVec m) =>
        (p.2 (mStar, pkhStar), foReprog p.2 mStar pkhStar p.1)) := fun ⟨r, H⟩ => by
    refine Prod.ext (by simp [foReprog]) (funext fun ⟨msg, pkh⟩ => ?_)
    by_cases h : msg = mStar ∧ pkh = pkhStar
    · rcases h with ⟨rfl, rfl⟩; simp [foReprog]
    · simp [foReprog, h]
  have hinv_map : Function.Involutive
      (fun p : BitVec m × (T.Msg × T.PkHash → BitVec m) =>
        (p.2 (mStar, pkhStar), foReprog p.2 mStar pkhStar p.1)) := hinv
  let e : BitVec m × (T.Msg × T.PkHash → BitVec m) ≃ BitVec m × (T.Msg × T.PkHash → BitVec m) :=
    ⟨fun p => (p.2 (mStar, pkhStar), foReprog p.2 mStar pkhStar p.1),
     fun p => (p.2 (mStar, pkhStar), foReprog p.2 mStar pkhStar p.1),
     hinv_map, hinv_map⟩
  have hsum : ∑ rStar : BitVec m, ∑ H : T.Msg × T.PkHash → BitVec m,
        f (foReprog H mStar pkhStar rStar) =
      (Fintype.card (BitVec m) : ℝ) * ∑ H : T.Msg × T.PkHash → BitVec m, f H := by
    calc ∑ rStar : BitVec m, ∑ H : T.Msg × T.PkHash → BitVec m,
            f (foReprog H mStar pkhStar rStar)
        = ∑ p : BitVec m × (T.Msg × T.PkHash → BitVec m), f (e p).2 :=
          (Fintype.sum_prod_type fun p : BitVec m × (T.Msg × T.PkHash → BitVec m) => f (e p).2).symm
      _ = ∑ p : BitVec m × (T.Msg × T.PkHash → BitVec m), f p.2 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = (Fintype.card (BitVec m) : ℝ) * ∑ H : T.Msg × T.PkHash → BitVec m, f H := by
          rw [Fintype.sum_prod_type]; simp [Finset.sum_const]
  have hpos : (Fintype.card (BitVec m) : ℝ) ≠ 0 := by rw [card_bitVec]; positivity
  rw [hsum, mul_div_mul_left _ _ hpos]

/-- Reprogram the `.H_FO` slice of `H3` at `(E.challengeMsg, E.challengePkh) ↦ rStar`. -/
def spliceTables3Reprog (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (H3 : XiphosCompDom3 T → BitVec m) (rStar : BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) :=
  mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO)
    (fun c => H3 (Sum.inl c))
    (fun p => H3 (Sum.inr (Sum.inl p)))
    (foReprog (fun x => H3 (Sum.inr (Sum.inr x))) E.challengeMsg E.challengePkh rStar)

/-- Averaging `spliceTables3Reprog` over uniform `(rStar, H3)` equals averaging `spliceTables3`
over uniform `H3`. -/
theorem avg_spliceTables3Reprog_eq_avgCompDom3
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (g : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) → ℝ) :
    letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
    (∑ rStar : BitVec m, avgCompDom3 fun H3 => g (spliceTables3Reprog E H H3 rStar)) /
      (Fintype.card (BitVec m) : ℝ) =
    avgCompDom3 fun H3 => g (spliceTables3 H H3) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCompDom3
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)]
  have hcard :
      (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) =
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) *
        (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
    rw [Fintype.card_congr (compDom3TableEquiv T.Ct T.Pk (T.Msg × T.PkHash) m)]
    simp only [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard]
  have hswap : ∀ rStar : BitVec m,
      ∑ H3 : XiphosCompDom3 T → BitVec m, g (spliceTables3Reprog E H H3 rStar) =
        ∑ H12 : (T.Ct → BitVec m) × (T.Pk → BitVec m),
          ∑ H_FO : T.Msg × T.PkHash → BitVec m,
            g (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO) H12.1 H12.2
              (foReprog H_FO E.challengeMsg E.challengePkh rStar)) := fun rStar => by
    have hre : ∑ H3 : XiphosCompDom3 T → BitVec m, g (spliceTables3Reprog E H H3 rStar) =
        ∑ t : (T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Msg × T.PkHash → BitVec m),
          g (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO) t.1 t.2.1
            (foReprog t.2.2 E.challengeMsg E.challengePkh rStar)) :=
      Fintype.sum_equiv (compDom3TableEquiv T.Ct T.Pk (T.Msg × T.PkHash) m) _ _ fun _ => rfl
    rw [hre]; simp_rw [Fintype.sum_prod_type]
  simp_rw [hswap]
  have hpos12 : ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≠ 0 := by
    positivity
  have hsum_eq :
      ∑ rStar : BitVec m, ∑ H12 : (T.Ct → BitVec m) × (T.Pk → BitVec m),
          ∑ H_FO : T.Msg × T.PkHash → BitVec m,
            g (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO) H12.1 H12.2
              (foReprog H_FO E.challengeMsg E.challengePkh rStar)) =
      (Fintype.card (BitVec m) : ℝ) *
        ∑ H12 : (T.Ct → BitVec m) × (T.Pk → BitVec m),
          ∑ H_FO : T.Msg × T.PkHash → BitVec m,
            g (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO) H12.1 H12.2 H_FO) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H12 _ => ?_
    have hre := avg_foReprog_eq_avg_unif E.challengeMsg E.challengePkh fun H_FO =>
      g (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO) H12.1 H12.2 H_FO)
    have hpos3 : (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) ≠ 0 := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    have hposm : (Fintype.card (BitVec m) : ℝ) ≠ 0 := by rw [card_bitVec]; positivity
    have := congrArg (· * ((Fintype.card (BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ))) hre
    field_simp [hpos3, hposm] at this ⊢
    linarith
  rw [hsum_eq]
  have hposm : (Fintype.card (BitVec m) : ℝ) ≠ 0 := by rw [card_bitVec]; positivity
  rw [show (Fintype.card (BitVec m) : ℝ) *
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)) =
      (Fintype.card (BitVec m) : ℝ) *
        (((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) *
          (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)) by ring,
    mul_div_mul_left _ _ hposm]
  congr 1
  have hre2 : ∑ H3 : XiphosCompDom3 T → BitVec m, g (spliceTables3 H H3) =
      ∑ t : (T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Msg × T.PkHash → BitVec m),
        g (mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO) t.1 t.2.1 t.2.2) :=
    Fintype.sum_equiv (compDom3TableEquiv T.Ct T.Pk (T.Msg × T.PkHash) m) _ _ fun _ => rfl
  rw [hre2]; simp_rw [Fintype.sum_prod_type]

/-- **Uniform-`(H_ct, H_pk, H_FO, r*)` Game 2 probability** (secret-free `simDecapOracle`;
`(m*, pkh*) ↦ r*` programmed on top of uniform `H_FO`). -/
noncomputable def InteractiveXiphosEnv.probGame2Avg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  (∑ rStar : BitVec m, avgCompDom3 fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv)
          (spliceTables3Reprog E (E.game2Tables s.2.2 ss) H3 rStar)
          (fun _ => E.simDecapOracle pv)) /
      (Fintype.card T.SharedSecret : ℝ))) /
  (Fintype.card (BitVec m) : ℝ)

/-- **Uniform-`(H_ct, H_pk, H_FO)` Game 3 probability** (`r*, ss*, k*` decoupled; secret-free
`simDecapOracle`). -/
noncomputable def InteractiveXiphosEnv.probGame3Avg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  avgCompDom3 fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
       interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
         (fun _ => E.simDecapOracle pv))

/-- **Uniform-`(H_ct, H_pk, H_FO)` Game 3.5 probability** (uniform `M` keys, real `ct*_X`). -/
noncomputable def InteractiveXiphosEnv.probUnifKeysAvg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  avgCompDom3 fun H3 =>
    ∑ s, (E.gameUnifKeysSampleDist s).toReal *
      (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
       interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
         (fun _ => E.simDecapOracle pv))

/-- **Uniform-`(H_ct, H_pk, H_FO)` Game 4 probability** (uniform keys, uniform `ct*_X`, uniform
`k*`). -/
noncomputable def InteractiveXiphosEnv.probGame4Avg3 (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  avgCompDom3 fun H3 =>
    ∑ s, (InteractiveXiphosEnv.game4SampleDist E s).toReal *
      (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
       interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
         (fun _ => E.simDecapOracle pv))

/-- **Hop 0 → 1 on uniform `(H_ct, H_pk, H_FO)`.** Proved internally by averaging
`multi_hidden_fiber_lift_prob_le` pointwise over `H3`. -/
theorem xiphos_game0Avg3_to_game1Avg3_prob_le (b : Bool) :
    |E.probGame0Avg3 A b - E.probGame1Avg3 A b| ≤
      2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : Nonempty T.PkHash := T.nonemptyPkHash
  have : Nonempty (XiphosCompDom3 T → BitVec m) := ⟨fun _ => 0#m⟩
  rw [probGame1Avg3_eq_avgCompDom3]
  unfold InteractiveXiphosEnv.probGame0Avg3 avgCompDom3
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine abs_avg_le_of_forall_abs_le _ _ fun H3 => ?_
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let fMid : (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
      T.SharedSecret → T.Seed → ℝ := fun s ss z =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.gameMidTables s.2.2 ss z) H3)
      (fun _ => E.realDecapOracle s.2.2 ss pv)
  let pMid := ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss, (∑ z, fMid s ss z) / (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ))
  have h1 : |∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss, (∑ z, (∑ ms,
        interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
          (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ)) - pMid| ≤
      2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
    have hrearr :
        (∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss, (∑ z, (∑ ms,
            interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
              (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
              (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
            (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) / (Fintype.card T.SharedSecret : ℝ))) - pMid =
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss, (∑ z, (((∑ ms,
            interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
              (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
              (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
            (Fintype.card T.Seed : ℝ)) - fMid s ss z)) / (Fintype.card T.Seed : ℝ)) /
            (Fintype.card T.SharedSecret : ℝ)) := by
      dsimp only [pMid]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
      refine congrArg ((E.gameRealSampleDist s).toReal * ·) (congrArg (· / _) ?_)
      refine Finset.sum_congr rfl fun ss _ => ?_
      rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hrearr]
    obtain ⟨⟨s₀, ss₀, z₀⟩, hmax⟩ := pmf_expect_avg2_exists_max E.gameRealSampleDist
      fun s ss z => ((∑ ms,
        interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
          (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
        (Fintype.card T.Seed : ℝ)) - fMid s ss z
    refine hmax.trans ?_
    let pv₀ := E.viewOf s₀.1 s₀.2.1 (E.alg.aeadEncrypt s₀.2.2 (if b then E.pt1 else E.pt0))
    let Hrest₀ := dropOracle (spliceTables3 (E.gameMidTables s₀.2.2 ss₀ z₀) H3) .H_div
    have hm := multi_hidden_fiber_lift_prob_le (A.toInteractiveQAlg pv₀) .H_div Prod.fst Hrest₀
      E.divOracleG (E.baseTables .H_div) (fun _ => E.realDecapOracle s₀.2.2 ss₀ pv₀)
      (fun ms p hp => by simp [InteractiveXiphosEnv.divOracleG, hp])
    have heq1 : ∀ ms, mergeTables .H_div Hrest₀ (E.divOracleG ms) =
        spliceTables3 (E.game0Tables s₀.2.2 ss₀ ms z₀) H3 := fun ms => funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.game0Tables, InteractiveXiphosEnv.gameMidTables]
    have heq2 : mergeTables .H_div Hrest₀ (E.baseTables .H_div) =
        spliceTables3 (E.gameMidTables s₀.2.2 ss₀ z₀) H3 := funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.gameMidTables]
    simp_rw [heq1, heq2] at hm
    exact hm
  have h2 : |pMid - ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss, interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (spliceTables3 (E.game2Tables s.2.2 ss) H3)
          (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
        (Fintype.card T.SharedSecret : ℝ))| ≤
      2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) := by
    have hrearr2 :
        pMid - (∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss, interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
              (spliceTables3 (E.game2Tables s.2.2 ss) H3)
              (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
            (Fintype.card T.SharedSecret : ℝ))) =
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss, (((∑ z, fMid s ss z) / (Fintype.card T.Seed : ℝ)) -
            interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
              (spliceTables3 (E.game2Tables s.2.2 ss) H3)
              (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0)))))) /
            (Fintype.card T.SharedSecret : ℝ)) := by
      dsimp only [pMid]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hrearr2]
    obtain ⟨⟨s₀, ss₀⟩, hmax⟩ := pmf_expect_avg_exists_max E.gameRealSampleDist
      fun s ss => ((∑ z, fMid s ss z) / (Fintype.card T.Seed : ℝ)) -
        interactiveProb (A.toInteractiveQAlg (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
          (spliceTables3 (E.game2Tables s.2.2 ss) H3)
          (fun _ => E.realDecapOracle s.2.2 ss (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
    refine hmax.trans ?_
    let pv₀ := E.viewOf s₀.1 s₀.2.1 (E.alg.aeadEncrypt s₀.2.2 (if b then E.pt1 else E.pt0))
    let Hrest₀ := dropOracle (spliceTables3 (E.game2Tables s₀.2.2 ss₀) H3) .H_fb
    have hm := multi_hidden_fiber_lift_prob_le (A.toInteractiveQAlg pv₀) .H_fb Prod.fst Hrest₀
      E.fbOracleG (E.baseTables .H_fb) (fun _ => E.realDecapOracle s₀.2.2 ss₀ pv₀)
      (fun z p hp => by simp [InteractiveXiphosEnv.fbOracleG, hp])
    have heq1 : ∀ z, mergeTables .H_fb Hrest₀ (E.fbOracleG z) =
        spliceTables3 (E.gameMidTables s₀.2.2 ss₀ z) H3 := fun z => funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.gameMidTables, InteractiveXiphosEnv.game2Tables]
    have heq2 : mergeTables .H_fb Hrest₀ (E.baseTables .H_fb) =
        spliceTables3 (E.game2Tables s₀.2.2 ss₀) H3 := funext fun i => by
      cases i <;> simp [mergeTables, Hrest₀, dropOracle, spliceTables3, mergeTables3, dropOracle3,
        InteractiveXiphosEnv.game2Tables]
    simp_rw [heq1, heq2] at hm
    exact hm
  exact (abs_sub_le _ pMid _).trans (add_le_add h1 h2)

/-- **Discharged `hCollStep` for uniform-`(H_ct, H_pk, H_FO)` Game 1.** Proves
`|probGame1Avg3 - probNoCollAvg3| ≤ qromCollBound q_ct m + qromCollBound q_pk m` internally from
the single `CompDom3` compressed-oracle state with zero extra hypotheses. -/
theorem xiphos_game1Avg3_to_noCollAvg3_prob_le (b : Bool) :
    |E.probGame1Avg3 A b - E.probNoCollAvg3 A b| ≤
      qromCollBound (A.qRO .H_ct) m + qromCollBound (A.qRO .H_pk) m := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  have hdiff : E.probGame1Avg3 A b - E.probNoCollAvg3 A b =
      ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss : T.SharedSecret,
          let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
          let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
          let O_dec : Fin qD → DecapQuery T → U12Outcome T.Note :=
            fun _ => E.realDecapOracle s.2.2 ss pv
          let ψ := runInteractiveCompressed (A.toInteractiveQAlg pv) (by decide) (by decide)
            (by decide) rfl rfl rfl pv.challenge.ctX H_rest3 O_dec
          let P := liftAdvOp (m := m)
            (projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec)
          let Q := dbSliceCollOrProj
            (Z := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) (m := m)
            (Sum.inl : T.Ct → XiphosCompDom3 T)
            (Sum.inr ∘ Sum.inl : T.Pk → XiphosCompDom3 T)
          (measProb P ψ - measProb P (ψ - Q ψ))) /
        (Fintype.card T.SharedSecret : ℝ)) := by
    unfold InteractiveXiphosEnv.probGame1Avg3 InteractiveXiphosEnv.probNoCollAvg3
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hdiff]
  obtain ⟨⟨s₀, ss₀⟩, hmax⟩ := pmf_expect_avg_exists_max E.gameRealSampleDist
    (fun s ss =>
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      let H_rest3 := dropOracle3 (E.game2Tables s.2.2 ss) .H_ct .H_pk .H_FO
      let O_dec : Fin qD → DecapQuery T → U12Outcome T.Note :=
        fun _ => E.realDecapOracle s.2.2 ss pv
      let ψ := runInteractiveCompressed (A.toInteractiveQAlg pv) (by decide) (by decide)
        (by decide) rfl rfl rfl pv.challenge.ctX H_rest3 O_dec
      let P := liftAdvOp (m := m)
        (projectThreeOutProj (m := m) (A.toInteractiveQAlg pv) .H_ct .H_pk .H_FO O_dec)
      let Q := dbSliceCollOrProj
        (Z := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) (m := m)
        (Sum.inl : T.Ct → XiphosCompDom3 T)
        (Sum.inr ∘ Sum.inl : T.Pk → XiphosCompDom3 T)
      measProb P ψ - measProb P (ψ - Q ψ))
  exact hmax.trans (xiphosComp3_noColl_proj_prob_le A _ _ _)

/-- **Hop 2 → 3 on uniform `(H_ct, H_pk, H_FO, r*)`.** Exact maximizing-witness `QromGame23Data`
with zero `sorry` and exact agreement between `foReprog` and `foH3` outside `E.challengeMsg`. -/
noncomputable def buildGame23Avg3Data (b : Bool) :
    QromGame23Data (T := T) (m := m) (qOw := A.qRO .H_FO + A.qRO .H_ss) (qKdf := A.qRO .H_KDF)
      (X_ow := (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash))
      (Z_ow := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (Z_kdf := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) := by
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : DecidableEq T.CtHash := T.decEqCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  have : Nonempty (XiphosCompDom3 T → BitVec m) := ⟨fun _ => 0#m⟩
  let g25 := fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game25Tables s.2.2 ss) H3)
          (fun _ => E.simDecapOracle pv)) / (Fintype.card T.SharedSecret : ℝ))
  let prob25Avg := avgCompDom3 g25
  let owGap := fun rStar H3 (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv)
        (spliceTables3Reprog E (E.game2Tables s.2.2 ss) H3 rStar)
        (fun _ => E.simDecapOracle pv) -
      interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game25Tables s.2.2 ss) H3)
        (fun _ => E.simDecapOracle pv)
  have how_exists : ∃ p : BitVec m × (XiphosCompDom3 T → BitVec m) × _ × T.SharedSecret,
      |E.probGame2Avg3 A b - prob25Avg| ≤ |owGap p.1 p.2.1 p.2.2.1 p.2.2.2| := by
    have hdiff : E.probGame2Avg3 A b - prob25Avg =
        (∑ rStar : BitVec m, (∑ H3 : XiphosCompDom3 T → BitVec m,
          ∑ s, (E.gameRealSampleDist s).toReal *
            ((∑ ss, owGap rStar H3 s ss) / (Fintype.card T.SharedSecret : ℝ))) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)) /
        (Fintype.card (BitVec m) : ℝ) := by
      unfold InteractiveXiphosEnv.probGame2Avg3
      rw [show prob25Avg = (∑ _r : BitVec m, prob25Avg) / (Fintype.card (BitVec m) : ℝ) by
        have hpos : (Fintype.card (BitVec m) : ℝ) ≠ 0 := by rw [card_bitVec]; positivity
        simp [Finset.sum_const, mul_div_cancel_left₀ _ hpos]]
      rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun rStar _ => ?_
      dsimp only [prob25Avg, g25, avgCompDom3]
      rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun H3 _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff]
    obtain ⟨r₀, hr₀⟩ := abs_avg_le_exists_max fun rStar =>
      (∑ H3 : XiphosCompDom3 T → BitVec m,
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss, owGap rStar H3 s ss) / (Fintype.card T.SharedSecret : ℝ))) /
        (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)
    obtain ⟨H3₀, hH3⟩ := abs_avg_le_exists_max fun H3 =>
      ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, owGap r₀ H3 s ss) / (Fintype.card T.SharedSecret : ℝ))
    obtain ⟨⟨s₀, ss₀⟩, hs⟩ := pmf_expect_avg_exists_max E.gameRealSampleDist (owGap r₀ H3₀)
    exact ⟨(r₀, H3₀, s₀, ss₀), (hr₀.trans hH3).trans hs⟩
  let pOw := Classical.choose how_exists; have hpOw := Classical.choose_spec how_exists
  let rOw := pOw.1; let H3Ow := pOw.2.1; let sOw := pOw.2.2.1; let ssOw := pOw.2.2.2
  let pvOw := E.viewOf sOw.1 sOw.2.1 (E.alg.aeadEncrypt sOw.2.2 (if b then E.pt1 else E.pt0))
  let HrestOw := dropOracle2 (spliceTables3 (E.game25Tables sOw.2.2 ssOw) H3Ow) .H_FO .H_ss
  let OdecOw : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.simDecapOracle pvOw
  let hneOw : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
  let foH3 := fun (p : T.Msg × T.PkHash) => H3Ow (Sum.inr (Sum.inr p))
  let foG := foReprog foH3 E.challengeMsg E.challengePkh rOw
  let kdfGap := fun H3 (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ ss : T.SharedSecret,
      interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game25Tables s.2.2 ss) H3)
        (fun _ => E.simDecapOracle pv)) / (Fintype.card T.SharedSecret : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
        (fun _ => E.simDecapOracle pv)
  have hkdf_exists : ∃ p : (XiphosCompDom3 T → BitVec m) × _,
      |prob25Avg - E.probGame3Avg3 A b| ≤ |kdfGap p.1 p.2| := by
    have hdiff : prob25Avg - E.probGame3Avg3 A b =
        (∑ H3, ∑ s, (E.gameRealSampleDist s).toReal * kdfGap H3 s) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) := by
      unfold InteractiveXiphosEnv.probGame3Avg3
      dsimp only [prob25Avg, g25]; unfold avgCompDom3
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
    rw [hdiff]
    obtain ⟨H3₀, hH3⟩ := abs_avg_le_exists_max fun H3 =>
      ∑ s, (E.gameRealSampleDist s).toReal * kdfGap H3 s
    obtain ⟨s₀, hs⟩ := pmf_expect_abs_le_exists_max E.gameRealSampleDist (kdfGap H3₀)
    exact ⟨(H3₀, s₀), hH3.trans hs⟩
  let pKdf := Classical.choose hkdf_exists; have hpKdf := Classical.choose_spec hkdf_exists
  let pvKdf := E.viewOf pKdf.2.1 pKdf.2.2.1 (E.alg.aeadEncrypt pKdf.2.2.2 (if b then E.pt1 else E.pt0))
  let HrestKdf := dropOracle (spliceTables3 E.baseTables pKdf.1) .H_KDF
  let OdecKdf : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.simDecapOracle pvKdf
  exact
    { probGame2 := E.probGame2Avg3 A b, probGame25 := prob25Avg, probGame3 := E.probGame3Avg3 A b
      owAlg := projectToTwoOracles (A.toInteractiveQAlg pvOw) hneOw rfl rfl
        (E.challengeMsg, E.challengePkh) HrestOw OdecOw
      owOracleG := Sum.elim foG (E.ssOracleG ssOw)
      owOracleH := Sum.elim foH3 (E.baseTables .H_ss)
      owSet := {x | Sum.elim Prod.fst Prod.fst x = E.challengeMsg}
      owSetDec := inferInstance
      owAgree := fun x hx => by
        cases x with
        | inl p =>
          have hne : p.1 ≠ E.challengeMsg := hx
          simp [foG, foReprog, hne]
        | inr p =>
          have hne : p.1 ≠ E.challengeMsg := hx
          simp [InteractiveXiphosEnv.ssOracleG, hne]
      owProj := projectTwoOutProj (A.toInteractiveQAlg pvOw) .H_FO .H_ss OdecOw
      owProj_isProj := projectTwoOutProj_isProj (A.toInteractiveQAlg pvOw) .H_FO .H_ss OdecOw
      hOwStep := hpOw.trans_eq <| congrArg abs <| by
        have h1 : mergeTables2 .H_FO .H_ss HrestOw foG (E.ssOracleG ssOw) =
            spliceTables3Reprog E (E.game2Tables sOw.2.2 ssOw) H3Ow rOw := funext fun i => by
          cases i <;> simp [mergeTables2, HrestOw, dropOracle2, spliceTables3,
            spliceTables3Reprog, mergeTables3, dropOracle3, foG, foH3,
            InteractiveXiphosEnv.game2Tables, InteractiveXiphosEnv.game25Tables,
            mergeTables, dropOracle]
        have h2 : mergeTables2 .H_FO .H_ss HrestOw foH3 (E.baseTables .H_ss) =
            spliceTables3 (E.game25Tables sOw.2.2 ssOw) H3Ow := funext fun i => by
          cases i <;> simp [mergeTables2, HrestOw, dropOracle2, spliceTables3, mergeTables3,
            dropOracle3, foH3, InteractiveXiphosEnv.game25Tables, mergeTables, dropOracle]
        have hm1 := measProb_projectToTwoOracles_eq_interactiveProb (A.toInteractiveQAlg pvOw)
          hneOw rfl rfl (E.challengeMsg, E.challengePkh) HrestOw OdecOw foG (E.ssOracleG ssOw)
        have hm2 := measProb_projectToTwoOracles_eq_interactiveProb (A.toInteractiveQAlg pvOw)
          hneOw rfl rfl (E.challengeMsg, E.challengePkh) HrestOw OdecOw foH3 (E.baseTables .H_ss)
        rw [h1] at hm1; rw [h2] at hm2; exact congrArg₂ Sub.sub hm1.symm hm2.symm
      kdfAlg := projectToSingleOracle (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf
      kdfOracleG := E.kdfOracleG pKdf.2.2.2, kdfOracleH := E.baseTables .H_KDF
      kdfAgree := fun ss t ht => by simp [InteractiveXiphosEnv.kdfOracleG, ht]
      kdfProj := projectOutProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf
      kdfProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf
      hKdfStep := hpKdf.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf
          (E.kdfOracleG pKdf.2.2.2) (E.baseTables .H_KDF)
          (fun ss => spliceTables3 (E.game25Tables pKdf.2.2.2 ss) pKdf.1)
          (spliceTables3 E.baseTables pKdf.1)
          (fun ss => funext fun i => by
            cases i <;> simp [mergeTables, HrestKdf, dropOracle, spliceTables3, mergeTables3,
              dropOracle3, InteractiveXiphosEnv.game25Tables])
          (mergeTables_dropOracle (spliceTables3 E.baseTables pKdf.1) .H_KDF) }

/-- Boundary wiring for `buildGame23Avg3Data`. -/
theorem buildGame23Avg3Data_wire (b : Bool) :
    (buildGame23Avg3Data E A b).probGame2 = E.probGame2Avg3 A b ∧
      (buildGame23Avg3Data E A b).probGame3 = E.probGame3Avg3 A b :=
  ⟨by unfold buildGame23Avg3Data; rfl, by unfold buildGame23Avg3Data; rfl⟩

/-- **Hop 3 → 4 on uniform `(H_ct, H_pk, H_FO)`.** Exact MLWR distinguishers averaging over
uniform `H3` inside `PMF.bind`. -/
noncomputable def buildGame34Avg3Data (b : Bool) : QromGame34Data E.keyCfg E.encCfg M := by
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  have : Nonempty (XiphosCompDom3 T → BitVec m) := ⟨fun _ => 0#m⟩
  let f := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) =>
    avgCompDom3 fun H3 =>
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
        (fun _ => E.simDecapOracle pv)
  have hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun _ =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (Nat.cast_nonneg _),
     avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩
  let keysDist : MLWRDistinguisher Matrix Sample M :=
    { run := fun instK => (mlwrRealDist E.encCfg 1).bind fun instC =>
        (uniform T.AeadKey).bind fun kStar =>
          bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 }
  let ctDist : MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 :=
    { run := fun instC => (mlwrUniformDist Matrix Sample M).bind fun instK =>
        (uniform T.AeadKey).bind fun kStar =>
          bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 }
  have hswap_avg : ∀ (μ : PMF (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey)),
      ∑ s, (μ s).toReal * f s =
        avgCompDom3 fun H3 => ∑ s, (μ s).toReal *
          interactiveProb (A.toInteractiveQAlg
            (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
            (spliceTables3 E.baseTables H3)
            (fun _ => E.simDecapOracle
              (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0)))) := fun μ => by
    have hmul_div : ∀ (s : MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey),
        (μ s).toReal * ((∑ H3 : XiphosCompDom3 T → BitVec m,
          interactiveProb (A.toInteractiveQAlg
            (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
            (spliceTables3 E.baseTables H3)
            (fun _ => E.simDecapOracle
              (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)) =
        (∑ H3 : XiphosCompDom3 T → BitVec m, (μ s).toReal *
          interactiveProb (A.toInteractiveQAlg
            (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))
            (spliceTables3 E.baseTables H3)
            (fun _ => E.simDecapOracle
              (E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))))) /
          (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) := fun s => by
      rw [← mul_div_assoc, Finset.mul_sum]
    dsimp only [f]; unfold avgCompDom3
    simp_rw [hmul_div, ← Finset.sum_div]
    congr 1; exact Finset.sum_comm
  have hctSwap : ∀ (μC : PMF (MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)),
      (μC.bind ctDist.run) = (mlwrUniformDist Matrix Sample M).bind fun instK =>
        μC.bind fun instC => (uniform T.AeadKey).bind fun kStar =>
          bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 :=
    fun μC => PMF.bind_comm μC (mlwrUniformDist Matrix Sample M) _
  have hkr : (((mlwrRealDist E.keyCfg M).bind keysDist.run) true).toReal = E.probGame3Avg3 A b :=
    (three_bind_bernoulli_eq (mlwrRealDist E.keyCfg M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf).trans (hswap_avg _)
  have hku : (((mlwrUniformDist Matrix Sample M).bind keysDist.run) true).toReal =
      E.probUnifKeysAvg3 A b :=
    (three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf).trans (hswap_avg _)
  have hcr : (((mlwrRealDist E.encCfg 1).bind ctDist.run) true).toReal =
      E.probUnifKeysAvg3 A b := by
    rw [hctSwap]
    exact (three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf).trans (hswap_avg _)
  have hcu : (((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind ctDist.run) true).toReal =
      E.probGame4Avg3 A b := by
    rw [hctSwap]
    exact (three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M)
      (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1) (uniform T.AeadKey) f hf).trans
      (hswap_avg _)
  exact
    { probGame3 := E.probGame3Avg3 A b, probUnifKeys := E.probUnifKeysAvg3 A b
      probGame4 := E.probGame4Avg3 A b, keysDist := keysDist, ctDist := ctDist
      hKeysStep := by rw [hkr, hku]
      hCtStep := by rw [hcr, hcu] }

/-- Boundary wiring for `buildGame34Avg3Data`. -/
theorem buildGame34Avg3Data_wire (b : Bool) :
    (buildGame34Avg3Data E A b).probGame3 = E.probGame3Avg3 A b ∧
      (buildGame34Avg3Data E A b).probGame4 = E.probGame4Avg3 A b := by
  unfold buildGame34Avg3Data; exact ⟨rfl, rfl⟩

/-- **Game 4 AEAD Q-IND-CPA adversary averaging over uniform `(H_ct, H_pk, H_FO)`.** -/
noncomputable def buildInteractiveAeadAdvAvg3 :
    AeadIndCpaAdversary
      (MLWRInstance Matrix Sample M × MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)
      T.Plaintext T.AeadCt where
  choose := (mlwrUniformDist Matrix Sample M).bind fun instK =>
    (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).map fun instC =>
      (E.pt0, E.pt1, (instK, instC))
  guess := fun st cEnc =>
    letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
    have : Nonempty (XiphosCompDom3 T → BitVec m) := ⟨fun _ => 0#m⟩
    let pv := E.viewOf st.1 st.2 cEnc
    let p := avgCompDom3 fun H3 =>
      interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
        (fun _ => E.simDecapOracle pv)
    bernoulliPMF p
      (div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (Nat.cast_nonneg _))
      (avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _)

/-- Exact equality between `aeadIndCpaGame` on `buildInteractiveAeadAdvAvg3` and
`E.probGame4Avg3 A b`. -/
theorem aeadIndCpaGame_buildInteractiveAeadAdvAvg3_eq (b : Bool) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A) b) true).toReal =
      E.probGame4Avg3 A b := by
  intro _ _
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  have : Nonempty (XiphosCompDom3 T → BitVec m) := ⟨fun _ => 0#m⟩
  let f := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) =>
    avgCompDom3 fun H3 =>
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 E.baseTables H3)
        (fun _ => E.simDecapOracle pv)
  have hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun _ =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => interactiveProb_nonneg _ _ _) (Nat.cast_nonneg _),
     avg_le_of_forall_le _ 1 fun _ => interactiveProb_le_one _ _ _⟩
  rw [show aeadIndCpaGame ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A) b =
      (mlwrUniformDist Matrix Sample M).bind fun instK =>
        (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun instC =>
          (uniform T.AeadKey).bind fun kStar =>
            bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 by
    unfold aeadIndCpaGame buildInteractiveAeadAdvAvg3
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]; rfl]
  rw [three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M)
    (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1) (uniform T.AeadKey) f hf]
  have hswap4 : ∀ (g : (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
        (XiphosCompDom3 T → BitVec m) → ℝ)
      (μ : PMF (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey)),
      ∑ s, (μ s).toReal * avgCompDom3 (g s) =
        avgCompDom3 fun H3 => ∑ s, (μ s).toReal * g s H3 := fun g μ => by
    unfold avgCompDom3
    have h1 : ∀ s, (μ s).toReal * ((∑ H3, g s H3) / (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)) =
        (∑ H3, (μ s).toReal * g s H3) / (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ) := fun s => by
      rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [h1, ← Finset.sum_div]; congr 1; exact Finset.sum_comm
  exact hswap4 _ _

/-- **Honest residual structure after `CompDom3` collision discharge.**
Unlike `InteractiveClosureFoBridge`, **neither `hCollStep` nor any `hGame1AvgMatch` is assumed**:
- `hCollStep` is discharged internally by `xiphos_game1Avg3_to_noCollAvg3_prob_le` on the single
  `DB (XiphosCompDom3 T) m` state.
- All five games are genuinely averaged over uniform `(H_ct, H_pk, H_FO)` (and uniform `r*` in
  Game 2, proved equal to unprogrammed uniform `H_FO` in Game 1 by `avg_foReprog_eq_avg_unif`).
Only the two genuine multi-round adaptive quantum-classical coupling steps remain explicit:
- `hExtResidual`: coupling the live adaptive multi-round `D_FO`-extracted no-collision
  `CompDom3` state (and classical `O_dec` reading live `(H_ct, H_pk, H_FO)`) to
  `.unextractedValidCt`, `.unpublishedDivForge`, `ε_ik`, `γ`-spreadness, and `aeadForge`.
- `hFfpResidual`: coupling the multi-round `.ffpWitness` event probability to
  `2 * (qD + 1) * mFfpNgAdvantage`. -/
structure CompressedClosureFoResidual (Z_ffp : Type) [Fintype Z_ffp]
    (γ : ℕ) (ε_ik aeadForge : ℝ) where
  /-- Intermediate acceptance probability after `D_FO` online extraction. -/
  probExt : Bool → ℝ
  /-- Extracted `M-FFP-NG` adversary. -/
  ffpAdv : Bool → MFfpNgAdversary T M m Z_ffp (A.qRO .H_FO)
  /-- Explicit residual: multi-round adaptive extraction / spread / `ε_ik` / AEAD coupling on the
  no-collision `CompDom3` state. -/
  hExtResidual : ∀ b,
    |E.probNoCollAvg3 A b - probExt b| ≤ ε_ik + gammaSpreadError qD (A.qRO .H_FO) γ + aeadForge
  /-- Explicit residual: multi-round adaptive `.ffpWitness` reduction to `mFfpNgAdvantage`. -/
  hFfpResidual : ∀ b,
    |probExt b - E.probGame2Avg3 A b| ≤
      2 * ((qD : ℝ) + 1) *
        mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (ffpAdv b)

/-- **Full Interactive 7-Oracle QROM Theorem 1 (Berik U-12 Zero-`s` Leakage, `hCollStep`
discharged internally on `CompDom3`).** -/
theorem xiphos_full_interactive_qrom_u12_zero_s_leakage_prob_le {γ : ℕ}
    {Z_ffp : Type} [Fintype Z_ffp] {ε_ik aeadForge : ℝ}
    (R : CompressedClosureFoResidual E A Z_ffp γ ε_ik aeadForge) (b : Bool) :
    |E.probGame1Avg3 A b - E.probGame2Avg3 A b| ≤
      closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct) (A.qRO .H_pk) m γ
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (R.ffpAdv b))
        ε_ik aeadForge := by
  have hColl := xiphos_game1Avg3_to_noCollAvg3_prob_le E A b
  have hExt := R.hExtResidual b
  have hFfp := R.hFfpResidual b
  unfold closureFoSimBound
  linarith [abs_sub_le (E.probGame1Avg3 A b) (E.probNoCollAvg3 A b) (R.probExt b),
    abs_sub_le (E.probGame1Avg3 A b) (R.probExt b) (E.probGame2Avg3 A b)]

/-- **Full Interactive 7-Oracle QROM End-to-End IND-CCA2 + Berik U-12 Theorem.** Chains all five
uniform-`(H_ct, H_pk, H_FO)` games for one `InteractiveXiphosQAdv`, discharging Hops 0→1, 2→3,
3→4, Game 4 AEAD, and Hop 1→2 `CompDom3` collision exclusion internally under the explicit
`CompressedClosureFoResidual` (zero `hGame1AvgMatch` hypothesis). -/
theorem xiphos_full_interactive_qrom_ind_cca2_u12_prob_le {γ : ℕ}
    {Z_ffp : Type} [Fintype Z_ffp] {ε_ik aeadForge : ℝ}
    (R : CompressedClosureFoResidual E A Z_ffp γ ε_ik aeadForge) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    |E.probGame0Avg3 A false - E.probGame0Avg3 A true| ≤
      ((2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
          2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
        closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct) (A.qRO .H_pk) m γ
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv false)) ε_ik aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A false).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) /
            Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (buildGame34Avg3Data E A false).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A false).ctDist).toReal)) +
      ((2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
          2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
        closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct) (A.qRO .H_pk) m γ
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv true)) ε_ik aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A true).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) /
            Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (buildGame34Avg3Data E A true).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A true).ctDist).toReal)) +
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hbit (b : Bool) :
      |E.probGame0Avg3 A b - E.probGame4Avg3 A b| ≤
        (2 * (A.qRO .H_div : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
          2 * (A.qRO .H_fb : ℝ) / Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ)) +
        closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct) (A.qRO .H_pk) m γ
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv b)) ε_ik aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A b).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) /
            Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (buildGame34Avg3Data E A b).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A b).ctDist).toReal) := by
    have h01 := xiphos_game0Avg3_to_game1Avg3_prob_le E A b
    have h12 := xiphos_full_interactive_qrom_u12_zero_s_leakage_prob_le E A R b
    have h23 := qrom_game23_o2h_prob_le (buildGame23Avg3Data E A b)
    rw [(buildGame23Avg3Data_wire E A b).1, (buildGame23Avg3Data_wire E A b).2] at h23
    have h34 := qrom_game34_mlwr_prob_le (buildGame34Avg3Data E A b)
    rw [(buildGame34Avg3Data_wire E A b).1, (buildGame34Avg3Data_wire E A b).2] at h34
    linarith [abs_sub_le (E.probGame0Avg3 A b) (E.probGame1Avg3 A b) (E.probGame2Avg3 A b),
      abs_sub_le (E.probGame2Avg3 A b) (E.probGame3Avg3 A b) (E.probGame4Avg3 A b),
      abs_sub_le (E.probGame0Avg3 A b) (E.probGame2Avg3 A b) (E.probGame4Avg3 A b)]
  have h4 : |E.probGame4Avg3 A false - E.probGame4Avg3 A true| ≤
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal := by
    have := aead_false_sub_true_toReal_le ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)
    rwa [aeadIndCpaGame_buildInteractiveAeadAdvAvg3_eq E A false,
      aeadIndCpaGame_buildInteractiveAeadAdvAvg3_eq E A true] at this
  have ht1 := abs_sub_le (E.probGame0Avg3 A false) (E.probGame4Avg3 A false) (E.probGame4Avg3 A true)
  have ht2 := abs_sub_le (E.probGame0Avg3 A false) (E.probGame4Avg3 A true) (E.probGame0Avg3 A true)
  rw [abs_sub_comm (E.probGame4Avg3 A true) (E.probGame0Avg3 A true)] at ht2
  linarith [hbit false, hbit true]

end FullInteractive

/-! ## Deployed-literal full interactive QROM capstones (Xiphos-768 and Xiphos-1024) -/

section FullCapstones

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {qD qH γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
  {ε_ik aeadForge : ℝ}
  (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask (10 ^ 6) 256)
  (A : InteractiveXiphosQAdv T (10 ^ 6) 256 qD W)
  (R : CompressedClosureFoResidual E A Z_ffp γ ε_ik aeadForge)
  (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
  (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
  (hqRO : ∀ i, A.qRO i ≤ qH)

include hSeed hSS hqRO in
private theorem full_interactive_qrom_256_bound :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    |E.probGame0Avg3 A false - E.probGame0Avg3 A true| ≤
      qromStatOverhead qH qD γ +
      2 * ((qD : ℝ) + 1) *
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv false) +
         mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (R.ffpAdv true)) +
      2 * ε_ik + 2 * aeadForge +
      (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
          (buildGame23Avg3Data E A false).owCpaFindProb) +
       2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
          (buildGame23Avg3Data E A true).owCpaFindProb)) +
      ((mlwrAdvantage E.keyCfg (10 ^ 6) (buildGame34Avg3Data E A false).keysDist).toReal +
       (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A false).ctDist).toReal +
       (mlwrAdvantage E.keyCfg (10 ^ 6) (buildGame34Avg3Data E A true).keysDist).toReal +
       (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A true).ctDist).toReal) +
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal := by
  intro _ _
  have hmain := xiphos_full_interactive_qrom_ind_cca2_u12_prob_le E A R
  rw [hSeed, hSS, sqrt_two_pow_256_eq] at hmain
  have hdiv : (A.qRO .H_div : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_div)
  have hfb : (A.qRO .H_fb : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_fb)
  have hkdf : (A.qRO .H_KDF : ℝ) ≤ qH := Nat.cast_le.mpr (hqRO .H_KDF)
  have h01 : 2 * (A.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (A.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ) ≤
      4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
    calc _ ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
      _ = _ := by ring
  have hkdf_le : 2 * (A.qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
  have hfo (b : Bool) := closureFoSimBound_256_le (qD := qD) (γ := γ) rfl hqRO
    (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (R.ffpAdv b))
    ε_ik aeadForge
  have hstat :
      2 * (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) = qromStatOverhead qH qD γ := by
    unfold qromStatOverhead qromCollBound; ring
  linarith [hfo false, hfo true]

include hSeed hSS hqRO in
/-- **Xiphos-768 Full Interactive 7-Oracle QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`).**
Uses the simultaneous `CompDom3` compressed-oracle collision discharge (`hCollStep` closed) on
uniform `(H_ct, H_pk, H_FO)` with zero `hGame1AvgMatch` hypothesis. -/
theorem xiphos768_full_interactive_qrom_capstone :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |E.probGame0Avg3 A false - E.probGame0Avg3 A true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
              (R.ffpAdv false) +
           mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
              (R.ffpAdv true)) +
        2 * ε_ik + 2 * aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A false).owCpaFindProb) +
         2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A true).owCpaFindProb)) +
        ((mlwrAdvantage E.keyCfg (10 ^ 6) (buildGame34Avg3Data E A false).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A false).ctDist).toReal +
         (mlwrAdvantage E.keyCfg (10 ^ 6) (buildGame34Avg3Data E A true).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal :=
  ⟨xiphos768_qrom_bridge_eq.1, full_interactive_qrom_256_bound E A R hSeed hSS hqRO⟩

include hSeed hSS hqRO in
/-- **Xiphos-1024 Full Interactive 7-Oracle QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`).**
Uses the simultaneous `CompDom3` compressed-oracle collision discharge (`hCollStep` closed) on
uniform `(H_ct, H_pk, H_FO)` with zero `hGame1AvgMatch` hypothesis. -/
theorem xiphos1024_full_interactive_qrom_capstone :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |E.probGame0Avg3 A false - E.probGame0Avg3 A true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
              (R.ffpAdv false) +
           mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
              (R.ffpAdv true)) +
        2 * ε_ik + 2 * aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A false).owCpaFindProb) +
         2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (buildGame23Avg3Data E A true).owCpaFindProb)) +
        ((mlwrAdvantage E.keyCfg (10 ^ 6) (buildGame34Avg3Data E A false).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A false).ctDist).toReal +
         (mlwrAdvantage E.keyCfg (10 ^ 6) (buildGame34Avg3Data E A true).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (buildGame34Avg3Data E A true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdvAvg3 E A)).toReal :=
  ⟨xiphos1024_qrom_bridge_eq.1, full_interactive_qrom_256_bound E A R hSeed hSS hqRO⟩

end FullCapstones

end Xiphos.QROM
