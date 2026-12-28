module

public import Xiphos.QROM.HonestExperiment
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Partially Decompressed Mixed Execution with Programmed Compressed `H_FO`

Decompresses `H_ct` and `H_pk` into the outer classical average while keeping **only `H_FO`**
compressed in `D_FO : DB (T.Msg × T.PkHash) m`. The challenge point `x* = (m*, h_{j*})` is
overridden by ordinary XOR with `r*` at `x*` and by `compOLocal` elsewhere, avoiding `CompDom3`
routing and preserving `D_FO x* = none` across the entire execution.

## What is here

* **Programmed compressed oracle**: `dbEmptyAt`, `progCompO`, `progCompO_isUnitary`,
  `progCompO_involutive`, `programmed_compO_preserves_empty`, `progCompO_dbSupportLe`, and
  `progCompO_eq_compO_on_outside`.
* **Partial decompression away from `x*`**: `decompExceptLift`, `stdOProg`,
  `decompExceptLift_progCompO`, `progTableOfDB`, and `dbEmptyTotalExcept`.
* **Interactive mixed live execution**: `MixedLivePurifiedReg`, `stdRecordMixedRespUnitary`,
  `compRecordMixedRespUnitary`, `runMixedLiveStd`, `runMixedLive`,
  `mixed_live_preserves_empty`, `mixed_live_equiv_uniform_conditioned`, and
  `mixed_live_equiv_uniform`.
* **Single-coordinate collapse (for `LocalValidation`)**:
  `compRecordMixedRespUnitary_single_coord` reduces `compRecordMixedRespUnitary` to local
  decompression at the single queried coordinate when `respOf` reads only one `H_FO` entry.
* **Honest Xiphos specialization**: `runHonestMixedLive`, `honest_mixed_live_preserves_empty`,
  `honest_mixed_live_equiv_uniform`, and `avg_honest_mixed_live_eq_probHonestGame1`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped InnerProductSpace

-- Align `Fintype` instances for `DecapQuery T` and `U12Outcome α` with `InteractiveQROM`.
attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Elementary basis-permutation and support helpers -/

/-- An involutive basis permutation induces a unitary operator on `QState α`. -/
private theorem involUnitary_isUnitaryMC' {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-- Invariant asserting that coordinate `xStar` of the compressed database is always `none`. -/
def dbEmptyAt {X Z : Type*} {m : ℕ} (xStar : X)
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ x y z D, (D xStar).isSome → ψ (x, y, z, D) = 0

/-- `compInitState` satisfies `dbEmptyAt xStar` for every coordinate `xStar`. -/
theorem dbEmptyAt_compInitState {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (xStar : X) :
    dbEmptyAt xStar (compInitState A) := by
  intro x y z D hsome
  have hne : D xStar ≠ emptyDB X m xStar := by
    intro h; simp [emptyDB] at h; simp [h] at hsome
  have hdne : D ≠ emptyDB X m := fun h => hne (congrFun h xStar)
  simp [compInitState, tensorDB_apply, QState.basis, EuclideanSpace.single, hdne.symm]

/-- `liftAdvOp U` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_liftAdvOp {X Z : Type*} {m : ℕ} (xStar : X)
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (liftAdvOp U ψ) := by
  intro x y z D hsome
  rw [liftAdvOp_apply,
    show (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D)) = 0 by
      ext ⟨x', y', z'⟩; exact hψ x' y' z' D hsome, map_zero]
  rfl

/-- `dbPropProj P` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_dbPropProj {X Z : Type*} {m : ℕ} (xStar : X)
    (P : DB X m → Prop) [DecidablePred P]
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (dbPropProj P ψ) := by
  intro x y z D hsome
  change (if P D then ψ (x, y, z, D) else 0) = 0
  simp [hψ x y z D hsome]

/-- `compO m` preserves `dbEmptyAt xStar` whenever the query register avoids `xStar`. -/
theorem compO_preserves_empty_of_ne {X Z : Type*} [DecidableEq X] {m : ℕ} (xStar : X)
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbEmptyAt xStar ψ)
    (hne : ∀ y z D, ψ (xStar, y, z, D) = 0) :
    dbEmptyAt xStar (compO m ψ) := by
  intro x y z D hsome
  by_cases hx : x = xStar
  · subst hx
    have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
      ext ⟨y', d'⟩; exact hne y' z _
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [hz, map_zero]; rfl
  · have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
      ext ⟨y', d'⟩
      exact hψ x y' z (Function.update D x d') (by rwa [Function.update_of_ne (Ne.symm hx)])
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [hz, map_zero]; rfl

/-! ## Programmed compressed oracle `progCompO` -/

/-- **Programmed compressed random oracle.** At the single challenge point `xStar`, acts by
ordinary bitwise XOR with `rStar` without touching `D xStar`. At every `x ≠ xStar`, acts as the
standard local compressed oracle `compOLocal m`. -/
noncomputable def progCompO {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    if t.1 = xStar then
      ψ (t.1, t.2.1 ^^^ rStar, t.2.2.1, t.2.2.2)
    else
      compOLocal m (WithLp.toLp 2 fun p =>
        ψ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2)) (t.2.1, t.2.2.2 t.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    by_cases hx : x = xStar
    · simp [hx]
    · simp only [hx, ↓reduceIte, PiLp.add_apply]
      have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          (ψ + φ) (x, p.1, z, Function.update D x p.2)) =
        (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) +
        (WithLp.toLp 2 fun p => φ (x, p.1, z, Function.update D x p.2)) := by
        ext ⟨y', d'⟩; rfl
      exact congrArg (fun f : QState (BitVec m × Option (BitVec m)) => f (y, D x))
        ((congrArg (compOLocal m) harg).trans (map_add (compOLocal m) _ _))
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    by_cases hx : x = xStar
    · simp [hx]
    · simp only [hx, ↓reduceIte, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
      have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          (c • ψ) (x, p.1, z, Function.update D x p.2)) =
        c • (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) := by
        ext ⟨y', d'⟩; rfl
      exact congrArg (fun f : QState (BitVec m × Option (BitVec m)) => f (y, D x))
        ((congrArg (compOLocal m) harg).trans (map_smul (compOLocal m) c _))

/-- `progCompO` on a basis state querying `xStar` performs ordinary XOR with `rStar`. -/
@[simp] theorem progCompO_apply_self {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) (ψ : QState (X × BitVec m × Z × DB X m))
    (y : BitVec m) (z : Z) (D : DB X m) :
    progCompO m xStar rStar ψ (xStar, y, z, D) = ψ (xStar, y ^^^ rStar, z, D) := by
  simp [progCompO]

/-- `progCompO` on a basis state querying `x ≠ xStar` agrees identically with `compO m`. -/
@[simp] theorem progCompO_apply_ne {X Z : Type*} [DecidableEq X] (m : ℕ)
    {xStar x : X} (hx : x ≠ xStar) (rStar : BitVec m) (ψ : QState (X × BitVec m × Z × DB X m))
    (y : BitVec m) (z : Z) (D : DB X m) :
    progCompO m xStar rStar ψ (x, y, z, D) = compO m ψ (x, y, z, D) := by
  simp [progCompO, hx]; rfl

/-- `progCompO` is involutive. -/
theorem progCompO_apply_self_inv {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) (ψ : QState (X × BitVec m × Z × DB X m)) :
    progCompO m xStar rStar (progCompO m xStar rStar ψ) = ψ := by
  ext ⟨x, y, z, D⟩
  by_cases hx : x = xStar
  · subst hx; simp [BitVec.xor_assoc]
  · rw [progCompO_apply_ne m hx]
    have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        progCompO m xStar rStar ψ (x, p.1, z, Function.update D x p.2)) =
      compOLocal m (WithLp.toLp 2 fun q => ψ (x, q.1, z, Function.update D x q.2)) := by
      ext ⟨y', d'⟩
      rw [progCompO_apply_ne m hx]
      change compOLocal m (WithLp.toLp 2 fun q =>
        ψ (x, q.1, z, Function.update (Function.update D x d') x q.2))
        (y', Function.update D x d' x) = _
      simp only [Function.update_idem, Function.update_self]
    change compOLocal m (WithLp.toLp 2 fun p =>
      progCompO m xStar rStar ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = ψ (x, y, z, D)
    rw [harg]
    have h2 := congrArg (· (y, D x))
      (LinearMap.congr_fun (compOLocal_involutive m)
        (WithLp.toLp 2 fun q => ψ (x, q.1, z, Function.update D x q.2)))
    simpa [Function.update_eq_self] using h2

/-- `progCompO` is unitary. -/
theorem progCompO_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ)
    (xStar : X) (rStar : BitVec m) :
    IsUnitary (progCompO (Z := Z) m xStar rStar) := by
  intro ψ φ
  have hsum_inner : ∀ (f g : QState (X × BitVec m × Z × DB X m)),
      ⟪f, g⟫_ℂ = ∑ x : X, ∑ y : BitVec m, ∑ z : Z, ∑ D : DB X m,
        starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D) := fun f g => by
    rw [QState.inner_eq_sum]
    simp_rw [Fintype.sum_prod_type]
  rw [hsum_inner, hsum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = xStar
  · subst hx
    simp only [progCompO_apply_self]
    exact Fintype.sum_equiv (bitVecXorEquiv rStar)
      (fun y => ∑ z : Z, ∑ D : DB X m,
        starRingEnd ℂ (ψ (x, y ^^^ rStar, z, D)) * φ (x, y ^^^ rStar, z, D))
      (fun y => ∑ z : Z, ∑ D : DB X m,
        starRingEnd ℂ (ψ (x, y, z, D)) * φ (x, y, z, D))
      (fun _ => rfl)
  · simp_rw [progCompO_apply_ne m hx]
    have hfib : ∀ (f g : QState (X × BitVec m × Z × DB X m)),
        ∑ y : BitVec m, ∑ z : Z, ∑ D : DB X m, starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D) =
        ∑ z : Z, ∑ D_rest : DBRest X m x, ∑ p : BitVec m × Option (BitVec m),
          starRingEnd ℂ (f (x, p.1, z, dbMerge x D_rest p.2)) *
            g (x, p.1, z, dbMerge x D_rest p.2) := fun f g => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hre : ∀ (y : BitVec m),
          ∑ D : DB X m, starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D) =
            ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m),
              starRingEnd ℂ (f (x, y, z, dbMerge x D_rest d)) *
                g (x, y, z, dbMerge x D_rest d) := fun y => by
        rw [show (∑ D : DB X m, starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D)) =
            ∑ p : DBRest X m x × Option (BitVec m),
              starRingEnd ℂ (f (x, y, z, dbMerge x p.1 p.2)) *
                g (x, y, z, dbMerge x p.1 p.2) from
            (Fintype.sum_equiv (dbSplitEquiv m x).symm _
              (fun D => starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D)) (fun _ => rfl)).symm,
          Fintype.sum_prod_type]
      simp_rw [hre]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun D_rest _ =>
        (Fintype.sum_prod_type fun p : BitVec m × Option (BitVec m) =>
          starRingEnd ℂ (f (x, p.1, z, dbMerge x D_rest p.2)) *
            g (x, p.1, z, dbMerge x D_rest p.2)).symm
    rw [hfib, hfib]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun D_rest _ => ?_
    have hu := compOLocal_isUnitary m
      (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2))
      (WithLp.toLp 2 fun p => φ (x, p.1, z, dbMerge x D_rest p.2))
    simpa [QState.inner_eq_sum, compO_apply_merge] using hu

/-- **Programmed compressed oracle preserves `D xStar = none`.** Arbitrary `progCompO` queries —
both at `xStar` and away from `xStar` — leave `D xStar` empty identically. -/
theorem programmed_compO_preserves_empty {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (progCompO m xStar rStar ψ) := by
  intro x y z D hsome
  by_cases hx : x = xStar
  · subst hx; rw [progCompO_apply_self]; exact hψ x (y ^^^ rStar) z D hsome
  · rw [progCompO_apply_ne m hx]
    have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
      ext ⟨y', d'⟩
      exact hψ x y' z (Function.update D x d') (by rwa [Function.update_of_ne (Ne.symm hx)])
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [hz, map_zero]; rfl

/-- `progCompO` increases `dbSize` support by at most `1`. -/
theorem progCompO_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] {m k : ℕ}
    (xStar : X) (rStar : BitVec m) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hψ : dbSupportLe k ψ) :
    dbSupportLe (k + 1) (progCompO m xStar rStar ψ) := by
  intro x y z D hD
  by_cases hx : x = xStar
  · subst hx; rw [progCompO_apply_self]; exact hψ x (y ^^^ rStar) z D (by omega)
  · rw [progCompO_apply_ne m hx]; exact compO_dbSupportLe hψ x y z D hD

/-- On any state querying strictly outside `xStar`, `progCompO` agrees identically with `compO`. -/
theorem progCompO_eq_compO_on_outside {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hout : ∀ y z D, ψ (xStar, y, z, D) = 0) :
    progCompO m xStar rStar ψ = compO m ψ := by
  ext ⟨x, y, z, D⟩
  by_cases hx : x = xStar
  · subst hx
    rw [progCompO_apply_self, hout]
    have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
        ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
      ext ⟨y', d'⟩; exact hout y' z _
    change 0 = compOLocal m (WithLp.toLp 2 fun p =>
      ψ (x, p.1, z, Function.update D x p.2)) (y, D x)
    rw [hz, map_zero]; rfl
  · exact progCompO_apply_ne m hx rStar ψ y z D

/-! ## Partial decompression away from `xStar` and exact intertwining -/

/-- Decompress every database coordinate `x ≠ xStar`, leaving `D xStar` untouched. -/
noncomputable def decompExceptLift {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (xStar : X) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    ∑ D'_rest : DBRest X m xStar,
      (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (t.2.2.2 u.1) (D'_rest u)) *
        ψ (t.1, t.2.1, t.2.2.1, dbMerge xStar D'_rest (t.2.2.2 xStar))
  map_add' ψ φ := by ext ⟨a, b, z, D⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext ⟨a, b, z, D⟩; simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate formula for `decompExceptLift m xStar`. -/
theorem decompExceptLift_apply {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (xStar : X)
    (ψ : QState (X × BitVec m × Z × DB X m)) (a : X) (b : BitVec m) (z : Z) (D : DB X m) :
    decompExceptLift m xStar ψ (a, b, z, D) =
      ∑ D'_rest : DBRest X m xStar,
        (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
          ψ (a, b, z, dbMerge xStar D'_rest (D xStar)) := rfl

private theorem prod_stdDecompMat_mul_self_except {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (f g : α → Option (BitVec m)) :
    (∑ h : α → Option (BitVec m),
      (∏ u : α, stdDecompMat m (f u) (h u)) * (∏ u : α, stdDecompMat m (h u) (g u))) =
      if f = g then (1 : ℂ) else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun u d => stdDecompMat m (f u) d * stdDecompMat m d (g u))]
  simp_rw [stdDecompMat_mul_self]
  by_cases heq : f = g
  · subst heq; simp
  · rw [ite_eq_right heq]
    have ⟨u, hu⟩ : ∃ u, f u ≠ g u := by by_contra h; push Not at h; exact heq (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

/-- `decompExceptLift m xStar` is involutive. -/
theorem decompExceptLift_apply_self {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (xStar : X)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompExceptLift m xStar (decompExceptLift m xStar ψ) = ψ := by
  ext ⟨a, b, z, D⟩
  set D_rest : DBRest X m xStar := fun u => D u.1
  set d₀ : Option (BitVec m) := D xStar
  have hD : D = dbMerge xStar D_rest d₀ := funext fun x => by
    by_cases h : x = xStar <;> simp [h, D_rest, d₀]
  simp only [decompExceptLift_apply, dbMerge_self]
  have hstep : ∀ D'_rest : DBRest X m xStar,
      (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
        ∑ D''_rest : DBRest X m xStar,
          (∏ u, stdDecompMat m (dbMerge xStar D'_rest d₀ u.1) (D''_rest u)) *
            ψ (a, b, z, dbMerge xStar D''_rest d₀) =
      (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
        ∑ D''_rest : DBRest X m xStar,
          (∏ u, stdDecompMat m (D'_rest u) (D''_rest u)) *
            ψ (a, b, z, dbMerge xStar D''_rest d₀) := fun D'_rest => by
    congr 1; refine Finset.sum_congr rfl fun D''_rest _ => ?_
    congr 1; exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]
  have h1 :
      (∑ D'_rest : DBRest X m xStar,
        (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          ∑ D''_rest : DBRest X m xStar,
            (∏ u, stdDecompMat m (dbMerge xStar D'_rest d₀ u.1) (D''_rest u)) *
              ψ (a, b, z, dbMerge xStar D''_rest d₀)) =
      ∑ D'_rest : DBRest X m xStar,
        (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
          ∑ D''_rest : DBRest X m xStar,
            (∏ u, stdDecompMat m (D'_rest u) (D''_rest u)) *
              ψ (a, b, z, dbMerge xStar D''_rest d₀) :=
    Finset.sum_congr rfl fun D'_rest _ => hstep D'_rest
  have h2 :
      (∑ D'_rest : DBRest X m xStar,
        (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
          ∑ D''_rest : DBRest X m xStar,
            (∏ u, stdDecompMat m (D'_rest u) (D''_rest u)) *
              ψ (a, b, z, dbMerge xStar D''_rest d₀)) =
      ∑ D''_rest : DBRest X m xStar,
        (∑ D'_rest : DBRest X m xStar,
          (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
          (∏ u, stdDecompMat m (D'_rest u) (D''_rest u))) *
        ψ (a, b, z, dbMerge xStar D''_rest d₀) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D''_rest _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun D'_rest _ => by ring
  calc (∑ D'_rest : DBRest X m xStar,
        (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          ∑ D''_rest : DBRest X m xStar,
            (∏ u, stdDecompMat m (dbMerge xStar D'_rest d₀ u.1) (D''_rest u)) *
              ψ (a, b, z, dbMerge xStar D''_rest d₀))
      = ∑ D''_rest : DBRest X m xStar,
          (∑ D'_rest : DBRest X m xStar,
            (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
            (∏ u, stdDecompMat m (D'_rest u) (D''_rest u))) *
          ψ (a, b, z, dbMerge xStar D''_rest d₀) := h1.trans h2
    _ = ∑ D''_rest : DBRest X m xStar,
          (if D_rest = D''_rest then (1 : ℂ) else 0) * ψ (a, b, z, dbMerge xStar D''_rest d₀) :=
        Finset.sum_congr rfl fun D''_rest _ =>
          congrArg (· * _) (prod_stdDecompMat_mul_self_except m D_rest D''_rest)
    _ = ψ (a, b, z, D) := by
        rw [Finset.sum_eq_single D_rest (fun _ _ h => by simp [h.symm]) (by simp)]
        simp [← hD]

/-- `decompExceptLift m xStar` is self-adjoint. -/
theorem decompExceptLift_selfAdjoint {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (xStar : X) (ψ φ : QState (X × BitVec m × Z × DB X m)) :
    ⟪decompExceptLift m xStar ψ, φ⟫_ℂ = ⟪ψ, decompExceptLift m xStar φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ => ?_
  have hre : ∀ (F : DB X m → ℂ),
      ∑ D : DB X m, F D =
        ∑ d₀ : Option (BitVec m), ∑ D_rest : DBRest X m xStar, F (dbMerge xStar D_rest d₀) :=
    fun F => by
      have h1 : ∑ D : DB X m, F D =
          ∑ p : DBRest X m xStar × Option (BitVec m), F (dbMerge xStar p.1 p.2) :=
        (Fintype.sum_equiv (dbSplitEquiv m xStar).symm _ F (fun _ => rfl)).symm
      rw [h1, Fintype.sum_prod_type_right]
  rw [hre, hre]; refine Finset.sum_congr rfl fun d₀ _ => ?_
  have hL : ∀ D_rest : DBRest X m xStar,
      decompExceptLift m xStar ψ (a, b, z, dbMerge xStar D_rest d₀) =
        ∑ D'_rest : DBRest X m xStar,
          (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D_rest u) (D'_rest u)) *
            ψ (a, b, z, dbMerge xStar D'_rest d₀) := fun D_rest => by
    rw [decompExceptLift_apply, dbMerge_self]
    exact Finset.sum_congr rfl fun D'_rest _ =>
      congrArg (· * _) (Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2])
  have hR : ∀ D'_rest : DBRest X m xStar,
      decompExceptLift m xStar φ (a, b, z, dbMerge xStar D'_rest d₀) =
        ∑ D_rest : DBRest X m xStar,
          (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D'_rest u) (D_rest u)) *
            φ (a, b, z, dbMerge xStar D_rest d₀) := fun D'_rest => by
    rw [decompExceptLift_apply, dbMerge_self]
    exact Finset.sum_congr rfl fun D_rest _ =>
      congrArg (· * _) (Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2])
  simp_rw [hL, hR, map_sum, map_mul, map_prod, star_stdDecompMat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D'_rest _ => Finset.sum_congr rfl fun D_rest _ => ?_
  have hsym : (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D_rest u) (D'_rest u)) =
      ∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D'_rest u) (D_rest u) :=
    Finset.prod_congr rfl fun u _ => stdDecompMat_symm m _ _
  rw [hsym]; ring

/-- `decompExceptLift m xStar` is unitary. -/
theorem decompExceptLift_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (xStar : X) : IsUnitary (decompExceptLift (X := X) (Z := Z) m xStar) := fun ψ φ => by
  rw [decompExceptLift_selfAdjoint, decompExceptLift_apply_self]

/-- `liftAdvOp U` commutes identically with `decompExceptLift m xStar`. -/
theorem liftAdvOp_comm_decompExceptLift {X Z : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X)
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompExceptLift m xStar (liftAdvOp U ψ) = liftAdvOp U (decompExceptLift m xStar ψ) := by
  ext ⟨a, b, z, D⟩
  simp only [decompExceptLift_apply, liftAdvOp_apply]
  have hv : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
      ∑ D'_rest : DBRest X m xStar,
        (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
          ψ (s.1, s.2.1, s.2.2, dbMerge xStar D'_rest (D xStar))) =
    ∑ D'_rest : DBRest X m xStar,
      (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) •
        WithLp.toLp 2 fun s : X × BitVec m × Z =>
          ψ (s.1, s.2.1, s.2.2, dbMerge xStar D'_rest (D xStar)) := by
    ext s
    rw [WithLp.ofLp_sum]
    simp
  have hlin := congrArg U hv
  rw [map_sum] at hlin
  have hval := congrArg (· (a, b, z)) hlin
  rw [WithLp.ofLp_sum] at hval
  simpa [map_smul, PiLp.smul_apply] using hval.symm

/-- `decompExceptLift m xStar` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_decompExceptLift {X Z : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (decompExceptLift m xStar ψ) := by
  intro a b z D hsome
  rw [decompExceptLift_apply]
  refine Finset.sum_eq_zero fun D'_rest _ => ?_
  rw [hψ a b z (dbMerge xStar D'_rest (D xStar)) (by simpa using hsome), mul_zero]

/-- Standard-basis programmed oracle: XORs with `rStar` at `xStar` and applies `stdO m` away
from `xStar`. -/
def stdOProg {X Z : Type*} [DecidableEq X] (m : ℕ) (xStar : X) (rStar : BitVec m) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  involUnitary fun t =>
    if t.1 = xStar then (t.1, t.2.1 ^^^ rStar, t.2.2.1, t.2.2.2)
    else match t.2.2.2 t.1 with
      | none => t
      | some v => (t.1, t.2.1 ^^^ v, t.2.2.1, t.2.2.2)

/-- `stdOProg` is unitary. -/
theorem stdOProg_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (xStar : X) (rStar : BitVec m) :
    IsUnitary (stdOProg (Z := Z) m xStar rStar) :=
  involUnitary_isUnitaryMC' fun ⟨x, y, z, D⟩ => by
    dsimp only
    by_cases hx : x = xStar
    · simp [hx, BitVec.xor_assoc]
    · simp only [hx, ↓reduceIte]; cases hD : D x <;> simp [hx, hD, BitVec.xor_assoc]

/-- Split a product over `{x' : X // x' ≠ xStar}` into the single factor at `x ≠ xStar` and the
remaining coordinates `{x' : X // x' ≠ xStar ∧ x' ≠ x}`. -/
private theorem prod_except_split {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    {xStar x : X} (hx : x ≠ xStar) (f g : DB X m) :
    (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (f u.1) (g u.1)) =
      stdDecompMat m (f x) (g x) *
        ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (f v.1) (g v.1) := by
  let u₀ : {x' : X // x' ≠ xStar} := ⟨x, hx⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
  congr 1
  exact Finset.prod_bij (fun u hu => ⟨u.1, u.2, fun e => (Finset.mem_erase.mp hu).1 (Subtype.ext e)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun v _ => ⟨⟨v.1, v.2.1⟩, Finset.mem_erase.mpr ⟨fun e => v.2.2 (congrArg Subtype.val e),
      Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

/-- **Exact intertwining:** decompressing away from `xStar` intertwines `progCompO` with
`stdOProg` on every state (with no support precondition). -/
theorem decompExceptLift_progCompO {X Z : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X) (rStar : BitVec m) (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompExceptLift m xStar (progCompO m xStar rStar ψ) =
      stdOProg m xStar rStar (decompExceptLift m xStar ψ) := by
  ext ⟨x, y, z, D⟩
  by_cases hx : x = xStar
  · subst hx
    simp only [decompExceptLift_apply, progCompO_apply_self, stdOProg, involUnitary_apply,
      ↓reduceIte]
  · simp only [stdOProg, involUnitary_apply, hx, ↓reduceIte]
    rw [decompExceptLift_apply]
    let S2 := {x' : X // x' ≠ xStar ∧ x' ≠ x} → Option (BitVec m)
    let eRest : DBRest X m xStar ≃ Option (BitVec m) × S2 :=
      ⟨fun R => (R ⟨x, hx⟩, fun v => R ⟨v.1, v.2.1⟩),
       fun p u => if h : u.1 = x then p.1 else p.2 ⟨u.1, u.2, h⟩,
       fun R => funext fun u => by by_cases h : u.1 = x <;> [subst h; skip] <;> simp [*],
       fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun v => by simp [v.2.2])⟩
    have hmerge_x : ∀ (dx : Option (BitVec m)) (r : S2) (d₀ : Option (BitVec m)),
        dbMerge xStar (eRest.symm (dx, r)) d₀ x = dx := fun dx r d₀ => by
      simp [dbMerge_ne hx, eRest]
    have hmerge_upd : ∀ (dx dx' : Option (BitVec m)) (r : S2) (d₀ : Option (BitVec m)),
        Function.update (dbMerge xStar (eRest.symm (dx, r)) d₀) x dx' =
          dbMerge xStar (eRest.symm (dx', r)) d₀ := fun dx dx' r d₀ => funext fun x' => by
      by_cases h1 : x' = x
      · subst h1; simp [hmerge_x]
      · rw [Function.update_of_ne h1]
        by_cases h2 : x' = xStar
        · subst h2; simp
        · simp [dbMerge_ne h2, eRest, h1]
    have hre : (∑ D'_rest : DBRest X m xStar,
        (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
          progCompO m xStar rStar ψ (x, y, z, dbMerge xStar D'_rest (D xStar))) =
      ∑ r : S2, ∑ dx' : Option (BitVec m),
        (stdDecompMat m (D x) dx' *
          ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v)) *
          compOLocal m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, dbMerge xStar (eRest.symm (p.2, r)) (D xStar))) (y, dx') := by
      rw [show (∑ D'_rest : DBRest X m xStar,
            (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
              progCompO m xStar rStar ψ (x, y, z, dbMerge xStar D'_rest (D xStar))) =
          ∑ p : Option (BitVec m) × S2,
            (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (eRest.symm p u)) *
              progCompO m xStar rStar ψ (x, y, z, dbMerge xStar (eRest.symm p) (D xStar)) from
          (Fintype.sum_equiv eRest.symm _ _ fun _ => rfl).symm,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun dx' _ => ?_
      rw [show (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (eRest.symm (dx', r) u)) =
            ∏ u : {x' : X // x' ≠ xStar},
              stdDecompMat m (D u.1) (dbMerge xStar (eRest.symm (dx', r)) (D xStar) u.1) from
            Finset.prod_congr rfl fun u _ => by simp [dbMerge_ne u.2],
        prod_except_split m hx D (dbMerge xStar (eRest.symm (dx', r)) (D xStar)),
        progCompO_apply_ne m hx]
      congr 1
      · congr 1
        · exact congrArg (stdDecompMat m (D x)) (hmerge_x dx' r (D xStar))
        · refine Finset.prod_congr rfl fun v _ => ?_
          simp [dbMerge_ne v.2.1, eRest, v.2.2]
      · change compOLocal m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, Function.update (dbMerge xStar (eRest.symm (dx', r)) (D xStar)) x p.2))
            (y, dbMerge xStar (eRest.symm (dx', r)) (D xStar) x) = _
        rw [hmerge_x]
        refine congrArg (fun f : QState (BitVec m × Option (BitVec m)) => f (y, dx'))
          (congrArg (compOLocal m) ?_)
        ext ⟨y', d'⟩; simp [hmerge_upd]
    rw [hre]
    have hlhs : ∑ r : S2, ∑ dx' : Option (BitVec m),
          (stdDecompMat m (D x) dx' *
            ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v)) *
            compOLocal m (WithLp.toLp 2 fun p =>
              ψ (x, p.1, z, dbMerge xStar (eRest.symm (p.2, r)) (D xStar))) (y, dx') =
        ∑ r : S2, (∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v)) *
          xorLocal m (decompLocalPair m
            (WithLp.toLp 2 fun p =>
              ψ (x, p.1, z, dbMerge xStar (eRest.symm (p.2, r)) (D xStar)))) (y, D x) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      calc ∑ dx' : Option (BitVec m),
            (stdDecompMat m (D x) dx' *
              ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v)) *
              compOLocal m (WithLp.toLp 2 fun p =>
                ψ (x, p.1, z, dbMerge xStar (eRest.symm (p.2, r)) (D xStar))) (y, dx')
          = (∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v)) *
              decompLocalPair m (compOLocal m
                (WithLp.toLp 2 fun p =>
                  ψ (x, p.1, z, dbMerge xStar (eRest.symm (p.2, r)) (D xStar)))) (y, D x) := by
            rw [decompLocalPair_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun dx' _ => by ring
        _ = _ := by simp only [compOLocal, LinearMap.comp_apply, decompLocalPair_apply_self]
    rw [hlhs]
    have hre_rhs : ∀ y',
        decompExceptLift m xStar ψ (x, y', z, D) =
          ∑ r : S2, (∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v)) *
            decompLocalPair m (WithLp.toLp 2 fun p =>
              ψ (x, p.1, z, dbMerge xStar (eRest.symm (p.2, r)) (D xStar))) (y', D x) := by
      intro y'
      rw [decompExceptLift_apply,
        show (∑ D'_rest : DBRest X m xStar,
              (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
                ψ (x, y', z, dbMerge xStar D'_rest (D xStar))) =
            ∑ p : Option (BitVec m) × S2,
              (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (eRest.symm p u)) *
                ψ (x, y', z, dbMerge xStar (eRest.symm p) (D xStar)) from
            (Fintype.sum_equiv eRest.symm _ _ fun _ => rfl).symm,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [decompLocalPair_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dx' _ => ?_
      have hsp := prod_except_split m hx D (dbMerge xStar (eRest.symm (dx', r)) (D xStar))
      rw [hmerge_x] at hsp
      have hsp' : (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (eRest.symm (dx', r) u)) =
          stdDecompMat m (D x) dx' *
            ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (D v.1) (r v) := by
        convert hsp using 1
        · exact Finset.prod_congr rfl fun u _ => by simp [dbMerge_ne u.2]
        · congr 1; exact Finset.prod_congr rfl fun v _ => by simp [dbMerge_ne v.2.1, eRest, v.2.2]
      rw [hsp']; ring
    cases hDx : D x with
    | none => simp only [xorLocal_apply_none, hre_rhs y, hDx]
    | some v => simp only [xorLocal_apply_some, hre_rhs (y ^^^ v), hDx]

/-- Predicate characterizing databases that are empty at `xStar` and total everywhere else. -/
def dbEmptyTotalExcept {X : Type*} {m : ℕ} (xStar : X) (D : DB X m) : Prop :=
  D xStar = none ∧ ∀ x : X, x ≠ xStar → (D x).isSome

/-- Decidability of `dbEmptyTotalExcept xStar`. -/
instance instDecidablePredDbEmptyTotalExcept {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (xStar : X) :
    DecidablePred (dbEmptyTotalExcept (m := m) xStar) :=
  fun D => inferInstanceAs (Decidable (D xStar = none ∧ ∀ x : X, x ≠ xStar → (D x).isSome))

/-- Reconstruct a full table `X → BitVec m` from `D` by returning `rStar` at `xStar` and
`(D x).getD 0#m` elsewhere. -/
def progTableOfDB {X : Type*} [DecidableEq X] {m : ℕ} (xStar : X) (rStar : BitVec m)
    (D : DB X m) : X → BitVec m :=
  fun x => if x = xStar then rStar else (D x).getD (0#m)

/-- Evaluating `progTableOfDB` at `xStar` always returns `rStar`. -/
@[simp] theorem progTableOfDB_self {X : Type*} [DecidableEq X] {m : ℕ} (xStar : X)
    (rStar : BitVec m) (D : DB X m) : progTableOfDB xStar rStar D xStar = rStar := by
  simp [progTableOfDB]

/-- Encode a table `H : X → BitVec m` as a database empty at `xStar` and `some (H x)` elsewhere. -/
def progDbOfTable {X : Type*} [DecidableEq X] {m : ℕ} (xStar : X)
    (H : X → BitVec m) : DB X m :=
  fun x => if x = xStar then none else some (H x)

/-- `progDbOfTable xStar H` satisfies `dbEmptyTotalExcept xStar`. -/
theorem dbEmptyTotalExcept_progDbOfTable {X : Type*} [DecidableEq X] {m : ℕ}
    (xStar : X) (H : X → BitVec m) :
    dbEmptyTotalExcept xStar (progDbOfTable xStar H) :=
  ⟨by simp [progDbOfTable], fun x hx => by simp [progDbOfTable, hx]⟩

/-- Round-trip identity: `progTableOfDB xStar rStar (progDbOfTable xStar H) = programAt xStar rStar H`. -/
@[simp] theorem progTableOfDB_progDbOfTable {X : Type*} [DecidableEq X] {m : ℕ}
    (xStar : X) (rStar : BitVec m) (H : X → BitVec m) :
    progTableOfDB xStar rStar (progDbOfTable xStar H) = programAt xStar rStar H := by
  funext x; by_cases hx : x = xStar <;> simp [progTableOfDB, progDbOfTable, hx]

/-- Applying `decompExceptLift m xStar` to `emptyDB` yields a uniform superposition strictly over
databases satisfying `dbEmptyTotalExcept xStar`. -/
theorem decompExceptLift_emptyDB_apply {X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X) (D : DB X m) :
    (∑ D'_rest : DBRest X m xStar,
      (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
        (QState.basis (emptyDB X m)) (dbMerge xStar D'_rest (D xStar))) =
      if dbEmptyTotalExcept xStar D then
        ((1 / Real.sqrt (Fintype.card ({x' : X // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ)
      else 0 := by
  have hsingle : ∀ D'_rest : DBRest X m xStar,
      dbMerge xStar D'_rest (D xStar) = emptyDB X m ↔
        D xStar = none ∧ D'_rest = fun _ => none := fun D'_rest => by
    constructor
    · intro h
      refine ⟨by simpa [emptyDB] using congrFun h xStar, funext fun u => ?_⟩
      simpa [dbMerge_ne u.2, emptyDB] using congrFun h u.1
    · rintro ⟨hd0, hDr⟩; funext x; by_cases hx : x = xStar
      · subst hx; simp [hd0, emptyDB]
      · simp [dbMerge_ne hx, hDr, emptyDB]
  by_cases hd0 : D xStar = none
  · rw [Finset.sum_eq_single (fun _ => none)]
    · have heq : dbMerge xStar (fun _ => none) (D xStar) = emptyDB X m :=
        (hsingle _).mpr ⟨hd0, rfl⟩
      rw [heq, show QState.basis (emptyDB X m) (emptyDB X m) = 1 by simp [QState.basis]]
      rw [mul_one]
      by_cases htot : ∀ x : X, x ≠ xStar → (D x).isSome
      · rw [ite_eq_left ⟨hd0, htot⟩]
        have hfactor : ∀ u : {x' : X // x' ≠ xStar},
            stdDecompMat m (D u.1) none = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := fun u => by
          cases hDu : D u.1 with
          | none => have := htot u.1 u.2; simp [hDu] at this
          | some _ => rfl
        simp_rw [hfactor]
        have hsqrt_pow : ∀ (x : ℝ), 0 ≤ x → ∀ n : ℕ, (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
          intro x hx n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx n)]
        rw [Finset.prod_const, Finset.card_univ, ← Complex.ofReal_pow, one_div_pow,
          hsqrt_pow _ (by positivity), Fintype.card_fun, card_bitVec, Nat.cast_pow,
          Nat.cast_pow, Nat.cast_ofNat]
      · rw [ite_eq_right (fun h => htot h.2)]
        push Not at htot
        rcases htot with ⟨x, hx, hnone⟩
        have hxnone : D x = none := Option.not_isSome_iff_eq_none.mp hnone
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨x, hx⟩) (by simp [hxnone, stdDecompMat])
    · intro D'_rest _ hne
      have hdbne : dbMerge xStar D'_rest (D xStar) ≠ emptyDB X m :=
        fun h => hne ((hsingle D'_rest).mp h).2
      simp [QState.basis, EuclideanSpace.single, hdbne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h => hd0 h.1)]
    refine Finset.sum_eq_zero fun D'_rest _ => ?_
    have hdbne : dbMerge xStar D'_rest (D xStar) ≠ emptyDB X m :=
      fun h => hd0 ((hsingle D'_rest).mp h).1
    simp [QState.basis, EuclideanSpace.single, hdbne.symm]

/-- Cardinality of `{x' : X // x' ≠ xStar} → BitVec m` matches `{H : X → BitVec m // H xStar = rStar}`. -/
def tableCondEquiv (X : Type*) [DecidableEq X] (m : ℕ) (xStar : X) (rStar : BitVec m) :
    ({x' : X // x' ≠ xStar} → BitVec m) ≃ {H : X → BitVec m // H xStar = rStar} where
  toFun f := ⟨fun x => if h : x = xStar then rStar else f ⟨x, h⟩, by simp⟩
  invFun H u := H.1 u.1
  left_inv f := funext fun u => by simp [u.2]
  right_inv := fun ⟨H, hH⟩ => Subtype.ext <| funext fun x => by
    by_cases h : x = xStar
    · subst h; simp [hH]
    · simp [h]

/-! ## Interactive mixed live execution (`runMixedLive`) -/

/-- Purified register for mixed live execution: `MultiReg` paired with a `qD`-slot register
recording every `(query, response)` pair produced by the live decryption oracle. -/
abbrev MixedLivePurifiedReg {ι : Type} (dom : ι → Type) (outBits : ι → ℕ) (W Q Resp : Type)
    (qD : ℕ) :=
  MultiReg dom outBits W × (Fin qD → Option (Q × Resp))

/-- Read the first `r` `(query, response)` pairs when all slots `< r` are populated. -/
def readMixedPrefix? {Q Resp : Type} {qD r : ℕ} (hr : r ≤ qD)
    (rec : Fin qD → Option (Q × Resp)) : Option (Transcript Q Resp r) :=
  if h : ∀ k : Fin r, (rec ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome then
    some (fun k => Option.get _ (h k))
  else none

/-- Record register holding `some (τ k)` for `k < r` and `none` for `k ≥ r`. -/
def partialMixedRecord {Q Resp : Type} {qD r : ℕ} (τ : Transcript Q Resp r) :
    Fin qD → Option (Q × Resp) :=
  fun j => if h : j.val < r then some (τ ⟨j.val, h⟩) else none

/-- Reading the `r`-prefix of `partialMixedRecord τ` recovers `τ`. -/
@[simp] theorem readMixedPrefix_partialMixedRecord {Q Resp : Type} {qD r : ℕ} (hr : r ≤ qD)
    (τ : Transcript Q Resp r) :
    readMixedPrefix? hr (partialMixedRecord (qD := qD) τ) = some τ := by
  have hsome : ∀ k : Fin r,
      (partialMixedRecord (qD := qD) τ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hr⟩).isSome :=
    fun k => by simp [partialMixedRecord, k.isLt]
  unfold readMixedPrefix?; rw [dite_eq_left hsome]; congr 1; funext k; simp [partialMixedRecord, k.isLt]

section MixedLive

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
  {outBits : ι → ℕ} {W Q Resp : Type}
  [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
  {qD m : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
  (iTarget : ι) (hi : outBits iTarget = m) (xStar : dom iTarget) (rStar : BitVec m)
  (H_rest : OtherTables ι dom outBits iTarget)
  (respOf : Q → (dom iTarget → BitVec m) → Resp)

/-- Ambient joint Hilbert-space basis for mixed live execution (only `iTarget` is compressed). -/
abbrev MixedLiveBasis :=
  dom iTarget × BitVec m × MixedLivePurifiedReg dom outBits W Q Resp qD × DB (dom iTarget) m

/-- Workspace basis (excluding `iTarget`'s query/answer pair and database). -/
abbrev MixedLiveWS := MixedLivePurifiedReg dom outBits W Q Resp qD

/-- Initial purified state `A.initState ⊗ |fun _ => none⟩` on `MixedLivePurifiedReg`. -/
def mixedPurifiedInit : QState (MixedLivePurifiedReg dom outBits W Q Resp qD) :=
  WithLp.toLp 2 fun p => if p.2 = (fun _ => none) then A.initState p.1 else 0

/-- `mixedPurifiedInit A` has unit norm. -/
theorem norm_mixedPurifiedInit : ‖mixedPurifiedInit A‖ = 1 := by
  have hsq : ‖mixedPurifiedInit A‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type_right,
      Finset.sum_eq_single (fun _ : Fin qD => (none : Option (Q × Resp)))]
    · simp only [mixedPurifiedInit, ↓reduceIte]; rw [← QState.norm_sq_eq, A.initState_norm, one_pow]
    · intro rec _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [mixedPurifiedInit, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (mixedPurifiedInit A)]

/-- Classically-controlled block unitary reading the transcript directly from the live record
register `rec`. -/
def mixedCtrlBlockUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    QState (MixedLivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (MixedLivePurifiedReg dom outBits W Q Resp qD) :=
  ctrlFiberOp fun rec =>
    match readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => LinearMap.id
    | some τ => A.blockUnitaries r τ k

/-- Every `mixedCtrlBlockUnitary` is unitary. -/
theorem mixedCtrlBlockUnitary_isUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    IsUnitary (mixedCtrlBlockUnitary A r k) :=
  ctrlFiberOp_isUnitary fun rec => by
    cases readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => exact IsUnitary.id
    | some _ => exact A.blockUnitaries_unitary r _ k

/-- Final output projector reading the full live transcript from `rec`. -/
def mixedPurifiedOutProj :
    QState (MixedLivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (MixedLivePurifiedReg dom outBits W Q Resp qD) :=
  ctrlFiberOp fun rec =>
    match readMixedPrefix? (le_refl qD) rec with
    | none => 0
    | some τ => A.outProj τ

/-- `mixedPurifiedOutProj A` is an orthogonal projector. -/
theorem mixedPurifiedOutProj_isProj : IsProj (mixedPurifiedOutProj A) :=
  ctrlFiberOp_isProj fun rec => by
    cases readMixedPrefix? (le_refl qD) rec with
    | none => exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩
    | some _ => exact A.outProj_isProj _

/-- Standard-basis live response recorder unitary: swaps `rec r` between `none` and
`some (q, respOf q H)` where `H = progTableOfDB xStar rStar D`. -/
def stdRecordMixedRespUnitary (r : Fin qD) :
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) →ₗ[ℂ]
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) :=
  involUnitary fun ⟨a, b, (s, rec), D⟩ =>
    let q := A.queryExtract r s
    let resp := respOf q (progTableOfDB xStar rStar D)
    (a, b, (s, Function.update rec r (swapVal none (some (q, resp)) (rec r))), D)

/-- `stdRecordMixedRespUnitary` is unitary because it is induced by an involutive basis
permutation. -/
theorem stdRecordMixedRespUnitary_isUnitary (r : Fin qD) :
    IsUnitary (stdRecordMixedRespUnitary A iTarget xStar rStar respOf r) :=
  involUnitary_isUnitaryMC' fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `stdRecordMixedRespUnitary` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_stdRecordMixedRespUnitary (r : Fin qD)
    {ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget)}
    (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (stdRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ) := by
  intro a b s D hsome
  change ψ (a, b, (s.1, Function.update s.2 r _), D) = 0
  exact hψ a b _ D hsome

/-- **Compressed-basis live response recorder unitary:** conjugates `stdRecordMixedRespUnitary`
by `decompExceptLift m xStar`, preserving both unitarity and `dbEmptyAt xStar`. -/
noncomputable def compRecordMixedRespUnitary (r : Fin qD) :
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) →ₗ[ℂ]
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) :=
  (decompExceptLift m xStar).comp
    ((stdRecordMixedRespUnitary A iTarget xStar rStar respOf r).comp (decompExceptLift m xStar))

/-- `compRecordMixedRespUnitary` is unitary. -/
theorem compRecordMixedRespUnitary_isUnitary (r : Fin qD) :
    IsUnitary (compRecordMixedRespUnitary A iTarget xStar rStar respOf r) :=
  (decompExceptLift_isUnitary m xStar).comp
    ((stdRecordMixedRespUnitary_isUnitary A iTarget xStar rStar respOf r).comp
      (decompExceptLift_isUnitary m xStar))

/-- `compRecordMixedRespUnitary` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_compRecordMixedRespUnitary (r : Fin qD)
    {ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget)}
    (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (compRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ) :=
  dbEmptyAt_decompExceptLift m xStar
    (dbEmptyAt_stdRecordMixedRespUnitary A iTarget xStar rStar respOf r
      (dbEmptyAt_decompExceptLift m xStar hψ))

/-- Intertwining identity for `compRecordMixedRespUnitary` under `decompExceptLift`. -/
theorem decompExceptLift_compRecordMixedRespUnitary (r : Fin qD)
    (ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget)) :
    decompExceptLift m xStar (compRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ) =
      stdRecordMixedRespUnitary A iTarget xStar rStar respOf r (decompExceptLift m xStar ψ) := by
  simp only [compRecordMixedRespUnitary, LinearMap.comp_apply, decompExceptLift_apply_self]

/-- **Single-coordinate collapse (for `LocalValidation`):** if `respOf q H` depends on `H` only
through its value at a single coordinate `coord q : dom iTarget`, then conjugating
`stdRecordMixedRespUnitary` by `decompExceptLift m xStar` acts on the database solely at
`coord q` (and leaves `D` completely untouched when `coord q = xStar`). -/
theorem compRecordMixedRespUnitary_single_coord (r : Fin qD)
    (coord : Q → dom iTarget) (f : Q → BitVec m → Resp)
    (hresp : ∀ q H, respOf q H = f q (H (coord q)))
    (ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget))
    (a : dom iTarget) (b : BitVec m) (s : MultiReg dom outBits W)
    (rec : Fin qD → Option (Q × Resp)) (D : DB (dom iTarget) m) :
    let q := A.queryExtract r s
    let x := coord q
    compRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ (a, b, (s, rec), D) =
      if x = xStar then
        ψ (a, b, (s, Function.update rec r (swapVal none (some (q, f q rStar)) (rec r))), D)
      else
        ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' *
          ∑ d'' : Option (BitVec m), stdDecompMat m d' d'' *
            ψ (a, b, (s, Function.update rec r
              (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
              Function.update D x d'') := by
  intro q x
  simp only [compRecordMixedRespUnitary, LinearMap.comp_apply, decompExceptLift_apply, dbMerge_self,
    stdRecordMixedRespUnitary, involUnitary_apply, hresp]
  by_cases hx : x = xStar
  · rw [ite_eq_left hx]
    have hval : ∀ D'_rest : DBRest (dom iTarget) m xStar,
        progTableOfDB xStar rStar (dbMerge xStar D'_rest (D xStar)) x = rStar := fun _ => by
      rw [hx, progTableOfDB_self]
    have hinner :
        (∑ D'_rest : DBRest (dom iTarget) m xStar,
          (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          ∑ D''_rest : DBRest (dom iTarget) m xStar,
            (∏ u, stdDecompMat m (dbMerge xStar D'_rest (D xStar) u.1) (D''_rest u)) *
            ψ (a, b, (s, Function.update rec r
              (swapVal none (some (q, f q (progTableOfDB xStar rStar
                (dbMerge xStar D'_rest (D xStar)) x))) (rec r))),
              dbMerge xStar D''_rest (D xStar))) =
        decompExceptLift m xStar (decompExceptLift m xStar ψ)
          (a, b, (s, Function.update rec r (swapVal none (some (q, f q rStar)) (rec r))), D) := by
      simp only [decompExceptLift_apply, dbMerge_self]
      refine Finset.sum_congr rfl fun D'_rest _ => congrArg _ <|
        Finset.sum_congr rfl fun D''_rest _ => ?_
      rw [hval D'_rest]
    exact hinner.trans (congrArg (fun φ => φ (a, b, (s, Function.update rec r
      (swapVal none (some (q, f q rStar)) (rec r))), D)) (decompExceptLift_apply_self m xStar ψ))
  · rw [ite_eq_right hx]
    let S2 := {x' : dom iTarget // x' ≠ xStar ∧ x' ≠ x} → Option (BitVec m)
    let eR : DBRest (dom iTarget) m xStar ≃ Option (BitVec m) × S2 :=
      ⟨fun R => (R ⟨x, hx⟩, fun v => R ⟨v.1, v.2.1⟩),
       fun p u => if h : u.1 = x then p.1 else p.2 ⟨u.1, u.2, h⟩,
       fun R => funext fun u => by
         rcases u with ⟨u, hu⟩
         by_cases h : u = x
         · subst h; simp
         · simp [h],
       fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun v => by simp [v.2.2])⟩
    have hstep1 :
        (∑ D'_rest : DBRest (dom iTarget) m xStar,
          (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          ∑ D''_rest : DBRest (dom iTarget) m xStar,
            (∏ u, stdDecompMat m (dbMerge xStar D'_rest (D xStar) u.1) (D''_rest u)) *
            ψ (a, b, (s, Function.update rec r
              (swapVal none (some (q, f q (progTableOfDB xStar rStar
                (dbMerge xStar D'_rest (D xStar)) x))) (rec r))),
              dbMerge xStar D''_rest (D xStar))) =
        ∑ d' : Option (BitVec m), ∑ r1 : S2,
          (stdDecompMat m (D x) d' * ∏ v, stdDecompMat m (D v.1) (r1 v)) *
          ∑ d'' : Option (BitVec m), ∑ r2 : S2,
            (stdDecompMat m d' d'' * ∏ v, stdDecompMat m (r1 v) (r2 v)) *
            ψ (a, b, (s, Function.update rec r
              (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
              dbMerge xStar (eR.symm (d'', r2)) (D xStar)) := by
          rw [show (∑ D'_rest : DBRest (dom iTarget) m xStar,
                (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
                ∑ D''_rest : DBRest (dom iTarget) m xStar,
                  (∏ u, stdDecompMat m (dbMerge xStar D'_rest (D xStar) u.1) (D''_rest u)) *
                  ψ (a, b, (s, Function.update rec r
                    (swapVal none (some (q, f q (progTableOfDB xStar rStar
                      (dbMerge xStar D'_rest (D xStar)) x))) (rec r))),
                    dbMerge xStar D''_rest (D xStar))) =
              ∑ p : Option (BitVec m) × S2,
                (∏ u, stdDecompMat m (D u.1) (eR.symm p u)) *
                ∑ D''_rest : DBRest (dom iTarget) m xStar,
                  (∏ u, stdDecompMat m (dbMerge xStar (eR.symm p) (D xStar) u.1) (D''_rest u)) *
                  ψ (a, b, (s, Function.update rec r
                    (swapVal none (some (q, f q (progTableOfDB xStar rStar
                      (dbMerge xStar (eR.symm p) (D xStar)) x))) (rec r))),
                    dbMerge xStar D''_rest (D xStar)) from
              (Fintype.sum_equiv eR.symm _ _ fun _ => rfl).symm,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun r1 _ => ?_
          congr 1
          · rw [show (∏ u : {x' : dom iTarget // x' ≠ xStar},
                stdDecompMat m (D u.1) (eR.symm (d', r1) u)) =
              ∏ u : {x' : dom iTarget // x' ≠ xStar},
                stdDecompMat m (D u.1) (dbMerge xStar (eR.symm (d', r1)) (D xStar) u.1) from
                Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2],
              prod_except_split m hx D (dbMerge xStar (eR.symm (d', r1)) (D xStar))]
            congr 1
            · simp [dbMerge_ne hx, eR]
            · exact Finset.prod_congr rfl fun v _ => by simp [dbMerge_ne v.2.1, eR, v.2.2]
          · rw [show (∑ D''_rest : DBRest (dom iTarget) m xStar,
                  (∏ u, stdDecompMat m (dbMerge xStar (eR.symm (d', r1)) (D xStar) u.1) (D''_rest u)) *
                  ψ (a, b, (s, Function.update rec r
                    (swapVal none (some (q, f q (progTableOfDB xStar rStar
                      (dbMerge xStar (eR.symm (d', r1)) (D xStar)) x))) (rec r))),
                    dbMerge xStar D''_rest (D xStar))) =
                ∑ p : Option (BitVec m) × S2,
                  (∏ u, stdDecompMat m (dbMerge xStar (eR.symm (d', r1)) (D xStar) u.1) (eR.symm p u)) *
                  ψ (a, b, (s, Function.update rec r
                    (swapVal none (some (q, f q (progTableOfDB xStar rStar
                      (dbMerge xStar (eR.symm (d', r1)) (D xStar)) x))) (rec r))),
                    dbMerge xStar (eR.symm p) (D xStar)) from
                (Fintype.sum_equiv eR.symm _ _ fun _ => rfl).symm,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun d'' _ => Finset.sum_congr rfl fun r2 _ => ?_
            have hpt : progTableOfDB xStar rStar (dbMerge xStar (eR.symm (d', r1)) (D xStar)) x =
                d'.getD (0#m) := by simp [progTableOfDB, hx, eR]
            rw [hpt]; congr 1
            have hsp := prod_except_split m hx (dbMerge xStar (eR.symm (d', r1)) (D xStar))
              (dbMerge xStar (eR.symm (d'', r2)) (D xStar))
            rw [show (∏ u : {x' : dom iTarget // x' ≠ xStar},
                stdDecompMat m (dbMerge xStar (eR.symm (d', r1)) (D xStar) u.1) (eR.symm (d'', r2) u)) =
              ∏ u : {x' : dom iTarget // x' ≠ xStar},
                stdDecompMat m (dbMerge xStar (eR.symm (d', r1)) (D xStar) u.1)
                  (dbMerge xStar (eR.symm (d'', r2)) (D xStar) u.1) from
                Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2, dbMerge_ne u.2], hsp]
            congr 1
            · simp [dbMerge_ne hx, eR]
            · exact Finset.prod_congr rfl fun v _ => by
                simp only [dbMerge_ne v.2.1, eR, Equiv.coe_fn_symm_mk, v.2.2, ↓reduceDIte]
    have hstep2 :
        (∑ d' : Option (BitVec m), ∑ r1 : S2,
          (stdDecompMat m (D x) d' * ∏ v, stdDecompMat m (D v.1) (r1 v)) *
          ∑ d'' : Option (BitVec m), ∑ r2 : S2,
            (stdDecompMat m d' d'' * ∏ v, stdDecompMat m (r1 v) (r2 v)) *
            ψ (a, b, (s, Function.update rec r
              (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
              dbMerge xStar (eR.symm (d'', r2)) (D xStar))) =
        ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' *
          ∑ d'' : Option (BitVec m), stdDecompMat m d' d'' *
            ∑ r2 : S2,
              (∑ r1 : S2, (∏ v, stdDecompMat m (D v.1) (r1 v)) *
                (∏ v, stdDecompMat m (r1 v) (r2 v))) *
              ψ (a, b, (s, Function.update rec r
                (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
                dbMerge xStar (eR.symm (d'', r2)) (D xStar)) := by
      refine Finset.sum_congr rfl fun d' _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d'' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r1 _ => by ring
    have hstep3 :
        (∑ d' : Option (BitVec m), stdDecompMat m (D x) d' *
          ∑ d'' : Option (BitVec m), stdDecompMat m d' d'' *
            ∑ r2 : S2,
              (∑ r1 : S2, (∏ v, stdDecompMat m (D v.1) (r1 v)) *
                (∏ v, stdDecompMat m (r1 v) (r2 v))) *
              ψ (a, b, (s, Function.update rec r
                (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
                dbMerge xStar (eR.symm (d'', r2)) (D xStar))) =
        ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' *
          ∑ d'' : Option (BitVec m), stdDecompMat m d' d'' *
            ψ (a, b, (s, Function.update rec r
              (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
              Function.update D x d'') := by
          refine Finset.sum_congr rfl fun d' _ => congrArg _ <|
            Finset.sum_congr rfl fun d'' _ => congrArg _ ?_
          let r0 : S2 := fun v => D v.1
          calc ∑ r2 : S2,
                (∑ r1 : S2, (∏ v, stdDecompMat m (D v.1) (r1 v)) *
                  (∏ v, stdDecompMat m (r1 v) (r2 v))) *
                ψ (a, b, (s, Function.update rec r
                  (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
                  dbMerge xStar (eR.symm (d'', r2)) (D xStar))
              = (∑ r1 : S2, (∏ v, stdDecompMat m (D v.1) (r1 v)) *
                  (∏ v, stdDecompMat m (r1 v) (r0 v))) *
                ψ (a, b, (s, Function.update rec r
                  (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
                  dbMerge xStar (eR.symm (d'', r0)) (D xStar)) :=
                Finset.sum_eq_single r0
                  (fun r2 _ hne => by
                    rw [prod_stdDecompMat_mul_self_except m r0 r2, ite_eq_right hne.symm, zero_mul])
                  (fun h => absurd (Finset.mem_univ _) h)
            _ = ψ (a, b, (s, Function.update rec r
                  (swapVal none (some (q, f q (d'.getD (0#m)))) (rec r))),
                  Function.update D x d'') := by
                rw [prod_stdDecompMat_mul_self_except m r0 r0, ite_eq_left rfl, one_mul]
                refine congrArg ψ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))))
                by_cases h1 : y = x
                · subst h1; simp [dbMerge_ne hx, eR]
                · dsimp only
                  rw [Function.update_of_ne h1]
                  by_cases h2 : y = xStar
                  · subst h2; simp
                  · simp [dbMerge_ne h2, eR, h1, r0]
    exact (hstep1.trans hstep2).trans hstep3

/-- Involutive unitary routing `iTarget` into the front `(dom iTarget × BitVec m)` register of
`MixedLiveWS`. -/
def routeTargetMixed :
    QState (dom iTarget × BitVec m × MixedLiveWS (dom := dom) (outBits := outBits)
      (W := W) (Q := Q) (Resp := Resp) (qD := qD)) →ₗ[ℂ]
    QState (dom iTarget × BitVec m × MixedLiveWS (dom := dom) (outBits := outBits)
      (W := W) (Q := Q) (Resp := Resp) (qD := qD)) :=
  involUnitary fun ⟨a, b, (reg, w), rec⟩ =>
    (swapVal xStar (reg iTarget).1 a, hi ▸ (reg iTarget).2,
      (Function.update reg iTarget ((reg iTarget).1, hi.symm ▸ b), w), rec)

omit [DecidableEq W] [DecidableEq Q] [DecidableEq Resp] in
/-- `routeTargetMixed` is unitary. -/
theorem routeTargetMixed_isUnitary :
    IsUnitary (routeTargetMixed (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) iTarget hi xStar) := by
  subst hi
  exact involUnitary_isUnitaryMC' fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Execute one quantum oracle query step against `oracleOp` (either `progCompO` or `stdOProg`). -/
def mixedOracleStep
    (oracleOp : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (j : ι) :
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget) :=
  if hj : j = iTarget then
    let rU := liftAdvOp (m := m)
      (routeTargetMixed (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
        (qD := qD) iTarget hi xStar)
    rU.comp (oracleOp.comp rU)
  else
    liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩))))

/-- Execute block `r` along prefix `n ≤ (A.sched r).length` using `oracleOp` for `iTarget`. -/
def mixedBlockOpAux
    (oracleOp : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length →
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
        (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
        (Resp := Resp) (qD := qD) (m := m) iTarget)
  | 0, _ => liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩))
  | n + 1, hn =>
      (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩))).comp
        ((mixedOracleStep iTarget hi xStar H_rest oracleOp (A.sched r)[n]).comp
          (mixedBlockOpAux oracleOp r n (Nat.le_of_succ_le hn)))

/-- `mixedBlockOpAux` commutes with `decompExceptLift` when `oracleOp` intertwines with
`oracleOp'`. -/
theorem decompExceptLift_mixedBlockOpAux
    (oracleOp oracleOp' : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W)
      (Q := Q) (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (hint : ∀ ψ, decompExceptLift m xStar (oracleOp ψ) = oracleOp' (decompExceptLift m xStar ψ))
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) (ψ),
      decompExceptLift m xStar (mixedBlockOpAux A iTarget hi xStar H_rest oracleOp r n hn ψ) =
        mixedBlockOpAux A iTarget hi xStar H_rest oracleOp' r n hn (decompExceptLift m xStar ψ)
  | 0, _, ψ => liftAdvOp_comm_decompExceptLift m xStar _ ψ
  | n + 1, hn, ψ => by
    simp only [mixedBlockOpAux, LinearMap.comp_apply, liftAdvOp_comm_decompExceptLift]
    congr 1
    have hstep : ∀ φ,
        decompExceptLift m xStar (mixedOracleStep iTarget hi xStar H_rest oracleOp (A.sched r)[n] φ) =
          mixedOracleStep iTarget hi xStar H_rest oracleOp' (A.sched r)[n]
            (decompExceptLift m xStar φ) := fun φ => by
      unfold mixedOracleStep
      split_ifs
      · simp only [LinearMap.comp_apply, liftAdvOp_comm_decompExceptLift, hint]
      · exact liftAdvOp_comm_decompExceptLift m xStar _ φ
    rw [hstep, decompExceptLift_mixedBlockOpAux oracleOp oracleOp' hint r n (Nat.le_of_succ_le hn) ψ]

/-- `mixedBlockOpAux` preserves `dbEmptyAt xStar` whenever `oracleOp` does. -/
theorem dbEmptyAt_mixedBlockOpAux
    (oracleOp : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (hemp : ∀ {φ}, dbEmptyAt xStar φ → dbEmptyAt xStar (oracleOp φ))
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) {ψ},
      dbEmptyAt xStar ψ →
      dbEmptyAt xStar (mixedBlockOpAux A iTarget hi xStar H_rest oracleOp r n hn ψ)
  | 0, _, _, hψ => dbEmptyAt_liftAdvOp xStar _ hψ
  | n + 1, hn, ψ, hψ => by
    simp only [mixedBlockOpAux, LinearMap.comp_apply]
    refine dbEmptyAt_liftAdvOp xStar _ ?_
    have h1 := dbEmptyAt_mixedBlockOpAux oracleOp hemp r n (Nat.le_of_succ_le hn) hψ
    unfold mixedOracleStep; split_ifs
    · exact dbEmptyAt_liftAdvOp xStar _ (hemp (dbEmptyAt_liftAdvOp xStar _ h1))
    · exact dbEmptyAt_liftAdvOp xStar _ h1

/-- Initial tensor-product state `(ancillaEmbed xStar 0#m (mixedPurifiedInit A)) ⊗ |emptyDB⟩`. -/
noncomputable def mixedInitState :
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) :=
  tensorDB (ancillaEmbed xStar (0#m) (mixedPurifiedInit A)) (QState.basis (emptyDB (dom iTarget) m))

/-- `mixedInitState` satisfies `dbEmptyAt xStar`. -/
theorem dbEmptyAt_mixedInitState :
    dbEmptyAt xStar (mixedInitState (m := m) A iTarget xStar) := by
  intro a b s D hsome
  have hdne : D ≠ emptyDB (dom iTarget) m := fun h => by subst h; simp [emptyDB] at hsome
  simp [mixedInitState, tensorDB_apply, QState.basis, EuclideanSpace.single, hdne.symm]

/-- Round-by-round mixed live state recursion parameterized by `(oracleOp, recOp)` using pure
`ℕ` recursion (zero dependent casts). -/
def mixedStateAtAux
    (oracleOp : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (recOp : Fin qD →
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
        (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
        (Resp := Resp) (qD := qD) (m := m) iTarget))
    (init : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget)) :
    (r : ℕ) → r ≤ qD →
      QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
        (Resp := Resp) (qD := qD) (m := m) iTarget)
  | 0, _ =>
      mixedBlockOpAux A iTarget hi xStar H_rest oracleOp ⟨0, Nat.zero_lt_succ qD⟩
        (A.sched ⟨0, Nat.zero_lt_succ qD⟩).length (le_refl _) init
  | r + 1, hr =>
      mixedBlockOpAux A iTarget hi xStar H_rest oracleOp ⟨r + 1, Nat.lt_succ_of_le hr⟩
        (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length (le_refl _)
        (recOp ⟨r, hr⟩ (mixedStateAtAux oracleOp recOp init r (Nat.le_of_succ_le hr)))

/-- **Mixed live compressed execution (`runMixedLive`):** runs `A` with `H_rest` classical,
`iTarget` compressed and programmed via `progCompO` at `(xStar, rStar)`, and live classical
responses via `compRecordMixedRespUnitary`. -/
noncomputable def runMixedLive :
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) :=
  mixedStateAtAux A iTarget hi xStar H_rest (progCompO m xStar rStar)
    (compRecordMixedRespUnitary A iTarget xStar rStar respOf)
    (mixedInitState A iTarget xStar) qD (le_refl qD)

/-- Standard-basis counterpart `runMixedLiveStd` initialized with `decompExceptLift mixedInitState`. -/
noncomputable def runMixedLiveStd :
    QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
      (qD := qD) (m := m) iTarget) :=
  mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
    (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
    (decompExceptLift m xStar (mixedInitState A iTarget xStar)) qD (le_refl qD)

/-- **Invariant theorem:** `D xStar = none` holds throughout the entire mixed live execution. -/
theorem mixed_live_preserves_empty :
    dbEmptyAt xStar (runMixedLive A iTarget hi xStar rStar H_rest respOf) := by
  have aux : ∀ r (hr : r ≤ qD),
      dbEmptyAt xStar (mixedStateAtAux A iTarget hi xStar H_rest (progCompO m xStar rStar)
        (compRecordMixedRespUnitary A iTarget xStar rStar respOf)
        (mixedInitState A iTarget xStar) r hr) := by
    intro r; induction r with
    | zero =>
      intro _; exact dbEmptyAt_mixedBlockOpAux A iTarget hi xStar H_rest _
        (programmed_compO_preserves_empty m xStar rStar) _ _ _ (dbEmptyAt_mixedInitState A iTarget xStar)
    | succ r ih =>
      intro hr
      exact dbEmptyAt_mixedBlockOpAux A iTarget hi xStar H_rest _
        (programmed_compO_preserves_empty m xStar rStar) _ _ _
        (dbEmptyAt_compRecordMixedRespUnitary A iTarget xStar rStar respOf _
          (ih (Nat.le_of_succ_le hr)))
  exact aux qD (le_refl qD)

/-- **Exact intertwining of `runMixedLive` with `runMixedLiveStd`.** -/
theorem decompExceptLift_runMixedLive :
    decompExceptLift m xStar (runMixedLive A iTarget hi xStar rStar H_rest respOf) =
      runMixedLiveStd A iTarget hi xStar rStar H_rest respOf := by
  have aux : ∀ r (hr : r ≤ qD),
      decompExceptLift m xStar (mixedStateAtAux A iTarget hi xStar H_rest (progCompO m xStar rStar)
        (compRecordMixedRespUnitary A iTarget xStar rStar respOf)
        (mixedInitState A iTarget xStar) r hr) =
      mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
        (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
        (decompExceptLift m xStar (mixedInitState A iTarget xStar)) r hr := by
    intro r; induction r with
    | zero =>
      intro _; exact decompExceptLift_mixedBlockOpAux A iTarget hi xStar H_rest _ _
        (decompExceptLift_progCompO m xStar rStar) _ _ _ _
    | succ r ih =>
      intro hr
      dsimp only [mixedStateAtAux]
      rw [decompExceptLift_mixedBlockOpAux A iTarget hi xStar H_rest _ _
          (decompExceptLift_progCompO m xStar rStar),
        decompExceptLift_compRecordMixedRespUnitary, ih (Nat.le_of_succ_le hr)]
  exact aux qD (le_refl qD)

omit [Fintype ι] [(j : ι) → Fintype (dom j)] [Fintype W] [DecidableEq W] [Fintype Q]
  [DecidableEq Q] [Fintype Resp] [DecidableEq Resp] in
/-- Applying `mixedOracleStep` with `stdOProg` on a fixed `(rec, D)` fiber with
`dbEmptyTotalExcept xStar D` matches `multiXorOracle` on `mergeTables iTarget H_rest Hi`
and preserves the clean ancilla `(xStar, 0#m)`. -/
private theorem mixedOracleStep_stdOProg_fiber
    (D : DB (dom iTarget) m) (hD : dbEmptyTotalExcept xStar D)
    (j : ι) (rec : Fin qD → Option (Q × Resp))
    (ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (φ : QState (MultiReg dom outBits W))
    (hψ : ∀ a b s, ψ (a, b, (s, rec), D) = if a = xStar ∧ b = 0#m then φ s else 0)
    (a : dom iTarget) (b : BitVec m) (s : MultiReg dom outBits W) :
    let H := progTableOfDB xStar rStar D
    let Hi : dom iTarget → BitVec (outBits iTarget) := fun x => hi.symm ▸ H x
    mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) j ψ (a, b, (s, rec), D) =
      if a = xStar ∧ b = 0#m then
        multiXorOracle j (mergeTables iTarget H_rest Hi j) φ s
      else 0 := by
  intro H Hi
  unfold mixedOracleStep
  by_cases hj : j = iTarget
  · subst hj; subst hi
    have hrt : ∀ (φ' : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
        (Resp := Resp) (qD := qD) (m := outBits j) j)) a' b' reg' w' rec' D',
        liftAdvOp (m := outBits j) (routeTargetMixed (dom := dom) (outBits := outBits) (W := W)
          (Q := Q) (Resp := Resp) (qD := qD) j rfl xStar) φ' (a', b', ((reg', w'), rec'), D') =
        φ' (swapVal xStar (reg' j).1 a', (reg' j).2,
          ((Function.update reg' j ((reg' j).1, b'), w'), rec'), D') := by
      intro φ' a' b' reg' w' rec' D'
      rw [liftAdvOp_apply]; change involUnitary _ _ _ = _; rw [involUnitary_apply]
    simp only [↓reduceDIte, LinearMap.comp_apply]
    rcases s with ⟨reg, w⟩
    rw [hrt, stdOProg, involUnitary_apply]
    dsimp only
    by_cases hanc : a = xStar ∧ b = 0#(outBits j)
    · rcases hanc with ⟨ha0, hb0⟩
      rw [ha0, hb0]
      simp only [and_self, ↓reduceIte, swapVal_left, multiXorOracle_apply]
      by_cases hx : (reg j).1 = xStar
      · simp only [hx, ↓reduceIte]
        rw [hrt, Function.update_self, Function.update_idem]
        dsimp only
        rw [swapVal_left, hψ]
        simp only [and_self, ↓reduceIte]
        refine congrArg φ (Prod.ext (funext fun j' => ?_) rfl)
        by_cases hj' : j' = j
        · subst hj'; simp [H, Hi, progTableOfDB]
        · simp [hj']
      · simp only [hx, ↓reduceIte]
        cases hDx : D (reg j).1 with
        | none => have := hD.2 (reg j).1 hx; simp [hDx] at this
        | some v =>
          rw [hrt, Function.update_self, Function.update_idem]
          dsimp only
          rw [swapVal_right, hψ]
          simp only [and_self, ↓reduceIte]
          refine congrArg φ (Prod.ext (funext fun j' => ?_) rfl)
          by_cases hj' : j' = j
          · subst hj'; simp [H, Hi, progTableOfDB, hx, hDx]
          · simp [hj']
    · simp only [hanc, ↓reduceIte]
      set a' := swapVal xStar (reg j).1 a
      by_cases hx : a' = xStar
      · simp only [hx, ↓reduceIte]
        rw [hrt, Function.update_self, Function.update_idem]
        dsimp only
        rw [swapVal_left, hψ]
        have ha : a = (reg j).1 := by
          have := congrArg (swapVal xStar (reg j).1) hx
          rwa [swapVal_involutive, swapVal_left] at this
        rw [ite_eq_right (fun ⟨h1, h2⟩ => hanc ⟨ha.trans h1, h2⟩)]
      · simp only [hx, ↓reduceIte]
        cases hDx : D a' with
        | none =>
          dsimp only
          rw [hrt, Function.update_self, Function.update_idem, swapVal_involutive, hψ]
          simp [hanc]
        | some v =>
          dsimp only
          rw [hrt, Function.update_self, Function.update_idem, swapVal_involutive, hψ]
          simp [hanc]
  · simp only [hj, ↓reduceDIte, liftAdvOp_apply, liftRight2, LinearMap.coe_mk, AddHom.coe_mk,
      liftLeft_apply, mergeTables_ne hj]
    by_cases hanc : a = xStar ∧ b = 0#m
    · rw [ite_eq_left hanc]
      have hv : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = φ := by
        ext s'; rw [hψ a b s', ite_eq_left hanc]
      rw [hv]
    · rw [ite_eq_right hanc]
      have hv : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 := by
        ext s'; rw [hψ a b s', ite_eq_right hanc]; simp only [PiLp.zero_apply]
      rw [hv, map_zero]; simp only [PiLp.zero_apply]

/-- Auxiliary block correspondence for `mixedBlockOpAux` on a fixed `(rec, D)` fiber. -/
private theorem mixedBlockOpAux_stdOProg_fiber
    (D : DB (dom iTarget) m) (hD : dbEmptyTotalExcept xStar D)
    (r : Fin (qD + 1)) (rec : Fin qD → Option (Q × Resp)) (τ : Transcript Q Resp r.val)
    (hread : readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec = some τ)
    (ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (φ : QState (MultiReg dom outBits W))
    (hψ : ∀ a b s, ψ (a, b, (s, rec), D) = if a = xStar ∧ b = 0#m then φ s else 0) :
    let H := progTableOfDB xStar rStar D
    let Hi : dom iTarget → BitVec (outBits iTarget) := fun x => hi.symm ▸ H x
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) a b s,
      mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n hn ψ
        (a, b, (s, rec), D) =
      if a = xStar ∧ b = 0#m then
        runBlockOpAux (mergeTables iTarget H_rest Hi) (A.sched r) (A.blockUnitaries r τ) n hn φ s
      else 0 := by
  intro H Hi n
  induction n with
  | zero =>
    intro _ a b s
    simp only [mixedBlockOpAux, runBlockOpAux, liftAdvOp_apply, liftRight2, LinearMap.coe_mk,
      AddHom.coe_mk, mixedCtrlBlockUnitary, ctrlFiberOp_apply, hread]
    by_cases hanc : a = xStar ∧ b = 0#m
    · rw [ite_eq_left hanc]
      have hv : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = φ := by
        ext s'; rw [hψ a b s', ite_eq_left hanc]
      rw [hv]
    · rw [ite_eq_right hanc]
      have hv : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 := by
        ext s'; rw [hψ a b s', ite_eq_right hanc]; simp only [PiLp.zero_apply]
      rw [hv, map_zero]; rfl
  | succ n ih =>
    intro hn a b s
    simp only [mixedBlockOpAux, runBlockOpAux, LinearMap.comp_apply, liftAdvOp_apply, liftRight2,
      LinearMap.coe_mk, AddHom.coe_mk, mixedCtrlBlockUnitary, ctrlFiberOp_apply, hread]
    have hstep : ∀ a' b' s',
        mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) (A.sched r)[n]
          (mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
            (Nat.le_of_succ_le hn) ψ) (a', b', (s', rec), D) =
        if a' = xStar ∧ b' = 0#m then
          multiXorOracle (A.sched r)[n] (mergeTables iTarget H_rest Hi (A.sched r)[n])
            (runBlockOpAux (mergeTables iTarget H_rest Hi) (A.sched r) (A.blockUnitaries r τ) n
              (Nat.le_of_succ_le hn) φ) s'
        else 0 :=
      fun a' b' s' => mixedOracleStep_stdOProg_fiber iTarget hi xStar rStar H_rest D hD
        (A.sched r)[n] rec _ _ (ih (Nat.le_of_succ_le hn)) a' b' s'
    by_cases hanc : a = xStar ∧ b = 0#m
    · rw [ite_eq_left hanc]
      have hv : (WithLp.toLp 2 fun s' =>
          mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) (A.sched r)[n]
            (mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
              (Nat.le_of_succ_le hn) ψ) (a, b, (s', rec), D)) =
          multiXorOracle (A.sched r)[n] (mergeTables iTarget H_rest Hi (A.sched r)[n])
            (runBlockOpAux (mergeTables iTarget H_rest Hi) (A.sched r) (A.blockUnitaries r τ) n
              (Nat.le_of_succ_le hn) φ) := by
        ext s'; rw [hstep a b s', ite_eq_left hanc]
      rw [hv]
    · rw [ite_eq_right hanc]
      have hv : (WithLp.toLp 2 fun s' =>
          mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) (A.sched r)[n]
            (mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
              (Nat.le_of_succ_le hn) ψ) (a, b, (s', rec), D)) = 0 := by
        ext s'; rw [hstep a b s', ite_eq_right hanc]; simp only [PiLp.zero_apply]
      rw [hv, map_zero]; rfl

/-- `mixedBlockOpAux` preserves zero `(rec, D)` fibers. -/
private theorem mixedBlockOpAux_stdOProg_zero_fiber
    (D : DB (dom iTarget) m) (r : Fin (qD + 1)) (rec : Fin qD → Option (Q × Resp))
    (ψ : QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget))
    (hψ : ∀ a b s, ψ (a, b, (s, rec), D) = 0) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) a b s,
      mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n hn ψ
        (a, b, (s, rec), D) = 0 := by
  intro n; induction n with
  | zero =>
    intro _ a b s
    simp only [mixedBlockOpAux, liftAdvOp_apply, liftRight2, LinearMap.coe_mk, AddHom.coe_mk,
      mixedCtrlBlockUnitary, ctrlFiberOp_apply]
    have hv : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 := by ext s'; exact hψ a b s'
    rw [hv, map_zero]; rfl
  | succ n ih =>
    intro hn a b s
    simp only [mixedBlockOpAux, LinearMap.comp_apply, liftAdvOp_apply, liftRight2, LinearMap.coe_mk,
      AddHom.coe_mk, mixedCtrlBlockUnitary, ctrlFiberOp_apply]
    have hstep : ∀ a' b' s',
        mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) (A.sched r)[n]
          (mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
            (Nat.le_of_succ_le hn) ψ) (a', b', (s', rec), D) = 0 := by
      intro a' b' s'
      unfold mixedOracleStep; split_ifs with hj
      · subst hj; subst hi
        simp only [LinearMap.comp_apply, liftAdvOp_apply, stdOProg, involUnitary_apply,
          routeTargetMixed]
        split_ifs
        · exact ih (Nat.le_of_succ_le hn) _ _ _
        · cases D _ <;> exact ih (Nat.le_of_succ_le hn) _ _ _
      · simp only [liftAdvOp_apply, liftRight2, LinearMap.coe_mk, AddHom.coe_mk, liftLeft_apply]
        have hv : (WithLp.toLp 2 fun s'' =>
            mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
              (Nat.le_of_succ_le hn) ψ (a', b', (s'', rec), D)) = 0 := by
          ext s''; exact ih (Nat.le_of_succ_le hn) a' b' s''
        rw [hv, map_zero]; rfl
    have hv : (WithLp.toLp 2 fun s' =>
        mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) (A.sched r)[n]
          (mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
            (Nat.le_of_succ_le hn) ψ) (a, b, (s', rec), D)) = 0 := by
      ext s'; exact hstep a b s'
    rw [hv, map_zero]; rfl

/-- Exact fiberwise characterization of `runMixedLiveStd` after any round `r ≤ qD`. -/
private theorem mixedStateAtStd_fiber_eq :
    ∀ (r : ℕ) (hr : r ≤ qD),
      (∀ D, ¬ dbEmptyTotalExcept xStar D → ∀ a b s rec,
        mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
          (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
          (decompExceptLift m xStar (mixedInitState A iTarget xStar)) r hr (a, b, (s, rec), D) = 0) ∧
      (∀ D, dbEmptyTotalExcept xStar D →
        let H := progTableOfDB xStar rStar D
        let Hi : dom iTarget → BitVec (outBits iTarget) := fun x => hi.symm ▸ H x
        let O_dec : Fin qD → Q → Resp := fun _ q => respOf q H
        let c := ((1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ)
        (∀ (qs : Fin r → Q) a b s,
          mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
            (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
            (decompExceptLift m xStar (mixedInitState A iTarget xStar)) r hr
            (a, b, (s, partialMixedRecord (realizeTranscript hr O_dec qs)), D) =
          if a = xStar ∧ b = 0#m then
            c * branchStateAux A (mergeTables iTarget H_rest Hi) O_dec r hr qs s
          else 0) ∧
        (∀ (rec : Fin qD → Option (Q × Resp)),
          (¬ ∃ qs : Fin r → Q, rec = partialMixedRecord (realizeTranscript hr O_dec qs)) →
          ∀ a b s,
            mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
              (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
              (decompExceptLift m xStar (mixedInitState A iTarget xStar)) r hr
              (a, b, (s, rec), D) = 0)) := by
  intro r; induction r with
  | zero =>
    intro hr
    have hinit : ∀ a b s rec D,
        decompExceptLift m xStar (mixedInitState A iTarget xStar) (a, b, (s, rec), D) =
        if dbEmptyTotalExcept xStar D then
          ((1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ) *
            (if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0)
        else 0 := by
      intro a b s rec D
      rw [decompExceptLift_apply]
      have hfactor : ∀ D'_rest : DBRest (dom iTarget) m xStar,
          mixedInitState A iTarget xStar (a, b, (s, rec), dbMerge xStar D'_rest (D xStar)) =
            (if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0) *
              QState.basis (emptyDB (dom iTarget) m) (dbMerge xStar D'_rest (D xStar)) := by
        intro D'_rest
        by_cases h1 : a = xStar ∧ b = 0#m ∧ rec = fun _ => none
        · rcases h1 with ⟨ha, hb, hrec⟩
          simp [mixedInitState, tensorDB_apply, ancillaEmbed, mixedPurifiedInit, ha, hb, hrec]
        · have : ancillaEmbed xStar (0#m) (mixedPurifiedInit A) (a, b, (s, rec)) = 0 := by
            by_cases h2 : a = xStar ∧ b = 0#m
            · have hrec : rec ≠ fun _ => none := fun h => h1 ⟨h2.1, h2.2, h⟩
              simp [ancillaEmbed, mixedPurifiedInit, h2, hrec]
            · simp [ancillaEmbed, h2]
          simp [mixedInitState, tensorDB_apply, this, h1]
      simp_rw [hfactor]
      calc ∑ D'_rest : DBRest (dom iTarget) m xStar,
            (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
              ((if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0) *
                QState.basis (emptyDB (dom iTarget) m) (dbMerge xStar D'_rest (D xStar)))
          = (if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0) *
            ∑ D'_rest : DBRest (dom iTarget) m xStar,
              (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
                QState.basis (emptyDB (dom iTarget) m) (dbMerge xStar D'_rest (D xStar)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [decompExceptLift_emptyDB_apply]; split_ifs <;> ring
    have hnone : ∀ qs : Fin 0 → Q,
        partialMixedRecord (qD := qD) (realizeTranscript hr (fun _ q => respOf q (progTableOfDB xStar rStar (emptyDB _ _))) qs) =
          fun _ => none :=
      fun _ => funext fun _ => by simp [partialMixedRecord]
    refine ⟨fun D hntot a b s rec =>
      mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D _ rec _
        (fun a' b' s' => by rw [hinit, ite_eq_right hntot]) _ _ a b s,
      fun D hD => ⟨fun qs a b s => ?_, fun rec hnot a b s => ?_⟩⟩
    · have hqs0 : qs = Fin.elim0 := funext fun k => Fin.elim0 k
      subst hqs0
      have hpr : partialMixedRecord (qD := qD)
          (realizeTranscript hr (fun _ q => respOf q (progTableOfDB xStar rStar D)) (Fin.elim0 : Fin 0 → Q)) =
          fun _ => none := funext fun _ => by simp [partialMixedRecord]
      rw [hpr]
      have hread : readMixedPrefix? (Nat.le_of_lt_succ (Nat.zero_lt_succ qD))
          (fun _ : Fin qD => (none : Option (Q × Resp))) = some Fin.elim0 := by
        have h := readMixedPrefix_partialMixedRecord (qD := qD) (Nat.zero_le qD)
          (Fin.elim0 : Transcript Q Resp 0)
        rwa [show partialMixedRecord (qD := qD) (Fin.elim0 : Transcript Q Resp 0) = fun _ => none from
          funext fun _ => by simp [partialMixedRecord]] at h
      have hf := mixedBlockOpAux_stdOProg_fiber A iTarget hi xStar rStar H_rest D hD
        ⟨0, Nat.zero_lt_succ qD⟩ (fun _ => none) Fin.elim0 hread
        (decompExceptLift m xStar (mixedInitState A iTarget xStar))
        (((1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ) •
          A.initState)
        (fun a' b' s' => by
          rw [hinit, ite_eq_left hD]
          by_cases hanc : a' = xStar ∧ b' = 0#m <;> simp [hanc])
        _ (le_refl _) a b s
      dsimp only [mixedStateAtAux, branchStateAux, runBlockOp]
      rw [hf]
      split_ifs with hanc
      · rw [map_smul]; rfl
      · rfl
    · refine mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D _ rec _
        (fun a' b' s' => ?_) _ _ a b s
      rw [hinit, ite_eq_left hD]
      have hrec_ne : rec ≠ fun _ => none := fun h =>
        hnot ⟨Fin.elim0, by rw [h]; exact funext fun _ => by simp [partialMixedRecord]⟩
      simp [hrec_ne]
  | succ r ih =>
    intro hr
    obtain ⟨ih_ntot, ih_tot⟩ := ih (Nat.le_of_succ_le hr)
    refine ⟨fun D hntot a b s rec =>
      mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D _ rec _
        (fun a' b' s' => by
          change mixedStateAtAux _ _ _ _ _ _ _ _ r _ (a', b', (s', Function.update rec ⟨r, hr⟩ _), D) = 0
          exact ih_ntot D hntot a' b' s' _) _ _ a b s,
      fun D hD => ?_⟩
    obtain ⟨ih_eq, ih_zero⟩ := ih_tot D hD
    set H := progTableOfDB xStar rStar D
    set Hi : dom iTarget → BitVec (outBits iTarget) := fun x => hi.symm ▸ H x
    set O_dec : Fin qD → Q → Resp := fun _ q => respOf q H
    set c := ((1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ)
    set ψprev := mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
      (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
      (decompExceptLift m xStar (mixedInitState A iTarget xStar)) r (Nat.le_of_succ_le hr)
    refine ⟨fun qs a b s => ?_, fun rec hnot a b s => ?_⟩
    · set τ := realizeTranscript hr O_dec qs
      set rec := partialMixedRecord (qD := qD) τ
      have hrec_upd : ∀ a' b' s',
          stdRecordMixedRespUnitary A iTarget xStar rStar respOf ⟨r, hr⟩ ψprev (a', b', (s', rec), D) =
            if a' = xStar ∧ b' = 0#m then
              c * coordProj {s'' | A.queryExtract ⟨r, hr⟩ s'' = qs (Fin.last r)}
                (branchStateAux A (mergeTables iTarget H_rest Hi) O_dec r (Nat.le_of_succ_le hr)
                  (fun k => qs k.castSucc)) s'
            else 0 := by
        intro a' b' s'
        change ψprev (a', b', (s', Function.update rec ⟨r, hr⟩
          (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
            (rec ⟨r, hr⟩))), D) = _
        have hslot : rec ⟨r, hr⟩ = some (qs (Fin.last r), respOf (qs (Fin.last r)) H) := by
          simp [rec, τ, partialMixedRecord, realizeTranscript, O_dec, Fin.last]
        rw [hslot]
        by_cases hq : A.queryExtract ⟨r, hr⟩ s' = qs (Fin.last r)
        · rw [hq, swapVal_right]
          have hpre : Function.update rec ⟨r, hr⟩ none =
              partialMixedRecord (realizeTranscript (Nat.le_of_succ_le hr) O_dec (fun k => qs k.castSucc)) := by
            funext j
            by_cases hj : j = ⟨r, hr⟩
            · subst hj; simp [partialMixedRecord]
            · rw [Function.update_of_ne hj]
              have hne : j.val ≠ r := fun e => hj (Fin.ext e)
              by_cases hlt : j.val < r
              · simp [rec, τ, partialMixedRecord, realizeTranscript, hlt, Nat.lt_succ_of_lt hlt]
              · simp [rec, partialMixedRecord, hlt, show ¬ j.val < r + 1 by omega]
          rw [hpre, ih_eq (fun k => qs k.castSucc) a' b' s']
          simp [coordProj_apply, hq]
        · have hne_pair : (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H) :
              Option (Q × Resp)) ≠ some (qs (Fin.last r), respOf (qs (Fin.last r)) H) :=
            fun h => hq (Prod.mk.inj (Option.some.inj h)).1
          have hsw : swapVal none (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
              (some (qs (Fin.last r), respOf (qs (Fin.last r)) H)) =
              some (qs (Fin.last r), respOf (qs (Fin.last r)) H) :=
            Equiv.swap_apply_of_ne_of_ne (by simp) hne_pair.symm
          rw [hsw]
          have hbad : ¬ ∃ qsPrev : Fin r → Q,
              Function.update rec ⟨r, hr⟩ (some (qs (Fin.last r), respOf (qs (Fin.last r)) H)) =
                partialMixedRecord (realizeTranscript (Nat.le_of_succ_le hr) O_dec qsPrev) := by
            rintro ⟨_, hEq⟩; have := congrFun hEq ⟨r, hr⟩; simp [partialMixedRecord] at this
          rw [ih_zero _ hbad a' b' s']; simp [coordProj_apply, hq]
      have hf := mixedBlockOpAux_stdOProg_fiber A iTarget hi xStar rStar H_rest D hD
        ⟨r + 1, Nat.lt_succ_of_le hr⟩ rec τ (readMixedPrefix_partialMixedRecord hr τ)
        (stdRecordMixedRespUnitary A iTarget xStar rStar respOf ⟨r, hr⟩ ψprev)
        (c • coordProj {s'' | A.queryExtract ⟨r, hr⟩ s'' = qs (Fin.last r)}
          (branchStateAux A (mergeTables iTarget H_rest Hi) O_dec r (Nat.le_of_succ_le hr)
            (fun k => qs k.castSucc)))
        (fun a' b' s' => by rw [hrec_upd]; split_ifs <;> rfl)
        _ (le_refl _) a b s
      dsimp only [mixedStateAtAux, branchStateAux, runBlockOp]
      rw [hf]
      split_ifs with hanc
      · rw [map_smul]; rfl
      · rfl
    · refine mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D _ rec _
        (fun a' b' s' => ?_) _ _ a b s
      change ψprev (a', b', (s', Function.update rec ⟨r, hr⟩
        (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
          (rec ⟨r, hr⟩))), D) = 0
      refine ih_zero _ (fun ⟨qsPrev, hprev⟩ => ?_) a' b' s'
      have hslot : swapVal none
          (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
          (rec ⟨r, hr⟩) = none := by
        simpa [partialMixedRecord] using congrFun hprev ⟨r, hr⟩
      have hrec_r : rec ⟨r, hr⟩ =
          some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H) := by
        have := congrArg (swapVal none
          (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))) hslot
        rwa [swapVal_involutive, swapVal_left] at this
      apply hnot
      refine ⟨snocFin qsPrev (A.queryExtract ⟨r, hr⟩ s'), funext fun j => ?_⟩
      by_cases hj : j = ⟨r, hr⟩
      · subst hj; simp [partialMixedRecord, realizeTranscript, snocFin, hrec_r]
      · have h1 := (Function.update_of_ne hj _ _).symm.trans (congrFun hprev j)
        have hne : j.val ≠ r := fun e => hj (Fin.ext e)
        rw [h1]; by_cases hlt : j.val < r
        · simp [partialMixedRecord, realizeTranscript, snocFin, hlt, Nat.lt_succ_of_lt hlt, O_dec]
        · simp [partialMixedRecord, hlt, show ¬ j.val < r + 1 by omega]

/-- **Exact conditioned equivalence:** measuring `liftAdvOp (liftRight2 (mixedPurifiedOutProj A))`
on `runMixedLive` equals averaging `interactiveProb` uniformly over all `H_FO` tables
conditioned on `H_FO xStar = rStar`, with the live decryption oracle `fun _ q => respOf q H_FO`. -/
theorem mixed_live_equiv_uniform_conditioned :
    measProb (liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj A)))
        (runMixedLive A iTarget hi xStar rStar H_rest respOf) =
      (∑ H : {H : dom iTarget → BitVec m // H xStar = rStar},
        interactiveProb A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x))
          (fun _ q => respOf q H.1)) /
        (Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} : ℝ) := by
  have hcard_eq : Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} =
      Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) :=
    (Fintype.card_congr (tableCondEquiv (dom iTarget) m xStar rStar)).symm
  have hcard_pos : (0 : ℝ) < Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} := by
    rw [hcard_eq, Fintype.card_fun, card_bitVec]; positivity
  set P := liftRight2 (A := dom iTarget) (B := BitVec m) (mixedPurifiedOutProj A)
  set ψstd := runMixedLiveStd A iTarget hi xStar rStar H_rest respOf
  unfold measProb
  rw [← (decompExceptLift_isUnitary m xStar).norm_sq_eq,
    liftAdvOp_comm_decompExceptLift, decompExceptLift_runMixedLive, QState.norm_sq_eq]
  have houter : ∀ (F : MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget → ℝ),
      ∑ t, F t = ∑ D : DB (dom iTarget) m,
        ∑ a : dom iTarget, ∑ b : BitVec m, ∑ rec : Fin qD → Option (Q × Resp),
          ∑ s : MultiReg dom outBits W, F (a, b, (s, rec), D) := fun F => by
    let e : MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
        (qD := qD) (m := m) iTarget ≃
      DB (dom iTarget) m × dom iTarget × BitVec m × (Fin qD → Option (Q × Resp)) ×
        MultiReg dom outBits W :=
      ⟨fun ⟨a, b, (s, rec), D⟩ => (D, a, b, rec, s),
       fun ⟨D, a, b, rec, s⟩ => (a, b, (s, rec), D),
       fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun p => F (p.2.1, p.2.2.1, (p.2.2.2.2, p.2.2.2.1), p.1))
      (fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl)]
    simp_rw [Fintype.sum_prod_type]
  rw [houter]
  obtain ⟨hntot, htot⟩ := mixedStateAtStd_fiber_eq A iTarget hi xStar rStar H_rest respOf qD (le_refl qD)
  have hfilt : (∑ D : DB (dom iTarget) m,
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2) =
    ∑ D ∈ Finset.univ.filter (dbEmptyTotalExcept xStar),
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (dbEmptyTotalExcept xStar)]
    have hz : ∑ D ∈ Finset.univ.filter (fun D => ¬ dbEmptyTotalExcept xStar D),
        ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun rec _ => Finset.sum_eq_zero fun s _ => by
          rw [liftAdvOp_apply]
          have hv : (WithLp.toLp 2 fun (t : dom iTarget × BitVec m ×
              MixedLivePurifiedReg dom outBits W Q Resp qD) => ψstd (t.1, t.2.1, t.2.2, D)) = 0 := by
            ext ⟨a', b', ⟨s', rec'⟩⟩; exact hntot D (Finset.mem_filter.mp hD).2 a' b' s' rec'
          rw [hv, map_zero]; simp
    rw [hz, add_zero]
  rw [hfilt]
  have hbij : ∑ D ∈ Finset.univ.filter (dbEmptyTotalExcept xStar),
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2 =
    ∑ H : {H : dom iTarget → BitVec m // H xStar = rStar},
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), progDbOfTable xStar H.1)‖ ^ 2 :=
    (Finset.sum_bij (fun (H : {H : dom iTarget → BitVec m // H xStar = rStar}) _ =>
        progDbOfTable xStar H.1)
      (fun H _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, dbEmptyTotalExcept_progDbOfTable xStar H.1⟩)
      (fun H₁ _ H₂ _ hEq => Subtype.ext <| funext fun x => by
        by_cases hx : x = xStar
        · subst hx; exact H₁.2.trans H₂.2.symm
        · have := congrFun hEq x; simpa [progDbOfTable, hx] using this)
      (fun D hD => by
        have hDt : dbEmptyTotalExcept xStar D := (Finset.mem_filter.mp hD).2
        refine ⟨⟨progTableOfDB xStar rStar D, progTableOfDB_self xStar rStar D⟩,
          Finset.mem_univ _, funext fun x => ?_⟩
        by_cases hx : x = xStar
        · subst hx; simp [progDbOfTable, hDt.1]
        · simp only [progDbOfTable, progTableOfDB, hx, ↓reduceIte]
          cases hDx : D x with
          | none => have := hDt.2 x hx; simp [hDx] at this
          | some v => rfl)
      (fun _ _ => rfl)).symm
  rw [hbij]
  have hterm : ∀ H : {H : dom iTarget → BitVec m // H xStar = rStar},
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), progDbOfTable xStar H.1)‖ ^ 2 =
        interactiveProb A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x))
          (fun _ q => respOf q H.1) /
          (Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} : ℝ) := by
    intro H
    set D := progDbOfTable xStar H.1
    have hD : dbEmptyTotalExcept xStar D := dbEmptyTotalExcept_progDbOfTable xStar H.1
    have htable : progTableOfDB xStar rStar D = H.1 := by
      rw [show progTableOfDB xStar rStar D = programAt xStar rStar H.1 from
        progTableOfDB_progDbOfTable xStar rStar H.1]
      funext x; by_cases hx : x = xStar
      · subst hx; simp [H.2]
      · simp [hx]
    obtain ⟨h_eq, h_zero⟩ := htot D hD
    simp only [htable] at h_eq h_zero
    set O_dec : Fin qD → Q → Resp := fun _ q => respOf q H.1
    set c : ℝ := 1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ)
    rw [Finset.sum_eq_single xStar]
    · rw [Finset.sum_eq_single (0#m)]
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun rec : Fin qD → Option (Q × Resp) =>
            ∃ qs : Fin qD → Q, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))]
        have hrest0 : ∑ rec ∈ Finset.univ.filter (fun rec =>
            ¬ ∃ qs : Fin qD → Q, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
            ∑ s, ‖liftAdvOp P ψstd (xStar, 0#m, (s, rec), D)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => by
            rw [liftAdvOp_apply]; change ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p =>
              ψstd (xStar, 0#m, p, D)) (s, rec)‖ ^ 2 = 0
            have hv : (WithLp.toLp 2 fun s' => ψstd (xStar, 0#m, (s', rec), D)) = 0 := by
              ext s'; exact h_zero rec (Finset.mem_filter.mp hrec).2 xStar (0#m) s'
            simp [mixedPurifiedOutProj, ctrlFiberOp_apply, hv]
        rw [hrest0, add_zero]
        have hsum_qs : ∑ rec ∈ Finset.univ.filter (fun rec =>
            ∃ qs : Fin qD → Q, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
            ∑ s, ‖liftAdvOp P ψstd (xStar, 0#m, (s, rec), D)‖ ^ 2 =
          ∑ qs : Fin qD → Q,
            c ^ 2 * measProb (A.outProj (realizeTranscript (le_refl qD) O_dec qs))
              (runInteractiveQAlg A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x)) O_dec qs) := by
          symm
          refine Finset.sum_bij (fun qs _ => partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))
            (fun qs _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, qs, rfl⟩)
            (fun _ _ _ _ heq => funext fun k => by
              have := congrFun heq k
              exact (by simpa [partialMixedRecord, realizeTranscript, k.isLt] using this :
                _ ∧ _).1)
            (fun _ hrec => by rcases (Finset.mem_filter.mp hrec).2 with ⟨qs, rfl⟩; exact ⟨qs, Finset.mem_univ _, rfl⟩)
            (fun qs _ => ?_)
          dsimp only [measProb, runInteractiveQAlg]; rw [QState.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [liftAdvOp_apply]; change _ = ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p =>
            ψstd (xStar, 0#m, p, D)) (s, partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))‖ ^ 2
          have hv : (WithLp.toLp 2 fun s' => ψstd (xStar, 0#m, (s',
              partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)), D)) =
            (c : ℂ) • branchStateAux A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x))
              O_dec qD (le_refl qD) qs := by
            ext s'
            have h := h_eq qs xStar (0#m) s'
            simp only [and_self, ↓reduceIte] at h
            exact h
          simp only [mixedPurifiedOutProj, ctrlFiberOp_apply, readMixedPrefix_partialMixedRecord,
            hv, map_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < c)]
        rw [hsum_qs, ← Finset.mul_sum]
        have hcsq : c ^ 2 = (Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} : ℝ)⁻¹ := by
          dsimp only [c]
          rw [div_pow, one_pow, Real.sq_sqrt (by positivity), hcard_eq, one_div]
        rw [hcsq, inv_mul_eq_div]; rfl
      · intro b _ hb
        exact Finset.sum_eq_zero fun rec _ => Finset.sum_eq_zero fun s _ => by
          rw [liftAdvOp_apply]; change ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p =>
            ψstd (xStar, b, p, D)) (s, rec)‖ ^ 2 = 0
          have hv : (WithLp.toLp 2 fun p => ψstd (xStar, b, p, D)) = 0 := by
            ext ⟨s', rec'⟩
            change ψstd (xStar, b, (s', rec'), D) = 0
            by_cases hrec : ∃ qs : Fin qD → Q, rec' = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)
            · rcases hrec with ⟨qs, rfl⟩
              have h := h_eq qs xStar b s'
              rw [ite_eq_right (fun h' => hb h'.2)] at h; exact h
            · exact h_zero rec' hrec xStar b s'
          rw [hv, map_zero]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun rec _ => Finset.sum_eq_zero fun s _ => by
        rw [liftAdvOp_apply]; change ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p =>
          ψstd (a, b, p, D)) (s, rec)‖ ^ 2 = 0
        have hv : (WithLp.toLp 2 fun p => ψstd (a, b, p, D)) = 0 := by
          ext ⟨s', rec'⟩
          change ψstd (a, b, (s', rec'), D) = 0
          by_cases hrec : ∃ qs : Fin qD → Q, rec' = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)
          · rcases hrec with ⟨qs, rfl⟩
            have h := h_eq qs a b s'
            rw [ite_eq_right (fun h' => ha h'.1)] at h; exact h
          · exact h_zero rec' hrec a b s'
        rw [hv, map_zero]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm, ← Finset.sum_div]

/-- **Mixed live equivalence (unconditioned average form):** tracing out `D_FO` in `runMixedLive`
equals running `A` against uniform `H : dom iTarget → BitVec m` programmed at `xStar ↦ rStar`,
with the live decryption oracle `fun _ q => respOf q (programAt xStar rStar H)`. -/
theorem mixed_live_equiv_uniform :
    measProb (liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj A)))
        (runMixedLive A iTarget hi xStar rStar H_rest respOf) =
      (∑ H : dom iTarget → BitVec m,
        interactiveProb A
          (mergeTables iTarget H_rest (fun x => hi.symm ▸ programAt xStar rStar H x))
          (fun _ q => respOf q (programAt xStar rStar H))) /
        (Fintype.card (dom iTarget → BitVec m) : ℝ) := by
  rw [mixed_live_equiv_uniform_conditioned]
  exact (avg_programAt_eq_avg_conditioned xStar rStar fun H =>
    interactiveProb A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H x))
      (fun _ q => respOf q H)).symm

end MixedLive

/-! ## Honest Xiphos specialization (`runHonestMixedLive`) -/

section HonestMixed

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W)
  (smp : HonestSample T m) (b : Bool)
  (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)

/-- Fixed tables for all six classical oracles `(H_div, H_ct, H_ss, H_fb, H_pk, H_KDF)` in
**Honest Game 1** (leaving only `H_FO` compressed). -/
def honestOtherTables :
    OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO :=
  dropOracle (smp.honestGame1Tables cfg hCt hPk (fun _ => 0#m)) .H_FO

/-- **Honest mixed live execution:** runs `A` with fixed `(hCt, hPk, hDiv, hSs, hFb, hKdf)`,
compressed programmed `H_FO` at `(x*, r*)`, and the exact live guarded `honestDecapOracle`. -/
noncomputable def runHonestMixedLive :
    QState (MixedLiveBasis (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
      (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) (m := m) .H_FO) :=
  runMixedLive (A.toInteractiveQAlg (honestView cfg smp b)) .H_FO rfl
    (smp.challengeFoKey cfg hPk) smp.rStarBits
    (honestOtherTables cfg smp hCt hPk)
    (fun q hFO => honestDecapOracle cfg smp b hCt hPk hFO q)

/-- In `runHonestMixedLive`, the challenge slot `D_FO (m*, h_{j*})` stays `none` identically. -/
theorem honest_mixed_live_preserves_empty :
    dbEmptyAt (smp.challengeFoKey cfg hPk) (runHonestMixedLive cfg A smp b hCt hPk) :=
  mixed_live_preserves_empty (A.toInteractiveQAlg (honestView cfg smp b)) .H_FO rfl
    (smp.challengeFoKey cfg hPk) smp.rStarBits (honestOtherTables cfg smp hCt hPk)
    (fun q hFO => honestDecapOracle cfg smp b hCt hPk hFO q)

/-- **Honest mixed live equivalence:** tracing out `D_FO` in `runHonestMixedLive` equals
averaging `interactiveProb` over all `hFO : T.Msg × T.PkHash → BitVec m` with `H_FO(x*) = r*`
and live `honestDecapOracle`. -/
theorem honest_mixed_live_equiv_uniform :
    let _ : Fintype T.Msg := T.fintypeMsg
    let _ : Fintype T.PkHash := T.fintypePkHash
    measProb (liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj (A.toInteractiveQAlg (honestView cfg smp b)))))
        (runHonestMixedLive cfg A smp b hCt hPk) =
      (∑ hFO : T.Msg × T.PkHash → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (smp.honestGame1Tables cfg hCt hPk hFO)
          (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)) /
        (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
  dsimp only
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  have hmain := mixed_live_equiv_uniform
    (A := A.toInteractiveQAlg (honestView cfg smp b))
    (iTarget := .H_FO) (hi := rfl)
    (xStar := smp.challengeFoKey cfg hPk) (rStar := smp.rStarBits)
    (H_rest := honestOtherTables cfg smp hCt hPk)
    (respOf := fun q hFO => honestDecapOracle cfg smp b hCt hPk hFO q)
  change measProb (liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj
      (A.toInteractiveQAlg (honestView cfg smp b)))))
      (runMixedLive (A.toInteractiveQAlg (honestView cfg smp b)) .H_FO rfl
        (smp.challengeFoKey cfg hPk) smp.rStarBits (honestOtherTables cfg smp hCt hPk)
        (fun q hFO => honestDecapOracle cfg smp b hCt hPk hFO q)) = _
  rw [hmain]
  have htbl_eq : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      smp.honestGame1Tables cfg hCt hPk (programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO) =
        smp.honestGame1Tables cfg hCt hPk hFO := fun hFO =>
    funext fun i => by cases i <;> simp [HonestSample.honestGame1Tables, HonestSample.programHFO]
  refine congrArg (· / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ))
    (Finset.sum_congr rfl fun hFO _ => ?_)
  have htbl : mergeTables .H_FO (honestOtherTables cfg smp hCt hPk)
      (fun x => programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO x) =
      smp.honestGame1Tables cfg hCt hPk hFO :=
    funext fun i => by
      cases i <;> simp [mergeTables, honestOtherTables, dropOracle,
        HonestSample.honestGame1Tables, HonestSample.programHFO]
  have hdec : (fun (_ : Fin qD) q => honestDecapOracle cfg smp b hCt hPk
      (programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO) q) =
      (fun _ => honestDecapOracle cfg smp b hCt hPk hFO) :=
    funext fun _ => funext fun q => by
      change decapU12Oracle cfg.alg smp.secretVec smp.rhoOf cfg.ivkC (smp.challengeQuery cfg b)
        (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk
          (programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO))) q = _
      rw [htbl_eq hFO]; rfl
  rw [htbl, hdec]

/-- **Outer `(hCt, hPk)` average of `runHonestMixedLive` equals `probHonestGame1` exactly.** -/
theorem avg_honest_mixed_live_eq_probHonestGame1 :
    let _ : Fintype T.Msg := T.fintypeMsg
    let _ : Fintype T.PkHash := T.fintypePkHash
    honestSampleAvg cfg (fun smp =>
      (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
        measProb (liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj (A.toInteractiveQAlg (honestView cfg smp b)))))
          (runHonestMixedLive cfg A smp b hCt hPk)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) =
    probHonestGame1 cfg A b := by
  dsimp only
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold honestSampleAvg probHonestGame1 avgCtPkFo
  congr 1; funext smp; congr 1
  simp_rw [honest_mixed_live_equiv_uniform, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) _]

end HonestMixed

end Xiphos.QROM

