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
compressed in `D_FO : DB (T.Msg × T.PkHash) m`, overriding `x* = (m*, h_{j*})` by ordinary XOR
with `r*` at `x*` and by `compOLocal` elsewhere so `D_FO x* = none` throughout execution.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Elementary basis-permutation, support, and `DBRest`-splitting helpers -/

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
    dbEmptyAt xStar (compInitState A) := fun _ _ _ D hsome => by
  have hdne : D ≠ emptyDB X m := fun h => by subst h; simp [emptyDB] at hsome
  simp [compInitState, tensorDB_apply, QState.basis, EuclideanSpace.single, hdne.symm]

/-- `liftAdvOp U` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_liftAdvOp {X Z : Type*} {m : ℕ} (xStar : X)
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (liftAdvOp U ψ) := fun _ _ _ D hsome => by
  rw [liftAdvOp_apply, show (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D)) = 0 by
    ext ⟨_, _, _⟩; exact hψ _ _ _ D hsome, map_zero]; rfl

/-- `dbPropProj P` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_dbPropProj {X Z : Type*} {m : ℕ} (xStar : X)
    (P : DB X m → Prop) [DecidablePred P]
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (dbPropProj P ψ) := fun x y z D hsome => by
  change (if P D then ψ (x, y, z, D) else 0) = 0; simp [hψ x y z D hsome]

/-- `compO m` preserves `dbEmptyAt xStar` whenever the query register avoids `xStar`. -/
theorem compO_preserves_empty_of_ne {X Z : Type*} [DecidableEq X] {m : ℕ} (xStar : X)
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbEmptyAt xStar ψ)
    (hne : ∀ y z D, ψ (xStar, y, z, D) = 0) :
    dbEmptyAt xStar (compO m ψ) := fun x y z D hsome => by
  by_cases hx : x = xStar
  · subst hx
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 by ext ⟨_, _⟩; exact hne _ z _, map_zero]; rfl
  · change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 by
      ext ⟨_, _⟩; exact hψ x _ z _ (by rwa [Function.update_of_ne (Ne.symm hx)]), map_zero]; rfl

/-! ## Shared `DBRest` splitting helpers (used by both intertwining and single-coord collapse) -/

private abbrev RestExcept2 {X : Type*} (xStar x : X) (m : ℕ) :=
  {x' : X // x' ≠ xStar ∧ x' ≠ x} → Option (BitVec m)

private def dbRestSplitEquiv {X : Type*} [DecidableEq X] {xStar x : X} (hx : x ≠ xStar) (m : ℕ) :
    DBRest X m xStar ≃ Option (BitVec m) × RestExcept2 xStar x m where
  toFun R := (R ⟨x, hx⟩, fun v => R ⟨v.1, v.2.1⟩)
  invFun p u := if h : u.1 = x then p.1 else p.2 ⟨u.1, u.2, h⟩
  left_inv R := funext fun ⟨u, hu⟩ => by by_cases h : u = x <;> [subst h; skip] <;> simp [*]
  right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun v => by simp [v.2.2])

private theorem dbMerge_restSplit_self {X : Type*} [DecidableEq X] {xStar x : X}
    (hx : x ≠ xStar) (m : ℕ) (dx : Option (BitVec m)) (r : RestExcept2 xStar x m)
    (d₀ : Option (BitVec m)) :
    dbMerge xStar ((dbRestSplitEquiv hx m).symm (dx, r)) d₀ x = dx := by
  simp [dbMerge_ne hx, dbRestSplitEquiv]

private theorem dbMerge_restSplit_update {X : Type*} [DecidableEq X] {xStar x : X}
    (hx : x ≠ xStar) (m : ℕ) (dx dx' : Option (BitVec m)) (r : RestExcept2 xStar x m)
    (d₀ : Option (BitVec m)) :
    Function.update (dbMerge xStar ((dbRestSplitEquiv hx m).symm (dx, r)) d₀) x dx' =
      dbMerge xStar ((dbRestSplitEquiv hx m).symm (dx', r)) d₀ := funext fun x' => by
  by_cases h1 : x' = x
  · subst h1; simp [dbMerge_restSplit_self]
  · rw [Function.update_of_ne h1]
    by_cases h2 : x' = xStar <;> [subst h2; skip] <;> simp [dbMerge_ne, dbRestSplitEquiv, *]

private theorem prod_except_split {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    {xStar x : X} (hx : x ≠ xStar) (f g : DB X m) :
    (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (f u.1) (g u.1)) =
      stdDecompMat m (f x) (g x) *
        ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (f v.1) (g v.1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨x, hx⟩ : {x' : X // x' ≠ xStar}))]
  exact congrArg _ <| Finset.prod_bij
    (fun u hu => ⟨u.1, u.2, fun e => (Finset.mem_erase.mp hu).1 (Subtype.ext e)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun v _ => ⟨⟨v.1, v.2.1⟩, Finset.mem_erase.mpr
      ⟨fun e => v.2.2 (congrArg Subtype.val e), Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

private theorem prod_except_split_rest {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    {xStar x : X} (hx : x ≠ xStar) (f : DB X m) (dx : Option (BitVec m))
    (r : RestExcept2 xStar x m) (d₀ : Option (BitVec m)) :
    (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (f u.1) ((dbRestSplitEquiv hx m).symm (dx, r) u)) =
      stdDecompMat m (f x) dx *
        ∏ v : {x' : X // x' ≠ xStar ∧ x' ≠ x}, stdDecompMat m (f v.1) (r v) := by
  have h := prod_except_split m hx f (dbMerge xStar ((dbRestSplitEquiv hx m).symm (dx, r)) d₀)
  rw [dbMerge_restSplit_self] at h
  convert h using 1
  · exact Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]
  · congr 1; exact Finset.prod_congr rfl fun v _ => by
      simp [dbMerge_ne v.2.1, dbRestSplitEquiv, v.2.2]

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
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ g u := by by_contra h; push Not at h; exact heq (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

/-! ## Programmed compressed oracle `progCompO` -/

/-- Programmed compressed oracle: XORs with `rStar` at `xStar` and applies `compOLocal` elsewhere. -/
noncomputable def progCompO {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    if t.1 = xStar then ψ (t.1, t.2.1 ^^^ rStar, t.2.2.1, t.2.2.2)
    else compOLocal m (WithLp.toLp 2 fun p =>
      ψ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2)) (t.2.1, t.2.2.2 t.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩; by_cases hx : x = xStar
    · simp [hx]
    · simp only [hx, ↓reduceIte, PiLp.add_apply]
      exact congrArg (fun f : QState _ => f (y, D x))
        ((congrArg (compOLocal m) (by ext ⟨_, _⟩; rfl :
          (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
            (ψ + φ) (x, p.1, z, Function.update D x p.2)) =
          (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) +
          (WithLp.toLp 2 fun p => φ (x, p.1, z, Function.update D x p.2)))).trans
          (map_add (compOLocal m) _ _))
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩; by_cases hx : x = xStar
    · simp [hx]
    · simp only [hx, ↓reduceIte, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
      exact congrArg (fun f : QState _ => f (y, D x))
        ((congrArg (compOLocal m) (by ext ⟨_, _⟩; rfl :
          (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
            (c • ψ) (x, p.1, z, Function.update D x p.2)) =
          c • (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)))).trans
          (map_smul (compOLocal m) c _))

/-- `progCompO` at `xStar` performs ordinary XOR with `rStar`. -/
@[simp] theorem progCompO_apply_self {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) (ψ : QState (X × BitVec m × Z × DB X m))
    (y : BitVec m) (z : Z) (D : DB X m) :
    progCompO m xStar rStar ψ (xStar, y, z, D) = ψ (xStar, y ^^^ rStar, z, D) := by
  simp [progCompO]

/-- `progCompO` at `x ≠ xStar` agrees identically with `compO m`. -/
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
      ext ⟨_, _⟩; rw [progCompO_apply_ne m hx]
      change compOLocal m (WithLp.toLp 2 fun q =>
        ψ (x, q.1, z, Function.update (Function.update D x _) x q.2)) (_, Function.update D x _ x) = _
      simp only [Function.update_idem, Function.update_self]
    change compOLocal m (WithLp.toLp 2 fun p =>
      progCompO m xStar rStar ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = ψ (x, y, z, D)
    rw [harg]
    simpa [Function.update_eq_self] using congrArg (· (y, D x))
      (LinearMap.congr_fun (compOLocal_involutive m)
        (WithLp.toLp 2 fun q => ψ (x, q.1, z, Function.update D x q.2)))

/-- `progCompO` is unitary. -/
theorem progCompO_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ)
    (xStar : X) (rStar : BitVec m) :
    IsUnitary (progCompO (Z := Z) m xStar rStar) := fun ψ φ => by
  have hsum : ∀ f g : QState (X × BitVec m × Z × DB X m),
      ⟪f, g⟫_ℂ = ∑ x, ∑ y, ∑ z, ∑ D, starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D) :=
    fun _ _ => by rw [QState.inner_eq_sum]; simp_rw [Fintype.sum_prod_type]
  rw [hsum, hsum]; refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = xStar
  · subst hx; simp only [progCompO_apply_self]
    exact Fintype.sum_equiv (bitVecXorEquiv rStar) _ _ fun _ => rfl
  · simp_rw [progCompO_apply_ne m hx]
    have hfib : ∀ f g : QState (X × BitVec m × Z × DB X m),
        ∑ y, ∑ z, ∑ D, starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D) =
        ∑ z, ∑ D_rest : DBRest X m x, ∑ p : BitVec m × Option (BitVec m),
          starRingEnd ℂ (f (x, p.1, z, dbMerge x D_rest p.2)) *
            g (x, p.1, z, dbMerge x D_rest p.2) := fun f g => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
      simp_rw [show ∀ y, ∑ D, starRingEnd ℂ (f (x, y, z, D)) * g (x, y, z, D) =
          ∑ D_rest : DBRest X m x, ∑ d, starRingEnd ℂ (f (x, y, z, dbMerge x D_rest d)) *
            g (x, y, z, dbMerge x D_rest d) from fun y =>
        (Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl).symm.trans
          (Fintype.sum_prod_type _)]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun D_rest _ =>
        (Fintype.sum_prod_type fun p : BitVec m × Option (BitVec m) =>
          starRingEnd ℂ (f (x, p.1, z, dbMerge x D_rest p.2)) *
            g (x, p.1, z, dbMerge x D_rest p.2)).symm
    rw [hfib, hfib]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun D_rest _ => by
      simpa [QState.inner_eq_sum, compO_apply_merge] using compOLocal_isUnitary m
        (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2))
        (WithLp.toLp 2 fun p => φ (x, p.1, z, dbMerge x D_rest p.2))

/-- `progCompO` preserves `D xStar = none` identically. -/
theorem programmed_compO_preserves_empty {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (progCompO m xStar rStar ψ) := fun x y z D hsome => by
  by_cases hx : x = xStar
  · subst hx; rw [progCompO_apply_self]; exact hψ x (y ^^^ rStar) z D hsome
  · rw [progCompO_apply_ne m hx]
    change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
    rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 by
      ext ⟨_, _⟩; exact hψ x _ z _ (by rwa [Function.update_of_ne (Ne.symm hx)]), map_zero]; rfl

/-- `progCompO` increases `dbSize` support by at most `1`. -/
theorem progCompO_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] {m k : ℕ}
    (xStar : X) (rStar : BitVec m) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hψ : dbSupportLe k ψ) :
    dbSupportLe (k + 1) (progCompO m xStar rStar ψ) := fun x y z D hD => by
  by_cases hx : x = xStar
  · subst hx; rw [progCompO_apply_self]; exact hψ x (y ^^^ rStar) z D (by omega)
  · rw [progCompO_apply_ne m hx]; exact compO_dbSupportLe hψ x y z D hD

/-- Outside `xStar`, `progCompO` agrees identically with `compO`. -/
theorem progCompO_eq_compO_on_outside {X Z : Type*} [DecidableEq X] (m : ℕ)
    (xStar : X) (rStar : BitVec m) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hout : ∀ y z D, ψ (xStar, y, z, D) = 0) :
    progCompO m xStar rStar ψ = compO m ψ := by
  ext ⟨x, y, z, D⟩; by_cases hx : x = xStar
  · subst hx; rw [progCompO_apply_self, hout]
    change 0 = compOLocal m (WithLp.toLp 2 fun p =>
      ψ (x, p.1, z, Function.update D x p.2)) (y, D x)
    rw [show (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 by ext ⟨_, _⟩; exact hout _ z _, map_zero]; rfl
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
  map_add' _ _ := by ext ⟨_, _, _, _⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨_, _, _, _⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Coordinate formula for `decompExceptLift m xStar`. -/
theorem decompExceptLift_apply {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (xStar : X)
    (ψ : QState (X × BitVec m × Z × DB X m)) (a : X) (b : BitVec m) (z : Z) (D : DB X m) :
    decompExceptLift m xStar ψ (a, b, z, D) =
      ∑ D'_rest : DBRest X m xStar,
        (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D u.1) (D'_rest u)) *
          ψ (a, b, z, dbMerge xStar D'_rest (D xStar)) := rfl

private theorem decompExceptLift_apply_merge {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (xStar : X) (ψ : QState (X × BitVec m × Z × DB X m)) (a : X) (b : BitVec m) (z : Z)
    (D_rest : DBRest X m xStar) (d₀ : Option (BitVec m)) :
    decompExceptLift m xStar ψ (a, b, z, dbMerge xStar D_rest d₀) =
      ∑ D'_rest : DBRest X m xStar,
        (∏ u : {x' : X // x' ≠ xStar}, stdDecompMat m (D_rest u) (D'_rest u)) *
          ψ (a, b, z, dbMerge xStar D'_rest d₀) := by
  rw [decompExceptLift_apply, dbMerge_self]
  exact Finset.sum_congr rfl fun _ _ => congrArg (· * _) <|
    Finset.prod_congr rfl fun u _ => by rw [dbMerge_ne u.2]

/-- `decompExceptLift m xStar` is involutive. -/
theorem decompExceptLift_apply_self {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (xStar : X)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompExceptLift m xStar (decompExceptLift m xStar ψ) = ψ := by
  ext ⟨a, b, z, D⟩
  obtain ⟨⟨D_rest, d₀⟩, rfl⟩ := (dbSplitEquiv m xStar).symm.surjective D
  change decompExceptLift m xStar (decompExceptLift m xStar ψ)
    (a, b, z, dbMerge xStar D_rest d₀) = ψ (a, b, z, dbMerge xStar D_rest d₀)
  rw [decompExceptLift_apply_merge]
  simp_rw [decompExceptLift_apply_merge, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ D''_rest : DBRest X m xStar,
      ∑ D'_rest : DBRest X m xStar, (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
        ((∏ u, stdDecompMat m (D'_rest u) (D''_rest u)) * ψ (a, b, z, dbMerge xStar D''_rest d₀)) =
      (if D_rest = D''_rest then (1 : ℂ) else 0) * ψ (a, b, z, dbMerge xStar D''_rest d₀) :=
    fun D''_rest => by
      rw [← prod_stdDecompMat_mul_self_except m D_rest D''_rest, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single D_rest (fun _ _ h => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- `decompExceptLift m xStar` is self-adjoint. -/
theorem decompExceptLift_selfAdjoint {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (xStar : X) (ψ φ : QState (X × BitVec m × Z × DB X m)) :
    ⟪decompExceptLift m xStar ψ, φ⟫_ℂ = ⟪ψ, decompExceptLift m xStar φ⟫_ℂ := by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun z _ => ?_
  have hre : ∀ F : DB X m → ℂ,
      ∑ D, F D = ∑ d₀, ∑ D_rest : DBRest X m xStar, F (dbMerge xStar D_rest d₀) := fun F =>
    (Fintype.sum_equiv (dbSplitEquiv m xStar).symm _ F fun _ => rfl).symm.trans
      (Fintype.sum_prod_type_right _)
  rw [hre, hre]; refine Finset.sum_congr rfl fun d₀ _ => ?_
  simp_rw [decompExceptLift_apply_merge, map_sum, map_mul, map_prod, star_stdDecompMat,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D'_rest _ => Finset.sum_congr rfl fun D_rest _ => ?_
  rw [show (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) =
    ∏ u, stdDecompMat m (D'_rest u) (D_rest u) from
    Finset.prod_congr rfl fun _ _ => stdDecompMat_symm m _ _]; ring

/-- `decompExceptLift m xStar` is unitary. -/
theorem decompExceptLift_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (xStar : X) : IsUnitary (decompExceptLift (X := X) (Z := Z) m xStar) := fun _ _ => by
  rw [decompExceptLift_selfAdjoint, decompExceptLift_apply_self]

/-- `liftAdvOp U` commutes identically with `decompExceptLift m xStar`. -/
theorem liftAdvOp_comm_decompExceptLift {X Z : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X)
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompExceptLift m xStar (liftAdvOp U ψ) = liftAdvOp U (decompExceptLift m xStar ψ) := by
  ext ⟨a, b, z, D⟩; simp only [decompExceptLift_apply, liftAdvOp_apply]
  have hv : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
      ∑ D'_rest : DBRest X m xStar,
        (∏ u, stdDecompMat m (D u.1) (D'_rest u)) * ψ (s.1, s.2.1, s.2.2, dbMerge xStar D'_rest (D xStar))) =
    ∑ D'_rest : DBRest X m xStar, (∏ u, stdDecompMat m (D u.1) (D'_rest u)) •
      WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, dbMerge xStar D'_rest (D xStar)) := by
    ext s; rw [WithLp.ofLp_sum]; simp
  have hval := congrArg (· (a, b, z)) ((congrArg U hv).trans (map_sum U _ _))
  rw [WithLp.ofLp_sum] at hval; simpa [map_smul, PiLp.smul_apply] using hval.symm

/-- `decompExceptLift m xStar` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_decompExceptLift {X Z : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X) {ψ : QState (X × BitVec m × Z × DB X m)}
    (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (decompExceptLift m xStar ψ) := fun a b z D hsome =>
  Finset.sum_eq_zero fun _ _ => by rw [hψ a b z _ (by simpa using hsome), mul_zero]

/-- Standard-basis programmed oracle: XORs with `rStar` at `xStar` and applies `stdO m` elsewhere. -/
def stdOProg {X Z : Type*} [DecidableEq X] (m : ℕ) (xStar : X) (rStar : BitVec m) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  involUnitary fun t =>
    if t.1 = xStar then (t.1, t.2.1 ^^^ rStar, t.2.2.1, t.2.2.2)
    else match t.2.2.2 t.1 with
      | none => t | some v => (t.1, t.2.1 ^^^ v, t.2.2.1, t.2.2.2)

/-- `stdOProg` is unitary. -/
theorem stdOProg_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    (m : ℕ) (xStar : X) (rStar : BitVec m) :
    IsUnitary (stdOProg (Z := Z) m xStar rStar) :=
  involUnitary_isUnitaryMC' fun ⟨x, _, _, D⟩ => by
    dsimp only; by_cases hx : x = xStar
    · simp [hx, BitVec.xor_assoc]
    · simp only [hx, ↓reduceIte]; cases hD : D x <;> simp [hx, hD, BitVec.xor_assoc]

/-- Exact intertwining: `decompExceptLift m xStar` intertwines `progCompO` with `stdOProg`. -/
theorem decompExceptLift_progCompO {X Z : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (xStar : X) (rStar : BitVec m) (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompExceptLift m xStar (progCompO m xStar rStar ψ) =
      stdOProg m xStar rStar (decompExceptLift m xStar ψ) := by
  ext ⟨x, y, z, D⟩
  by_cases hx : x = xStar
  · subst hx; simp [decompExceptLift_apply, stdOProg]
  · simp only [stdOProg, involUnitary_apply, hx, ↓reduceIte, decompExceptLift_apply]
    let eR := dbRestSplitEquiv hx m
    have hre : (∑ D'_rest : DBRest X m xStar,
        (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          progCompO m xStar rStar ψ (x, y, z, dbMerge xStar D'_rest (D xStar))) =
      ∑ r : RestExcept2 xStar x m,
        (∏ v, stdDecompMat m (D v.1) (r v)) *
          xorLocal m (decompLocalPair m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, dbMerge xStar (eR.symm (p.2, r)) (D xStar)))) (y, D x) := by
      rw [← Fintype.sum_equiv eR.symm _ _ fun _ => rfl, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show xorLocal m (decompLocalPair m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, dbMerge xStar (eR.symm (p.2, r)) (D xStar)))) (y, D x) =
          decompLocalPair m (compOLocal m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, dbMerge xStar (eR.symm (p.2, r)) (D xStar)))) (y, D x) by
            simp [compOLocal, decompLocalPair_apply_self],
        decompLocalPair_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dx' _ => ?_
      rw [prod_except_split_rest m hx D dx' r (D xStar), progCompO_apply_ne m hx]
      have hcomp : compO m ψ (x, y, z, dbMerge xStar (eR.symm (dx', r)) (D xStar)) =
          compOLocal m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, dbMerge xStar (eR.symm (p.2, r)) (D xStar))) (y, dx') := by
        change compOLocal m (WithLp.toLp 2 fun p =>
          ψ (x, p.1, z, Function.update (dbMerge xStar (eR.symm (dx', r)) (D xStar)) x p.2))
          (y, dbMerge xStar (eR.symm (dx', r)) (D xStar) x) = _
        rw [dbMerge_restSplit_self]
        exact congrArg (fun f : QState _ => f (y, dx')) (congrArg (compOLocal m)
          (by ext ⟨_, _⟩; dsimp only; rw [dbMerge_restSplit_update]))
      rw [hcomp]; ring
    have hre_rhs : ∀ y', decompExceptLift m xStar ψ (x, y', z, D) =
        ∑ r : RestExcept2 xStar x m, (∏ v, stdDecompMat m (D v.1) (r v)) *
          decompLocalPair m (WithLp.toLp 2 fun p =>
            ψ (x, p.1, z, dbMerge xStar (eR.symm (p.2, r)) (D xStar))) (y', D x) := fun y' => by
      rw [decompExceptLift_apply, ← Fintype.sum_equiv eR.symm _ _ fun _ => rfl,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [decompLocalPair_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun dx' _ => ?_
      rw [prod_except_split_rest m hx D dx' r (D xStar)]; ring
    rw [hre]; cases hDx : D x with
    | none => simp only [xorLocal_apply_none, hre_rhs y, hDx]
    | some v => simp only [xorLocal_apply_some, hre_rhs (y ^^^ v), hDx]

/-- Predicate characterizing databases that are empty at `xStar` and total elsewhere. -/
def dbEmptyTotalExcept {X : Type*} {m : ℕ} (xStar : X) (D : DB X m) : Prop :=
  D xStar = none ∧ ∀ x : X, x ≠ xStar → (D x).isSome

/-- Decidability of `dbEmptyTotalExcept xStar`. -/
instance instDecidablePredDbEmptyTotalExcept {X : Type*} [Fintype X] [DecidableEq X]
    {m : ℕ} (xStar : X) :
    DecidablePred (dbEmptyTotalExcept (m := m) xStar) :=
  fun D => inferInstanceAs (Decidable (D xStar = none ∧ ∀ x : X, x ≠ xStar → (D x).isSome))

/-- Reconstruct a table `X → BitVec m` returning `rStar` at `xStar` and `(D x).getD 0#m` elsewhere. -/
def progTableOfDB {X : Type*} [DecidableEq X] {m : ℕ} (xStar : X) (rStar : BitVec m)
    (D : DB X m) : X → BitVec m :=
  fun x => if x = xStar then rStar else (D x).getD (0#m)

/-- Evaluating `progTableOfDB` at `xStar` always returns `rStar`. -/
@[simp] theorem progTableOfDB_self {X : Type*} [DecidableEq X] {m : ℕ} (xStar : X)
    (rStar : BitVec m) (D : DB X m) : progTableOfDB xStar rStar D xStar = rStar := by
  simp [progTableOfDB]

/-- Encode a table `H : X → BitVec m` as a DB empty at `xStar` and `some (H x)` elsewhere. -/
def progDbOfTable {X : Type*} [DecidableEq X] {m : ℕ} (xStar : X)
    (H : X → BitVec m) : DB X m :=
  fun x => if x = xStar then none else some (H x)

/-- `progDbOfTable xStar H` satisfies `dbEmptyTotalExcept xStar`. -/
theorem dbEmptyTotalExcept_progDbOfTable {X : Type*} [DecidableEq X] {m : ℕ}
    (xStar : X) (H : X → BitVec m) :
    dbEmptyTotalExcept xStar (progDbOfTable xStar H) :=
  ⟨by simp [progDbOfTable], fun x hx => by simp [progDbOfTable, hx]⟩

/-- Round-trip: `progTableOfDB xStar rStar (progDbOfTable xStar H) = programAt xStar rStar H`. -/
@[simp] theorem progTableOfDB_progDbOfTable {X : Type*} [DecidableEq X] {m : ℕ}
    (xStar : X) (rStar : BitVec m) (H : X → BitVec m) :
    progTableOfDB xStar rStar (progDbOfTable xStar H) = programAt xStar rStar H := by
  funext x; by_cases hx : x = xStar <;> simp [progTableOfDB, progDbOfTable, hx]

/-- Applying `decompExceptLift m xStar` to `emptyDB` yields a uniform superposition over
`dbEmptyTotalExcept xStar`. -/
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
        D xStar = none ∧ D'_rest = fun _ => none := fun _ =>
    ⟨fun h => ⟨by simpa [emptyDB] using congrFun h xStar,
        funext fun u => by simpa [dbMerge_ne u.2, emptyDB] using congrFun h u.1⟩,
     fun ⟨hd0, hDr⟩ => funext fun x => by
       by_cases hx : x = xStar <;> [subst hx; skip] <;> simp [dbMerge_ne, emptyDB, *]⟩
  by_cases hd0 : D xStar = none
  · rw [Finset.sum_eq_single (fun _ => none)]
    · rw [(hsingle _).mpr ⟨hd0, rfl⟩, show QState.basis (emptyDB X m) (emptyDB X m) = 1 by
        simp [QState.basis], mul_one]
      by_cases htot : ∀ x : X, x ≠ xStar → (D x).isSome
      · rw [ite_eq_left ⟨hd0, htot⟩]
        simp_rw [show ∀ u : {x' : X // x' ≠ xStar},
            stdDecompMat m (D u.1) none = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) from fun u => by
          cases hDu : D u.1 with
          | none => have := htot u.1 u.2; simp [hDu] at this
          | some _ => rfl]
        have hsqrt_pow : ∀ (x : ℝ), 0 ≤ x → ∀ n : ℕ, (Real.sqrt x) ^ n = Real.sqrt (x ^ n) := by
          intro x hx n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx n)]
        rw [Finset.prod_const, Finset.card_univ, ← Complex.ofReal_pow, one_div_pow,
          hsqrt_pow _ (by positivity), Fintype.card_fun, card_bitVec, Nat.cast_pow,
          Nat.cast_pow, Nat.cast_ofNat]
      · rw [ite_eq_right (fun h => htot h.2)]; push Not at htot
        rcases htot with ⟨x, hx, hnone⟩
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨x, hx⟩)
          (by simp [Option.not_isSome_iff_eq_none.mp hnone, stdDecompMat])
    · intro _ _ hne
      have hne' : dbMerge xStar _ (D xStar) ≠ emptyDB X m := fun h => hne ((hsingle _).mp h).2
      simp [QState.basis, EuclideanSpace.single, hne'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right (fun h => hd0 h.1)]
    exact Finset.sum_eq_zero fun D'_rest _ => by
      have hne' : dbMerge xStar D'_rest (D xStar) ≠ emptyDB X m := fun h => hd0 ((hsingle D'_rest).mp h).1
      simp [QState.basis, EuclideanSpace.single, hne'.symm]

/-- Equivalence between `{x' : X // x' ≠ xStar} → BitVec m` and `{H : X → BitVec m // H xStar = rStar}`. -/
def tableCondEquiv (X : Type*) [DecidableEq X] (m : ℕ) (xStar : X) (rStar : BitVec m) :
    ({x' : X // x' ≠ xStar} → BitVec m) ≃ {H : X → BitVec m // H xStar = rStar} where
  toFun f := ⟨fun x => if h : x = xStar then rStar else f ⟨x, h⟩, by simp⟩
  invFun H u := H.1 u.1
  left_inv _ := funext fun u => by simp [u.2]
  right_inv := fun ⟨_, hH⟩ => Subtype.ext <| funext fun x => by
    by_cases h : x = xStar <;> [subst h; skip] <;> simp [*]

/-! ## Interactive mixed live execution (`runMixedLive`) -/

/-- Purified register for mixed live execution: `MultiReg` paired with a `qD`-slot transcript log. -/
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

local notation "MLSt" =>
  QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
    (Resp := Resp) (qD := qD) (m := m) iTarget)
local notation "MLOp" =>
  QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
    (Resp := Resp) (qD := qD) (m := m) iTarget) →ₗ[ℂ]
  QState (MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
    (Resp := Resp) (qD := qD) (m := m) iTarget)

/-- Initial purified state `A.initState ⊗ |fun _ => none⟩` on `MixedLivePurifiedReg`. -/
def mixedPurifiedInit : QState (MixedLivePurifiedReg dom outBits W Q Resp qD) :=
  WithLp.toLp 2 fun p => if p.2 = (fun _ => none) then A.initState p.1 else 0

/-- `mixedPurifiedInit A` has unit norm. -/
theorem norm_mixedPurifiedInit : ‖mixedPurifiedInit A‖ = 1 := by
  have hsq : ‖mixedPurifiedInit A‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type_right,
      Finset.sum_eq_single (fun _ : Fin qD => (none : Option (Q × Resp)))]
    · simp only [mixedPurifiedInit, ↓reduceIte]; rw [← QState.norm_sq_eq, A.initState_norm, one_pow]
    · intro _ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [mixedPurifiedInit, hne]
    · simp
  nlinarith [norm_nonneg (mixedPurifiedInit A)]

/-- Classically-controlled block unitary reading the transcript from `rec`. -/
def mixedCtrlBlockUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    QState (MixedLivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (MixedLivePurifiedReg dom outBits W Q Resp qD) :=
  ctrlFiberOp fun rec =>
    match readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => LinearMap.id | some τ => A.blockUnitaries r τ k

/-- Every `mixedCtrlBlockUnitary` is unitary. -/
theorem mixedCtrlBlockUnitary_isUnitary (r : Fin (qD + 1)) (k : Fin ((A.sched r).length + 1)) :
    IsUnitary (mixedCtrlBlockUnitary A r k) :=
  ctrlFiberOp_isUnitary fun rec => by
    cases readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec with
    | none => exact IsUnitary.id | some _ => exact A.blockUnitaries_unitary r _ k

/-- Final output projector reading the full live transcript from `rec`. -/
def mixedPurifiedOutProj :
    QState (MixedLivePurifiedReg dom outBits W Q Resp qD) →ₗ[ℂ]
      QState (MixedLivePurifiedReg dom outBits W Q Resp qD) :=
  ctrlFiberOp fun rec =>
    match readMixedPrefix? (le_refl qD) rec with
    | none => 0 | some τ => A.outProj τ

/-- `mixedPurifiedOutProj A` is an orthogonal projector. -/
theorem mixedPurifiedOutProj_isProj : IsProj (mixedPurifiedOutProj A) :=
  ctrlFiberOp_isProj fun rec => by
    cases readMixedPrefix? (le_refl qD) rec with
    | none => exact ⟨by ext _ _; simp, fun _ _ => by simp⟩ | some _ => exact A.outProj_isProj _

/-- Standard-basis live response recorder unitary writing `(q, respOf q H)` into `rec r`. -/
def stdRecordMixedRespUnitary (r : Fin qD) : MLOp :=
  involUnitary fun ⟨a, b, (s, rec), D⟩ =>
    let q := A.queryExtract r s
    (a, b, (s, Function.update rec r (swapVal none (some (q, respOf q (progTableOfDB xStar rStar D))) (rec r))), D)

/-- `stdRecordMixedRespUnitary` is unitary. -/
theorem stdRecordMixedRespUnitary_isUnitary (r : Fin qD) :
    IsUnitary (stdRecordMixedRespUnitary A iTarget xStar rStar respOf r) :=
  involUnitary_isUnitaryMC' fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- `stdRecordMixedRespUnitary` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_stdRecordMixedRespUnitary (r : Fin qD) {ψ : MLSt} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (stdRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ) :=
  fun a b _ D hsome => hψ a b _ D hsome

/-- Compressed-basis live response recorder unitary: conjugates `stdRecordMixedRespUnitary` by
`decompExceptLift m xStar`. -/
noncomputable def compRecordMixedRespUnitary (r : Fin qD) : MLOp :=
  (decompExceptLift m xStar).comp
    ((stdRecordMixedRespUnitary A iTarget xStar rStar respOf r).comp (decompExceptLift m xStar))

/-- `compRecordMixedRespUnitary` is unitary. -/
theorem compRecordMixedRespUnitary_isUnitary (r : Fin qD) :
    IsUnitary (compRecordMixedRespUnitary A iTarget xStar rStar respOf r) :=
  (decompExceptLift_isUnitary m xStar).comp
    ((stdRecordMixedRespUnitary_isUnitary A iTarget xStar rStar respOf r).comp
      (decompExceptLift_isUnitary m xStar))

/-- `compRecordMixedRespUnitary` preserves `dbEmptyAt xStar`. -/
theorem dbEmptyAt_compRecordMixedRespUnitary (r : Fin qD) {ψ : MLSt} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (compRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ) :=
  dbEmptyAt_decompExceptLift m xStar
    (dbEmptyAt_stdRecordMixedRespUnitary A iTarget xStar rStar respOf r
      (dbEmptyAt_decompExceptLift m xStar hψ))

/-- Intertwining identity for `compRecordMixedRespUnitary` under `decompExceptLift`. -/
theorem decompExceptLift_compRecordMixedRespUnitary (r : Fin qD) (ψ : MLSt) :
    decompExceptLift m xStar (compRecordMixedRespUnitary A iTarget xStar rStar respOf r ψ) =
      stdRecordMixedRespUnitary A iTarget xStar rStar respOf r (decompExceptLift m xStar ψ) := by
  simp only [compRecordMixedRespUnitary, LinearMap.comp_apply, decompExceptLift_apply_self]

/-- Single-coordinate collapse: if `respOf q H = f q (H (coord q))`, then
`compRecordMixedRespUnitary` acts on the database solely at `coord q`. -/
theorem compRecordMixedRespUnitary_single_coord (r : Fin qD)
    (coord : Q → dom iTarget) (f : Q → BitVec m → Resp)
    (hresp : ∀ q H, respOf q H = f q (H (coord q))) (ψ : MLSt)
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
  let updRec (v : BitVec m) := Function.update rec r (swapVal none (some (q, f q v)) (rec r))
  simp only [compRecordMixedRespUnitary, LinearMap.comp_apply, decompExceptLift_apply, dbMerge_self,
    stdRecordMixedRespUnitary, involUnitary_apply, hresp]
  by_cases hx : x = xStar
  · rw [ite_eq_left hx]
    have h1 : ∀ D'_rest : DBRest (dom iTarget) m xStar,
        progTableOfDB xStar rStar (dbMerge xStar D'_rest (D xStar)) x = rStar :=
      fun _ => by rw [hx, progTableOfDB_self]
    have hinner :
        (∑ D'_rest : DBRest (dom iTarget) m xStar,
          (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
            ∑ D''_rest : DBRest (dom iTarget) m xStar,
              (∏ u, stdDecompMat m (dbMerge xStar D'_rest (D xStar) u.1) (D''_rest u)) *
                ψ (a, b, (s, updRec (progTableOfDB xStar rStar
                  (dbMerge xStar D'_rest (D xStar)) x)), dbMerge xStar D''_rest (D xStar))) =
        decompExceptLift m xStar (decompExceptLift m xStar ψ) (a, b, (s, updRec rStar), D) := by
      simp only [decompExceptLift_apply, dbMerge_self]
      exact Finset.sum_congr rfl fun D'_rest _ => congrArg _ <|
        Finset.sum_congr rfl fun _ _ => by rw [h1 D'_rest]
    exact hinner.trans (congrArg (· (a, b, (s, updRec rStar), D)) (decompExceptLift_apply_self m xStar ψ))
  · rw [ite_eq_right hx]
    let eR := dbRestSplitEquiv hx m
    let r0 : RestExcept2 xStar x m := fun v => D v.1
    rw [← Fintype.sum_equiv eR.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hstep1 : ∀ d' r1,
        (∏ u, stdDecompMat m (D u.1) (eR.symm (d', r1) u)) *
          ∑ D''_rest, (∏ u, stdDecompMat m (dbMerge xStar (eR.symm (d', r1)) (D xStar) u.1) (D''_rest u)) *
            ψ (a, b, (s, updRec (progTableOfDB xStar rStar (dbMerge xStar (eR.symm (d', r1)) (D xStar)) x)),
              dbMerge xStar D''_rest (D xStar)) =
        stdDecompMat m (D x) d' * (∏ v, stdDecompMat m (D v.1) (r1 v)) *
          ∑ d'', stdDecompMat m d' d'' * ∑ r2 : RestExcept2 xStar x m,
            (∏ v, stdDecompMat m (r1 v) (r2 v)) *
              ψ (a, b, (s, updRec (d'.getD (0#m))), dbMerge xStar (eR.symm (d'', r2)) (D xStar)) :=
      fun d' r1 => by
        rw [prod_except_split_rest m hx D d' r1 (D xStar),
          show progTableOfDB xStar rStar (dbMerge xStar (eR.symm (d', r1)) (D xStar)) x =
            d'.getD (0#m) by simp [progTableOfDB, hx, eR, dbRestSplitEquiv],
          ← Fintype.sum_equiv eR.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
        congr 1; refine Finset.sum_congr rfl fun d'' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
        rw [prod_except_split_rest m hx (dbMerge xStar (eR.symm (d', r1)) (D xStar)) d'' r2 (D xStar),
          dbMerge_restSplit_self]
        rw [show (∏ v : {x' : dom iTarget // x' ≠ xStar ∧ x' ≠ x},
            stdDecompMat m (dbMerge xStar (eR.symm (d', r1)) (D xStar) v.1) (r2 v)) =
          ∏ v, stdDecompMat m (r1 v) (r2 v) from
          Finset.prod_congr rfl fun v _ => by
            dsimp only [eR, dbRestSplitEquiv, Equiv.coe_fn_symm_mk]
            rw [dbMerge_ne v.2.1]; simp [v.2.2]]
        ring
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Finset.sum_congr rfl fun r1 _ => hstep1 d' r1]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d'' _ => ?_
    rw [Finset.sum_comm]
    have hr2_eq : ∑ r2 : RestExcept2 xStar x m, ∑ r1 : RestExcept2 xStar x m,
        stdDecompMat m (D x) d' * (∏ v, stdDecompMat m (D v.1) (r1 v)) *
          (stdDecompMat m d' d'' * ((∏ v, stdDecompMat m (r1 v) (r2 v)) *
            ψ (a, b, (s, updRec (d'.getD (0#m))), dbMerge xStar (eR.symm (d'', r2)) (D xStar)))) =
      stdDecompMat m (D x) d' * (stdDecompMat m d' d'' *
        ∑ r2 : RestExcept2 xStar x m,
          (if r0 = r2 then (1 : ℂ) else 0) *
            ψ (a, b, (s, updRec (d'.getD (0#m))), dbMerge xStar (eR.symm (d'', r2)) (D xStar))) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [← prod_stdDecompMat_mul_self_except m r0 r2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hr2_eq, Finset.sum_eq_single r0 (fun _ _ h => by simp [h.symm]) (by simp)]
    simp only [↓reduceIte, one_mul]
    congr 2; exact congrArg ψ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun y => by
      by_cases h1 : y = x
      · subst h1; simp [dbMerge_restSplit_self, eR]
      · dsimp only; rw [Function.update_of_ne h1]
        by_cases h2 : y = xStar <;> [subst h2; skip] <;>
          simp [dbMerge_ne, eR, dbRestSplitEquiv, r0, *]))))

/-- Involutive unitary routing `iTarget` into the front `(dom iTarget × BitVec m)` register. -/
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
  subst hi; exact involUnitary_isUnitaryMC' fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Execute one quantum oracle query step against `oracleOp`. -/
def mixedOracleStep (oracleOp : MLOp) (j : ι) : MLOp :=
  if hj : j = iTarget then
    let rU := liftAdvOp (m := m)
      (routeTargetMixed (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
        (qD := qD) iTarget hi xStar)
    rU.comp (oracleOp.comp rU)
  else liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩))))

/-- Execute block `r` along prefix `n ≤ (A.sched r).length` using `oracleOp` for `iTarget`. -/
def mixedBlockOpAux (oracleOp : MLOp) (r : Fin (qD + 1)) :
    (n : ℕ) → n ≤ (A.sched r).length → MLOp
  | 0, _ => liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary A r ⟨0, Nat.zero_lt_succ _⟩))
  | n + 1, hn =>
      (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary A r ⟨n + 1, Nat.lt_succ_of_le hn⟩))).comp
        ((mixedOracleStep iTarget hi xStar H_rest oracleOp (A.sched r)[n]).comp
          (mixedBlockOpAux oracleOp r n (Nat.le_of_succ_le hn)))

/-- `mixedBlockOpAux` commutes with `decompExceptLift` when `oracleOp` intertwines with `oracleOp'`. -/
theorem decompExceptLift_mixedBlockOpAux (oracleOp oracleOp' : MLOp)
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
      unfold mixedOracleStep; split_ifs
      · simp only [LinearMap.comp_apply, liftAdvOp_comm_decompExceptLift, hint]
      · exact liftAdvOp_comm_decompExceptLift m xStar _ φ
    rw [hstep, decompExceptLift_mixedBlockOpAux oracleOp oracleOp' hint r n (Nat.le_of_succ_le hn) ψ]

/-- `mixedBlockOpAux` preserves `dbEmptyAt xStar` whenever `oracleOp` does. -/
theorem dbEmptyAt_mixedBlockOpAux (oracleOp : MLOp)
    (hemp : ∀ {φ}, dbEmptyAt xStar φ → dbEmptyAt xStar (oracleOp φ)) (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) {ψ},
      dbEmptyAt xStar ψ →
      dbEmptyAt xStar (mixedBlockOpAux A iTarget hi xStar H_rest oracleOp r n hn ψ)
  | 0, _, _, hψ => dbEmptyAt_liftAdvOp xStar _ hψ
  | n + 1, hn, _, hψ => by
    simp only [mixedBlockOpAux, LinearMap.comp_apply]; refine dbEmptyAt_liftAdvOp xStar _ ?_
    have h1 := dbEmptyAt_mixedBlockOpAux oracleOp hemp r n (Nat.le_of_succ_le hn) hψ
    unfold mixedOracleStep; split_ifs
    · exact dbEmptyAt_liftAdvOp xStar _ (hemp (dbEmptyAt_liftAdvOp xStar _ h1))
    · exact dbEmptyAt_liftAdvOp xStar _ h1

/-- Initial tensor-product state `(ancillaEmbed xStar 0#m (mixedPurifiedInit A)) ⊗ |emptyDB⟩`. -/
noncomputable def mixedInitState : MLSt :=
  tensorDB (ancillaEmbed xStar (0#m) (mixedPurifiedInit A)) (QState.basis (emptyDB (dom iTarget) m))

/-- `mixedInitState` satisfies `dbEmptyAt xStar`. -/
theorem dbEmptyAt_mixedInitState :
    dbEmptyAt xStar (mixedInitState (m := m) A iTarget xStar) := fun _ _ _ D hsome => by
  have hdne : D ≠ emptyDB (dom iTarget) m := fun h => by subst h; simp [emptyDB] at hsome
  simp [mixedInitState, tensorDB_apply, QState.basis, EuclideanSpace.single, hdne.symm]

/-- Round-by-round mixed live state recursion using pure `ℕ` recursion. -/
def mixedStateAtAux (oracleOp : MLOp) (recOp : Fin qD → MLOp) (init : MLSt) :
    (r : ℕ) → r ≤ qD → MLSt
  | 0, _ =>
      mixedBlockOpAux A iTarget hi xStar H_rest oracleOp ⟨0, Nat.zero_lt_succ qD⟩
        (A.sched ⟨0, Nat.zero_lt_succ qD⟩).length (le_refl _) init
  | r + 1, hr =>
      mixedBlockOpAux A iTarget hi xStar H_rest oracleOp ⟨r + 1, Nat.lt_succ_of_le hr⟩
        (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length (le_refl _)
        (recOp ⟨r, hr⟩ (mixedStateAtAux oracleOp recOp init r (Nat.le_of_succ_le hr)))

/-- Mixed live compressed execution with `iTarget` compressed and programmed at `(xStar, rStar)`. -/
noncomputable def runMixedLive : MLSt :=
  mixedStateAtAux A iTarget hi xStar H_rest (progCompO m xStar rStar)
    (compRecordMixedRespUnitary A iTarget xStar rStar respOf)
    (mixedInitState A iTarget xStar) qD (le_refl qD)

/-- Standard-basis counterpart `runMixedLiveStd`. -/
noncomputable def runMixedLiveStd : MLSt :=
  mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
    (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
    (decompExceptLift m xStar (mixedInitState A iTarget xStar)) qD (le_refl qD)

/-- `D xStar = none` holds throughout the entire mixed live execution. -/
theorem mixed_live_preserves_empty :
    dbEmptyAt xStar (runMixedLive A iTarget hi xStar rStar H_rest respOf) := by
  have aux : ∀ r (hr : r ≤ qD), dbEmptyAt xStar
      (mixedStateAtAux A iTarget hi xStar H_rest (progCompO m xStar rStar)
        (compRecordMixedRespUnitary A iTarget xStar rStar respOf)
        (mixedInitState A iTarget xStar) r hr) := by
    intro r; induction r with
    | zero =>
      intro _; exact dbEmptyAt_mixedBlockOpAux A iTarget hi xStar H_rest _
        (programmed_compO_preserves_empty m xStar rStar) _ _ _ (dbEmptyAt_mixedInitState A iTarget xStar)
    | succ r ih =>
      intro hr; exact dbEmptyAt_mixedBlockOpAux A iTarget hi xStar H_rest _
        (programmed_compO_preserves_empty m xStar rStar) _ _ _
        (dbEmptyAt_compRecordMixedRespUnitary A iTarget xStar rStar respOf _
          (ih (Nat.le_of_succ_le hr)))
  exact aux qD (le_refl qD)

/-- Exact intertwining of `runMixedLive` with `runMixedLiveStd`. -/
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
      intro hr; dsimp only [mixedStateAtAux]
      rw [decompExceptLift_mixedBlockOpAux A iTarget hi xStar H_rest _ _
          (decompExceptLift_progCompO m xStar rStar),
        decompExceptLift_compRecordMixedRespUnitary, ih (Nat.le_of_succ_le hr)]
  exact aux qD (le_refl qD)

omit [Fintype ι] [(j : ι) → Fintype (dom j)] [Fintype W] [DecidableEq W] [Fintype Q]
  [DecidableEq Q] [Fintype Resp] [DecidableEq Resp] in
private theorem mixedOracleStep_stdOProg_fiber
    (D : DB (dom iTarget) m) (hD : dbEmptyTotalExcept xStar D)
    (j : ι) (rec : Fin qD → Option (Q × Resp))
    (ψ : MLSt)
    (φ : QState (MultiReg dom outBits W))
    (hψ : ∀ a b s, ψ (a, b, (s, rec), D) = if a = xStar ∧ b = 0#m then φ s else 0)
    (a : dom iTarget) (b : BitVec m) (s : MultiReg dom outBits W) :
    mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar) j ψ (a, b, (s, rec), D) =
      if a = xStar ∧ b = 0#m then
        multiXorOracle j (mergeTables iTarget H_rest (fun x => hi.symm ▸ progTableOfDB xStar rStar D x) j) φ s
      else 0 := by
  unfold mixedOracleStep; by_cases hj : j = iTarget
  · subst hj; subst hi
    have hrt : ∀ φ' a' b' reg' w' rec' D',
        liftAdvOp (m := outBits j) (routeTargetMixed (dom := dom) (outBits := outBits) (W := W)
          (Q := Q) (Resp := Resp) (qD := qD) j rfl xStar) φ' (a', b', ((reg', w'), rec'), D') =
        φ' (swapVal xStar (reg' j).1 a', (reg' j).2,
          ((Function.update reg' j ((reg' j).1, b'), w'), rec'), D') := fun _ _ _ _ _ _ _ => rfl
    simp only [↓reduceDIte, LinearMap.comp_apply]; rcases s with ⟨reg, w⟩
    rw [hrt, stdOProg, involUnitary_apply]; dsimp only
    by_cases hanc : a = xStar ∧ b = 0#(outBits j)
    · rcases hanc with ⟨ha0, hb0⟩; rw [ha0, hb0]
      simp only [and_self, ↓reduceIte, swapVal_left, multiXorOracle_apply]
      by_cases hx : (reg j).1 = xStar
      · simp only [hx, ↓reduceIte]; rw [hrt, Function.update_self, Function.update_idem]
        dsimp only; rw [swapVal_left, hψ]; simp only [and_self, ↓reduceIte]
        exact congrArg φ (Prod.ext (funext fun j' => by
          by_cases hj' : j' = j <;> [subst hj'; skip] <;> simp [progTableOfDB, *]) rfl)
      · simp only [hx, ↓reduceIte]; cases hDx : D (reg j).1 with
        | none => have := hD.2 (reg j).1 hx; simp [hDx] at this
        | some _ =>
          rw [hrt, Function.update_self, Function.update_idem]; dsimp only
          rw [swapVal_right, hψ]; simp only [and_self, ↓reduceIte]
          exact congrArg φ (Prod.ext (funext fun j' => by
            by_cases hj' : j' = j <;> [subst hj'; skip] <;> simp [progTableOfDB, *]) rfl)
    · simp only [hanc, ↓reduceIte]
      set a' := swapVal xStar (reg j).1 a
      by_cases hx : a' = xStar
      · simp only [hx, ↓reduceIte]; rw [hrt, Function.update_self, Function.update_idem]
        dsimp only; rw [swapVal_left, hψ]
        have ha : a = (reg j).1 := by
          have := congrArg (swapVal xStar (reg j).1) hx; rwa [swapVal_involutive, swapVal_left] at this
        rw [ite_eq_right fun ⟨h1, h2⟩ => hanc ⟨ha.trans h1, h2⟩]
      · simp only [hx, ↓reduceIte]; cases D a' <;>
          (dsimp only; rw [hrt, Function.update_self, Function.update_idem, swapVal_involutive, hψ];
            simp [hanc])
  · simp only [hj, ↓reduceDIte, liftAdvOp_apply, liftRight2, LinearMap.coe_mk, AddHom.coe_mk,
      liftLeft_apply, mergeTables_ne hj]
    by_cases hanc : a = xStar ∧ b = 0#m
    · rw [ite_eq_left hanc, show (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = φ by
        ext s'; rw [hψ a b s', ite_eq_left hanc]]
    · rw [ite_eq_right hanc, show (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 by
        ext s'; rw [hψ a b s', ite_eq_right hanc]; rfl, map_zero]; rfl

private theorem mixedBlockOpAux_stdOProg_fiber
    (D : DB (dom iTarget) m) (hD : dbEmptyTotalExcept xStar D)
    (r : Fin (qD + 1)) (rec : Fin qD → Option (Q × Resp)) (τ : Transcript Q Resp r.val)
    (hread : readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec = some τ)
    (ψ : MLSt)
    (φ : QState (MultiReg dom outBits W))
    (hψ : ∀ a b s, ψ (a, b, (s, rec), D) = if a = xStar ∧ b = 0#m then φ s else 0) :
    let Hi : dom iTarget → BitVec (outBits iTarget) := fun x => hi.symm ▸ progTableOfDB xStar rStar D x
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) a b s,
      mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n hn ψ
        (a, b, (s, rec), D) =
      if a = xStar ∧ b = 0#m then
        runBlockOpAux (mergeTables iTarget H_rest Hi) (A.sched r) (A.blockUnitaries r τ) n hn φ s
      else 0 := by
  intro Hi n; induction n with
  | zero =>
    intro _ a b s
    simp only [mixedBlockOpAux, runBlockOpAux, liftAdvOp_apply, liftRight2, LinearMap.coe_mk,
      AddHom.coe_mk, mixedCtrlBlockUnitary, ctrlFiberOp_apply, hread]
    by_cases hanc : a = xStar ∧ b = 0#m
    · rw [ite_eq_left hanc, show (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = φ by
        ext s'; rw [hψ a b s', ite_eq_left hanc]]
    · rw [ite_eq_right hanc, show (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 by
        ext s'; rw [hψ a b s', ite_eq_right hanc]; rfl, map_zero]; rfl
  | succ n ih =>
    intro hn a b s
    simp only [mixedBlockOpAux, runBlockOpAux, LinearMap.comp_apply, liftAdvOp_apply, liftRight2,
      LinearMap.coe_mk, AddHom.coe_mk, mixedCtrlBlockUnitary, ctrlFiberOp_apply, hread]
    have hstep := fun a' b' s' => mixedOracleStep_stdOProg_fiber iTarget hi xStar rStar H_rest D hD
      (A.sched r)[n] rec _ _ (ih (Nat.le_of_succ_le hn)) a' b' s'
    by_cases hanc : a = xStar ∧ b = 0#m
    · rw [ite_eq_left hanc, show (WithLp.toLp 2 fun s' => _) = _ by
        ext s'; rw [hstep a b s', ite_eq_left hanc]]
    · rw [ite_eq_right hanc, show (WithLp.toLp 2 fun s' => _) = 0 by
        ext s'; rw [hstep a b s', ite_eq_right hanc]; rfl, map_zero]; rfl

private theorem mixedBlockOpAux_stdOProg_zero_fiber
    (D : DB (dom iTarget) m) (r : Fin (qD + 1)) (rec : Fin qD → Option (Q × Resp))
    (ψ : MLSt)
    (hψ : ∀ a b s, ψ (a, b, (s, rec), D) = 0) :
    ∀ (n : ℕ) (hn : n ≤ (A.sched r).length) a b s,
      mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n hn ψ
        (a, b, (s, rec), D) = 0 := by
  intro n; induction n with
  | zero =>
    intro _ a b s
    simp only [mixedBlockOpAux, liftAdvOp_apply, liftRight2, LinearMap.coe_mk, AddHom.coe_mk,
      mixedCtrlBlockUnitary, ctrlFiberOp_apply]
    rw [show (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 by ext s'; exact hψ a b s',
      map_zero]; rfl
  | succ n ih =>
    intro hn a b s
    simp only [mixedBlockOpAux, LinearMap.comp_apply, liftAdvOp_apply, liftRight2, LinearMap.coe_mk,
      AddHom.coe_mk, mixedCtrlBlockUnitary, ctrlFiberOp_apply]
    have hstep : ∀ a' b' s', mixedOracleStep iTarget hi xStar H_rest (stdOProg m xStar rStar)
        (A.sched r)[n] (mixedBlockOpAux A iTarget hi xStar H_rest (stdOProg m xStar rStar) r n
          (Nat.le_of_succ_le hn) ψ) (a', b', (s', rec), D) = 0 := fun a' b' s' => by
      unfold mixedOracleStep; split_ifs with hj
      · subst hj; subst hi
        simp only [LinearMap.comp_apply, liftAdvOp_apply, stdOProg, involUnitary_apply, routeTargetMixed]
        split_ifs
        · exact ih (Nat.le_of_succ_le hn) _ _ _
        · cases D _ <;> exact ih (Nat.le_of_succ_le hn) _ _ _
      · simp only [liftAdvOp_apply, liftRight2, LinearMap.coe_mk, AddHom.coe_mk, liftLeft_apply]
        rw [show (WithLp.toLp 2 fun s'' => _) = 0 by ext s''; exact ih (Nat.le_of_succ_le hn) a' b' s'',
          map_zero]; rfl
    rw [show (WithLp.toLp 2 fun s' => _) = 0 by ext s'; exact hstep a b s', map_zero]; rfl

private theorem init_decomp_apply (a : dom iTarget) (b : BitVec m) (s : MultiReg dom outBits W)
    (rec : Fin qD → Option (Q × Resp)) (D : DB (dom iTarget) m) :
    decompExceptLift m xStar (mixedInitState A iTarget xStar) (a, b, (s, rec), D) =
      if dbEmptyTotalExcept xStar D then
        ((1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ) *
          (if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0)
      else 0 := by
  rw [decompExceptLift_apply]
  have hfactor : ∀ D'_rest : DBRest (dom iTarget) m xStar,
      mixedInitState A iTarget xStar (a, b, (s, rec), dbMerge xStar D'_rest (D xStar)) =
        (if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0) *
          QState.basis (emptyDB (dom iTarget) m) (dbMerge xStar D'_rest (D xStar)) := fun _ => by
    by_cases h1 : a = xStar ∧ b = 0#m ∧ rec = fun _ => none
    · rcases h1 with ⟨ha, hb, hrec⟩
      simp [mixedInitState, tensorDB_apply, ancillaEmbed, mixedPurifiedInit, ha, hb, hrec]
    · have : ancillaEmbed xStar (0#m) (mixedPurifiedInit A) (a, b, (s, rec)) = 0 := by
        by_cases h2 : a = xStar ∧ b = 0#m
        · simp [ancillaEmbed, mixedPurifiedInit, h2, show rec ≠ fun _ => none from fun h => h1 ⟨h2.1, h2.2, h⟩]
        · simp [ancillaEmbed, h2]
      simp [mixedInitState, tensorDB_apply, this, h1]
  simp_rw [hfactor]
  rw [show (∑ D'_rest : DBRest (dom iTarget) m xStar,
        (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          ((if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0) *
            QState.basis (emptyDB (dom iTarget) m) (dbMerge xStar D'_rest (D xStar)))) =
      (if a = xStar ∧ b = 0#m ∧ rec = fun _ => none then A.initState s else 0) *
        ∑ D'_rest, (∏ u, stdDecompMat m (D u.1) (D'_rest u)) *
          QState.basis (emptyDB (dom iTarget) m) (dbMerge xStar D'_rest (D xStar)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    decompExceptLift_emptyDB_apply]
  split_ifs <;> ring

private theorem mixedStateAtStd_ntot_eq_zero :
    ∀ (r : ℕ) (hr : r ≤ qD) D, ¬ dbEmptyTotalExcept xStar D → ∀ a b s rec,
      mixedStateAtAux A iTarget hi xStar H_rest (stdOProg m xStar rStar)
        (stdRecordMixedRespUnitary A iTarget xStar rStar respOf)
        (decompExceptLift m xStar (mixedInitState A iTarget xStar)) r hr (a, b, (s, rec), D) = 0
  | 0, _, D, hntot, a, b, s, rec =>
    mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D _ rec _
      (fun _ _ _ => by rw [init_decomp_apply, ite_eq_right hntot]) _ _ a b s
  | r + 1, hr, D, hntot, a, b, s, rec => by
    dsimp only [mixedStateAtAux]
    exact mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D
      ⟨r + 1, Nat.lt_succ_of_le hr⟩ rec
      (stdRecordMixedRespUnitary A iTarget xStar rStar respOf ⟨r, hr⟩ _)
      (fun a' b' s' => mixedStateAtStd_ntot_eq_zero r (Nat.le_of_succ_le hr) D hntot a' b' s' _)
      _ _ a b s

private theorem mixedStateAtStd_tot_fiber_eq (D : DB (dom iTarget) m) (hD : dbEmptyTotalExcept xStar D) :
    ∀ (r : ℕ) (hr : r ≤ qD),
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
            (a, b, (s, rec), D) = 0) := by
  intro r; induction r with
  | zero =>
    intro hr; refine ⟨fun qs a b s => ?_, fun rec hnot a b s => ?_⟩
    · have hqs0 : qs = Fin.elim0 := funext fun k => Fin.elim0 k; subst hqs0
      rw [show partialMixedRecord (qD := qD) (realizeTranscript hr
        (fun _ q => respOf q (progTableOfDB xStar rStar D)) Fin.elim0) = fun _ => none from
        funext fun _ => by simp [partialMixedRecord]]
      have hread : readMixedPrefix? (Nat.le_of_lt_succ (Nat.zero_lt_succ qD))
          (fun _ : Fin qD => (none : Option (Q × Resp))) = some Fin.elim0 := by
        simpa [show partialMixedRecord (qD := qD) (Fin.elim0 : Transcript Q Resp 0) = fun _ => none
          from funext fun _ => by simp [partialMixedRecord]] using
          readMixedPrefix_partialMixedRecord (qD := qD) (Nat.zero_le qD) (Fin.elim0 : Transcript Q Resp 0)
      have hf := mixedBlockOpAux_stdOProg_fiber A iTarget hi xStar rStar H_rest D hD
        ⟨0, Nat.zero_lt_succ qD⟩ (fun _ => none) Fin.elim0 hread
        (decompExceptLift m xStar (mixedInitState A iTarget xStar))
        (((1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ) : ℝ) : ℂ) •
          A.initState)
        (fun a' b' _ => by rw [init_decomp_apply, ite_eq_left hD]; by_cases h : a' = xStar ∧ b' = 0#m <;> simp [h])
        _ (le_refl _) a b s
      dsimp only [mixedStateAtAux, branchStateAux, runBlockOp]; rw [hf]
      split_ifs
      · rw [map_smul]; rfl
      · rfl
    · dsimp only [mixedStateAtAux]
      exact mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D _ rec _
        (fun _ _ _ => by rw [init_decomp_apply, ite_eq_left hD]; simp [show rec ≠ fun _ => none from
          fun h => hnot ⟨Fin.elim0, by rw [h]; exact funext fun _ => by simp [partialMixedRecord]⟩]) _ _ a b s
  | succ r ih =>
    intro hr; obtain ⟨ih_eq, ih_zero⟩ := ih (Nat.le_of_succ_le hr)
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
            else 0 := fun a' b' s' => by
        change ψprev (a', b', (s', Function.update rec ⟨r, hr⟩
          (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
            (rec ⟨r, hr⟩))), D) = _
        rw [show rec ⟨r, hr⟩ = some (qs (Fin.last r), respOf (qs (Fin.last r)) H) by
          simp [rec, τ, partialMixedRecord, realizeTranscript, O_dec, Fin.last]]
        by_cases hq : A.queryExtract ⟨r, hr⟩ s' = qs (Fin.last r)
        · rw [hq, swapVal_right, show Function.update rec ⟨r, hr⟩ none =
              partialMixedRecord (realizeTranscript (Nat.le_of_succ_le hr) O_dec (fun k => qs k.castSucc)) from
            funext fun j => by
              by_cases hj : j = ⟨r, hr⟩
              · subst hj; simp [partialMixedRecord]
              · rw [Function.update_of_ne hj]; have hne : j.val ≠ r := fun e => hj (Fin.ext e)
                by_cases hlt : j.val < r <;> simp [rec, τ, partialMixedRecord, realizeTranscript, hlt,
                  show j.val < r + 1 ↔ j.val < r by omega], ih_eq]
          simp [coordProj_apply, hq]
        · have hsw := Equiv.swap_apply_of_ne_of_ne
            (by simp : some (qs (Fin.last r), respOf (qs (Fin.last r)) H) ≠ none)
            (fun h => hq (Prod.mk.inj (Option.some.inj h)).1.symm :
              some (qs (Fin.last r), respOf (qs (Fin.last r)) H) ≠
                some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
          change ψprev (a', b', (s', Function.update rec ⟨r, hr⟩
            (Equiv.swap none (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
              (some (qs (Fin.last r), respOf (qs (Fin.last r)) H)))), D) = _
          rw [hsw]; have hz : ψprev (a', b', (s', Function.update rec ⟨r, hr⟩
              (some (qs (Fin.last r), respOf (qs (Fin.last r)) H))), D) = 0 := by
            refine ih_zero _ ?_ a' b' s'
            rintro ⟨_, hEq⟩; have h := congrFun hEq ⟨r, hr⟩; simp [partialMixedRecord] at h
          rw [hz]; simp [coordProj_apply, hq]
      have hf := mixedBlockOpAux_stdOProg_fiber A iTarget hi xStar rStar H_rest D hD
        ⟨r + 1, Nat.lt_succ_of_le hr⟩ rec τ (readMixedPrefix_partialMixedRecord hr τ)
        (stdRecordMixedRespUnitary A iTarget xStar rStar respOf ⟨r, hr⟩ ψprev)
        (c • coordProj {s'' | A.queryExtract ⟨r, hr⟩ s'' = qs (Fin.last r)}
          (branchStateAux A (mergeTables iTarget H_rest Hi) O_dec r (Nat.le_of_succ_le hr)
            (fun k => qs k.castSucc)))
        (fun a' b' s' => by rw [hrec_upd]; split_ifs <;> rfl) _ (le_refl _) a b s
      dsimp only [mixedStateAtAux, branchStateAux, runBlockOp]; rw [hf]
      split_ifs
      · rw [map_smul]; rfl
      · rfl
    · dsimp only [mixedStateAtAux]
      exact mixedBlockOpAux_stdOProg_zero_fiber A iTarget hi xStar rStar H_rest D
        ⟨r + 1, Nat.lt_succ_of_le hr⟩ rec _
        (fun a' b' s' => by
          change ψprev (a', b', (s', Function.update rec ⟨r, hr⟩
            (swapVal none (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
              (rec ⟨r, hr⟩))), D) = 0
          refine ih_zero _ (fun ⟨qsPrev, hprev⟩ => ?_) a' b' s'
          have hslot : swapVal none
              (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))
              (rec ⟨r, hr⟩) = none := by
            simpa [Function.update_self, partialMixedRecord] using congrFun hprev ⟨r, hr⟩
          have hrec_r : rec ⟨r, hr⟩ =
              some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H) := by
            have := congrArg (swapVal none
              (some (A.queryExtract ⟨r, hr⟩ s', respOf (A.queryExtract ⟨r, hr⟩ s') H))) hslot
            rwa [swapVal_involutive, swapVal_left] at this
          exact hnot ⟨snocFin qsPrev (A.queryExtract ⟨r, hr⟩ s'), funext fun j => by
            by_cases hj : j = ⟨r, hr⟩
            · subst hj; simp [partialMixedRecord, realizeTranscript, snocFin, hrec_r]
            · have h1 := congrFun hprev j; rw [Function.update_of_ne hj] at h1
              have hne : j.val ≠ r := fun e => hj (Fin.ext e)
              rw [h1]; by_cases hlt : j.val < r <;> simp [partialMixedRecord, realizeTranscript,
                snocFin, hlt, show j.val < r + 1 ↔ j.val < r by omega, O_dec]⟩) _ _ a b s

/-- Exact conditioned equivalence between `runMixedLive` and uniform `H_FO` conditioned on `H_FO xStar = rStar`. -/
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
  have houter : ∀ F : MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q)
      (Resp := Resp) (qD := qD) (m := m) iTarget → ℝ,
      ∑ t, F t = ∑ D, ∑ a, ∑ b, ∑ rec, ∑ s, F (a, b, (s, rec), D) := fun F => by
    let e : MixedLiveBasis (dom := dom) (outBits := outBits) (W := W) (Q := Q) (Resp := Resp)
        (qD := qD) (m := m) iTarget ≃
      DB (dom iTarget) m × dom iTarget × BitVec m × (Fin qD → Option (Q × Resp)) ×
        MultiReg dom outBits W :=
      ⟨fun ⟨a, b, (s, rec), D⟩ => (D, a, b, rec, s),
       fun ⟨D, a, b, rec, s⟩ => (a, b, (s, rec), D),
       fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun p => F (p.2.1, p.2.2.1, (p.2.2.2.2, p.2.2.2.1), p.1))
      fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl]; simp_rw [Fintype.sum_prod_type]
  rw [houter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (dbEmptyTotalExcept xStar)]
  have hfilt0 : ∑ D ∈ Finset.univ.filter (fun D => ¬ dbEmptyTotalExcept xStar D),
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [liftAdvOp_apply, show (WithLp.toLp 2 fun t : dom iTarget × BitVec m ×
            MixedLivePurifiedReg dom outBits W Q Resp qD => ψstd (t.1, t.2.1, t.2.2, D)) = 0 by
          ext ⟨_, _, ⟨_, _⟩⟩
          exact mixedStateAtStd_ntot_eq_zero A iTarget hi xStar rStar H_rest respOf qD (le_refl qD)
            D (Finset.mem_filter.mp hD).2 _ _ _ _, map_zero]; simp
  rw [hfilt0, add_zero, show (∑ D ∈ Finset.univ.filter (dbEmptyTotalExcept xStar),
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2) =
    ∑ H : {H : dom iTarget → BitVec m // H xStar = rStar},
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), progDbOfTable xStar H.1)‖ ^ 2 from
    (Finset.sum_bij (fun (H : {H : dom iTarget → BitVec m // H xStar = rStar}) _ =>
        progDbOfTable xStar H.1)
      (fun H _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, dbEmptyTotalExcept_progDbOfTable xStar H.1⟩)
      (fun H₁ _ H₂ _ hEq => Subtype.ext <| funext fun x => by
        by_cases hx : x = xStar <;> [subst hx; skip]
        · exact H₁.2.trans H₂.2.symm
        · simpa [progDbOfTable, hx] using congrFun hEq x)
      (fun D hD => by
        have hDt := (Finset.mem_filter.mp hD).2
        refine ⟨⟨progTableOfDB xStar rStar D, progTableOfDB_self xStar rStar D⟩, Finset.mem_univ _,
          funext fun x => ?_⟩
        by_cases hx : x = xStar <;> [subst hx; skip]
        · simp [progDbOfTable, hDt.1]
        · simp only [progDbOfTable, progTableOfDB, hx, ↓reduceIte]
          cases hDx : D x with | none => have := hDt.2 x hx; simp [hDx] at this | some _ => rfl)
      fun _ _ => rfl).symm]
  have hterm : ∀ H : {H : dom iTarget → BitVec m // H xStar = rStar},
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), progDbOfTable xStar H.1)‖ ^ 2 =
        interactiveProb A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x))
          (fun _ q => respOf q H.1) /
          (Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} : ℝ) := by
    intro H; set D := progDbOfTable xStar H.1
    have htable : progTableOfDB xStar rStar D = H.1 := by
      rw [progTableOfDB_progDbOfTable]
      exact funext fun x => by by_cases hx : x = xStar <;> [subst hx; skip] <;> simp [H.2, *]
    obtain ⟨h_eq, h_zero⟩ := mixedStateAtStd_tot_fiber_eq A iTarget hi xStar rStar H_rest respOf
      D (dbEmptyTotalExcept_progDbOfTable xStar H.1) qD (le_refl qD)
    simp only [htable] at h_eq h_zero
    set O_dec : Fin qD → Q → Resp := fun _ q => respOf q H.1
    set c : ℝ := 1 / Real.sqrt (Fintype.card ({x' : dom iTarget // x' ≠ xStar} → BitVec m) : ℝ)
    have hz_bad : ∀ a b, (a ≠ xStar ∨ b ≠ 0#m) →
        ∑ rec, ∑ s, ‖liftAdvOp P ψstd (a, b, (s, rec), D)‖ ^ 2 = 0 := fun a b hbad =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [liftAdvOp_apply]
        have hv : (WithLp.toLp 2 fun p => ψstd (a, b, p, D)) = 0 := by
          ext ⟨s', rec'⟩; change ψstd (a, b, (s', rec'), D) = 0
          by_cases hrec : ∃ qs : Fin qD → Q, rec' = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)
          · rcases hrec with ⟨qs, rfl⟩
            change (mixedStateAtAux _ _ _ _ _ _ _ _ qD _ (a, b, _, D)) = 0
            rw [h_eq qs a b s', ite_eq_right fun h => hbad.elim (· h.1) (· h.2)]
          · exact h_zero rec' hrec a b s'
        change ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p => ψstd (a, b, p, D)) _‖ ^ 2 = 0
        rw [hv, map_zero]; simp
    have hrest0 : ∑ rec ∈ Finset.univ.filter (fun rec =>
        ¬ ∃ qs : Fin qD → Q, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
        ∑ s, ‖liftAdvOp P ψstd (xStar, 0#m, (s, rec), D)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => by
        rw [liftAdvOp_apply]; change ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p =>
          ψstd (xStar, 0#m, p, D)) (s, rec)‖ ^ 2 = 0
        have hv : (WithLp.toLp 2 fun s' => ψstd (xStar, 0#m, (s', rec), D)) = 0 := by
          ext s'; exact h_zero rec (Finset.mem_filter.mp hrec).2 xStar (0#m) s'
        simp [mixedPurifiedOutProj, ctrlFiberOp_apply, hv]
    rw [Finset.sum_eq_single xStar (fun a _ ha => Finset.sum_eq_zero fun b _ => hz_bad a b (Or.inl ha)) (by simp),
      Finset.sum_eq_single (0#m) (fun b _ hb => hz_bad xStar b (Or.inr hb)) (by simp),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun rec => ∃ qs : Fin qD → Q, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
      hrest0, add_zero]
    have hsum_qs : ∑ rec ∈ Finset.univ.filter (fun rec =>
        ∃ qs : Fin qD → Q, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
        ∑ s, ‖liftAdvOp P ψstd (xStar, 0#m, (s, rec), D)‖ ^ 2 =
      ∑ qs : Fin qD → Q, c ^ 2 * measProb (A.outProj (realizeTranscript (le_refl qD) O_dec qs))
        (runInteractiveQAlg A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x)) O_dec qs) := by
      symm; refine Finset.sum_bij (fun qs _ => partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))
        (fun qs _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, qs, rfl⟩)
        (fun _ _ _ _ heq => funext fun k =>
          (by simpa [partialMixedRecord, realizeTranscript, k.isLt] using congrFun heq k : _ ∧ _).1)
        (fun _ hrec => by rcases (Finset.mem_filter.mp hrec).2 with ⟨qs, rfl⟩; exact ⟨qs, Finset.mem_univ _, rfl⟩)
        fun qs _ => ?_
      dsimp only [measProb, runInteractiveQAlg]; rw [QState.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [liftAdvOp_apply]
      have hv : (WithLp.toLp 2 fun s' => ψstd (xStar, 0#m, (s',
          partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)), D)) =
        (c : ℂ) • branchStateAux A (mergeTables iTarget H_rest (fun x => hi.symm ▸ H.1 x))
          O_dec qD (le_refl qD) qs := by
        ext s'; change (mixedStateAtAux _ _ _ _ _ _ _ _ qD _ (xStar, 0#m, _, D)) = _
        have h := h_eq qs xStar (0#m) s'; simp only [and_self, ↓reduceIte] at h; exact h
      change _ = ‖mixedPurifiedOutProj A (WithLp.toLp 2 fun p => ψstd (xStar, 0#m, p, D))
        (s, partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))‖ ^ 2
      have hpr := readMixedPrefix_partialMixedRecord (qD := qD) (le_refl qD)
        (realizeTranscript (le_refl qD) O_dec qs)
      simp only [mixedPurifiedOutProj, ctrlFiberOp_apply, hpr, hv, map_smul, PiLp.smul_apply,
        smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < c)]
    rw [hsum_qs, ← Finset.mul_sum, show c ^ 2 = (Fintype.card {H : dom iTarget → BitVec m // H xStar = rStar} : ℝ)⁻¹ by
      dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity), hcard_eq, one_div],
      inv_mul_eq_div]; rfl
  simp_rw [hterm, ← Finset.sum_div]

/-- Mixed live equivalence (unconditioned average form). -/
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

/-- Fixed tables for all six classical oracles in Honest Game 1. -/
def honestOtherTables :
    OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO :=
  dropOracle (smp.honestGame1Tables cfg hCt hPk (fun _ => 0#m)) .H_FO

/-- Honest mixed live execution with compressed programmed `H_FO` and live `honestDecapOracle`. -/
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

/-- Tracing out `D_FO` in `runHonestMixedLive` equals averaging `interactiveProb` over all `hFO`. -/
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
  rw [runHonestMixedLive, mixed_live_equiv_uniform]
  have htbl_eq : ∀ hFO, smp.honestGame1Tables cfg hCt hPk
      (programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO) =
      smp.honestGame1Tables cfg hCt hPk hFO := fun _ =>
    funext fun i => by cases i <;> simp [HonestSample.honestGame1Tables, HonestSample.programHFO]
  refine congrArg (· / (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ))
    (Finset.sum_congr rfl fun hFO _ => ?_)
  rw [show mergeTables .H_FO (honestOtherTables cfg smp hCt hPk)
        (fun x => programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO x) =
      smp.honestGame1Tables cfg hCt hPk hFO from
      funext fun i => by cases i <;> simp [mergeTables, honestOtherTables, dropOracle,
        HonestSample.honestGame1Tables, HonestSample.programHFO],
    show (fun (_ : Fin qD) q => honestDecapOracle cfg smp b hCt hPk
        (programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO) q) =
      (fun _ => honestDecapOracle cfg smp b hCt hPk hFO) from funext fun _ => funext fun q => by
        change decapU12Oracle _ _ _ _ _ (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk
          (programAt (smp.challengeFoKey cfg hPk) smp.rStarBits hFO))) q = _
        rw [htbl_eq hFO]; rfl]

/-- Outer `(hCt, hPk)` average of `runHonestMixedLive` equals `probHonestGame1` exactly. -/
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
