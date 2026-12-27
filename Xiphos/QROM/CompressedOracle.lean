module

public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.Oracle
public import Xiphos.QROM.WalshHadamard
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zhandry Compressed Random Oracle and Online Extraction

Formalizes Zhandry's compressed random oracle
(Zhandry, <a href="https://eprint.iacr.org/2018/276">How to Record Quantum Queries, and
Applications to Quantum Indifferentiability</a>), the database commutator framework of
(Chung–Fehr–Huang–Liao, <a href="https://eprint.iacr.org/2020/1305">On the Compressed-Oracle
Technique, and Post-Quantum Security of Proofs of Sequential Work</a>), and the straight-line
online-extraction disturbance bound of (Don–Fehr–Majenz–Schaffner,
<a href="https://eprint.iacr.org/2021/280">Online-Extractability in the Quantum Random-Oracle
Model</a>) over finite-dimensional complex Hilbert spaces `QState`.

## What is here

* `DB`, `emptyDB`, `dbSize`, and `dbSplitEquiv` model partial databases `X → Option (BitVec m)`.
* `stdDecompLocal` and `compOLocal` define the single-coordinate decompression involution and
  local compressed oracle, with Fourier-basis block diagonalization via `wht m`.
* `compO`, `stdO`, and `decompAllLift` lift to `X × BitVec m × Z × DB X m`, proving unitarity,
  exact intertwining `decompAllLift_compO`, and database-size growth by at most `1` per query.
* `commutator_extract_error_bound` bounds `‖[dbRelProj R, compO m]‖ ≤ 2 * √2 * √(Γ_R / 2 ^ m)`.
* `compressed_oracle_equiv_uniform` proves exact equivalence with a uniform random oracle.
* `compressed_db_size_le_queries`, `dbRel_hit_prob_le`, `qrom_collision_prob_le` (`8 * q^3 / 2^m`),
  and `online_extract_error_bound` (`8 * q₂ * √(Γ_R / 2 ^ m)`).
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Compressed databases and coordinate splitting -/

/-- A partial random-oracle database mapping `x : X` to `none` (unqueried) or `some y`. -/
abbrev DB (X : Type*) (m : ℕ) := X → Option (BitVec m)

/-- The empty compressed database with every input unqueried (`none`). -/
def emptyDB (X : Type*) (m : ℕ) : DB X m := fun _ => none

/-- The number of populated (`some`) entries in `D`. -/
def dbSize {X : Type*} [Fintype X] {m : ℕ} (D : DB X m) : ℕ :=
  (Finset.univ.filter fun x => (D x).isSome).card

/-- The empty database has size `0`. -/
@[simp] theorem dbSize_emptyDB (X : Type*) [Fintype X] (m : ℕ) :
    dbSize (emptyDB X m) = 0 := by simp [dbSize, emptyDB]

/-- Updating one coordinate increases `dbSize` by at most `1`. -/
theorem dbSize_update_le {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (D : DB X m) (x : X) (d : Option (BitVec m)) :
    dbSize (Function.update D x d) ≤ dbSize D + 1 := by
  unfold dbSize
  have hsub : (Finset.univ.filter fun x' => (Function.update D x d x').isSome) ⊆
      insert x (Finset.univ.filter fun x' => (D x').isSome) := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    by_cases h : x' = x
    · subst h; exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne h] at hx'
      exact Finset.mem_insert_of_mem (by simp [hx'])
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Restriction of a database to all coordinates other than `x`. -/
abbrev DBRest (X : Type*) (m : ℕ) (x : X) := {x' : X // x' ≠ x} → Option (BitVec m)

/-- Merge `D_rest` with entry `d` at coordinate `x`. -/
def dbMerge {X : Type*} [DecidableEq X] {m : ℕ} (x : X)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) : DB X m :=
  fun x' => if h : x' = x then d else D_rest ⟨x', h⟩

/-- Evaluating `dbMerge x D_rest d` at `x`. -/
@[simp] theorem dbMerge_self {X : Type*} [DecidableEq X] {m : ℕ} (x : X)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) : dbMerge x D_rest d x = d := by
  simp [dbMerge]

/-- Evaluating `dbMerge x D_rest d` at `x' ≠ x`. -/
@[simp] theorem dbMerge_ne {X : Type*} [DecidableEq X] {m : ℕ} {x x' : X} (h : x' ≠ x)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    dbMerge x D_rest d x' = D_rest ⟨x', h⟩ := by simp [dbMerge, h]

/-- Updating `dbMerge x D_rest d` at `x` replaces `d`. -/
@[simp] theorem update_dbMerge {X : Type*} [DecidableEq X] {m : ℕ} (x : X)
    (D_rest : DBRest X m x) (d d' : Option (BitVec m)) :
    Function.update (dbMerge x D_rest d) x d' = dbMerge x D_rest d' := by
  funext x'; by_cases h : x' = x <;> simp [h]

/-- Bijection splitting `DB X m` into `DBRest X m x × Option (BitVec m)`. -/
def dbSplitEquiv {X : Type*} [DecidableEq X] (m : ℕ) (x : X) :
    DB X m ≃ DBRest X m x × Option (BitVec m) where
  toFun D := (fun ⟨x', _⟩ => D x', D x)
  invFun p := dbMerge x p.1 p.2
  left_inv D := by funext x'; by_cases h : x' = x <;> simp [h]
  right_inv p := by
    rcases p with ⟨D_rest, d⟩
    exact Prod.ext (funext fun u => by simp [dbMerge_ne u.2]) (by simp)

/-- Number of populated entries in `D_rest`. -/
def dbRestSize {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {x : X}
    (D_rest : DBRest X m x) : ℕ :=
  (Finset.univ.filter fun u : {x' : X // x' ≠ x} => (D_rest u).isSome).card

/-- `dbRestSize D_rest ≤ dbSize (dbMerge x D_rest d)`. -/
theorem dbRestSize_le_dbSize_merge {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (x : X) (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    dbRestSize D_rest ≤ dbSize (dbMerge x D_rest d) := by
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro u hu
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  simpa [dbMerge_ne u.property] using hu

/-! ## Private algebraic and reindexing helpers -/

private theorem inv_sqrt_two_pow_mul_self (m : ℕ) :
    (1 / Real.sqrt (2 ^ m : ℝ)) * (1 / Real.sqrt (2 ^ m : ℝ)) = 1 / (2 ^ m : ℝ) := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]

private theorem inv_sqrt_two_pow_mul_self_complex (m : ℕ) :
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) =
      ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, inv_sqrt_two_pow_mul_self]

private theorem sum_db_split {X α : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid α]
    (m : ℕ) (x : X) (F : DB X m → α) :
    ∑ D : DB X m, F D =
      ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m), F (dbMerge x D_rest d) := by
  calc ∑ D : DB X m, F D
      = ∑ p : DBRest X m x × Option (BitVec m), F (dbMerge x p.1 p.2) :=
        (Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_db_fiber {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [AddCommMonoid α] {m : ℕ} (F : X × BitVec m × Z × DB X m → α) :
    ∑ t : X × BitVec m × Z × DB X m, F t =
      ∑ x : X, ∑ z : Z, ∑ D_rest : DBRest X m x,
        ∑ p : BitVec m × Option (BitVec m), F (x, p.1, z, dbMerge x D_rest p.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [sum_db_split m x]
  rw [Finset.sum_comm]

private theorem sum_prod_db_outer {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [AddCommMonoid α] {m : ℕ} (F : X × BitVec m × Z × DB X m → α) :
    ∑ t : X × BitVec m × Z × DB X m, F t =
      ∑ D : DB X m, ∑ s : X × BitVec m × Z, F (s.1, s.2.1, s.2.2, D) := by
  let e : (X × BitVec m × Z × DB X m) ≃ DB X m × (X × BitVec m × Z) :=
    ⟨fun t => (t.2.2.2, (t.1, t.2.1, t.2.2.1)),
     fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1),
     fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  calc ∑ t : X × BitVec m × Z × DB X m, F t
      = ∑ p : DB X m × (X × BitVec m × Z), F (p.2.1, p.2.2.1, p.2.2.2, p.1) :=
        Fintype.sum_equiv e _ _ (fun ⟨_, _, _, _⟩ => rfl)
    _ = ∑ D : DB X m, ∑ s : X × BitVec m × Z, F (s.1, s.2.1, s.2.2, D) :=
        Fintype.sum_prod_type _

private theorem matrixOp_selfAdjoint {α : Type*} [Fintype α] (M : α → α → ℂ)
    (T : QState α →ₗ[ℂ] QState α) (hT : ∀ ψ i, T ψ i = ∑ j, M i j * ψ j)
    (hsymm : ∀ i j, M i j = M j i) (hreal : ∀ i j, starRingEnd ℂ (M i j) = M i j)
    (ψ φ : QState α) : ⟪T ψ, φ⟫_ℂ = ⟪ψ, T φ⟫_ℂ := by
  simp only [QState.inner_eq_sum, hT, map_sum, map_mul, hreal]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsymm i j]; ring

private theorem matrixOp_apply_self {α : Type*} [Fintype α] [DecidableEq α] (M : α → α → ℂ)
    (T : QState α →ₗ[ℂ] QState α) (hT : ∀ ψ i, T ψ i = ∑ j, M i j * ψ j)
    (hmul : ∀ i k, ∑ j, M i j * M j k = if i = k then 1 else 0)
    (ψ : QState α) : T (T ψ) = ψ := by
  ext i
  simp only [hT]
  calc ∑ j, M i j * ∑ k, M j k * ψ k
      = ∑ k, (∑ j, M i j * M j k) * ψ k := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k, (if i = k then (1 : ℂ) else 0) * ψ k := by simp_rw [hmul]
    _ = ψ i := by rw [Finset.sum_eq_single i (fun k _ h => by simp [h.symm]) (by simp)]; simp

/-! ## Local decompression operator `stdDecompLocal` -/

/-- Matrix entry of the single-coordinate decompression involution swapping `|none⟩` with `|0̂⟩`. -/
noncomputable def stdDecompMat (m : ℕ) : Option (BitVec m) → Option (BitVec m) → ℂ
  | none, none => 0
  | none, some _ => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)
  | some _, none => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)
  | some y, some y' => (if y = y' then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)

/-- `stdDecompMat` is symmetric. -/
theorem stdDecompMat_symm (m : ℕ) (d₁ d₂ : Option (BitVec m)) :
    stdDecompMat m d₁ d₂ = stdDecompMat m d₂ d₁ := by
  cases d₁ <;> cases d₂ <;> simp [stdDecompMat, eq_comm]

/-- Every entry of `stdDecompMat` is real. -/
theorem star_stdDecompMat (m : ℕ) (d₁ d₂ : Option (BitVec m)) :
    starRingEnd ℂ (stdDecompMat m d₁ d₂) = stdDecompMat m d₁ d₂ := by
  cases d₁ <;> cases d₂ <;> simp [stdDecompMat, map_ofNat]

/-- `stdDecompMat m` squares to the Kronecker delta. -/
theorem stdDecompMat_mul_self (m : ℕ) (d₁ d₂ : Option (BitVec m)) :
    ∑ d : Option (BitVec m), stdDecompMat m d₁ d * stdDecompMat m d d₂ =
      if d₁ = d₂ then (1 : ℂ) else 0 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hNinv : (2 : ℂ) ^ m * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) = 1 := by
    have h1 : (2 ^ m : ℝ) * (1 / (2 ^ m : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hpos)
    have h2 : ((2 ^ m : ℝ) : ℂ) * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, h1, Complex.ofReal_one]
    simp [Complex.ofReal_pow] at h2 ⊢
  have hsqC := inv_sqrt_two_pow_mul_self_complex m
  have hsum_const : ∑ _y : BitVec m, ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, hNinv]
  rw [Fintype.sum_option]
  cases d₁ with
  | none =>
    cases d₂ with
    | none =>
      simp only [stdDecompMat, mul_zero, zero_add, ↓reduceIte, hsqC, hsum_const]
    | some y₂ =>
      simp only [stdDecompMat, zero_mul, zero_add, reduceCtorEq, ↓reduceIte]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_const]
      simp
  | some y₁ =>
    cases d₂ with
    | none =>
      simp only [stdDecompMat, mul_zero, zero_add, reduceCtorEq, ↓reduceIte]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_const]
      simp
    | some y₂ =>
      simp only [stdDecompMat, Option.some.injEq, hsqC]
      have hexp : ∀ y : BitVec m,
          ((if y₁ = y then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
            ((if y = y₂ then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) =
          (if y₁ = y then (if y = y₂ then (1 : ℂ) else 0) else 0)
            - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (if y₁ = y then 1 else 0)
            - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (if y = y₂ then 1 else 0)
            + ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
        intro y; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_const]
      have hs1 : (∑ y : BitVec m, if y₁ = y then (if y = y₂ then (1 : ℂ) else 0) else 0) =
          if y₁ = y₂ then 1 else 0 := by simp
      rw [hs1]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
      ring

/-- Single-coordinate compressed-oracle decompression operator on `QState (Option (BitVec m))`. -/
noncomputable def stdDecompLocal (m : ℕ) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun d => ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ d'
  map_add' ψ φ := by ext d; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext d; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d' _ => by ring

/-- Coordinate formula for `stdDecompLocal m`. -/
theorem stdDecompLocal_apply (m : ℕ) (ψ : QState (Option (BitVec m))) (d : Option (BitVec m)) :
    stdDecompLocal m ψ d = ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ d' := rfl

/-- Explicit `none` coordinate of `stdDecompLocal m ψ`. -/
theorem stdDecompLocal_apply_none (m : ℕ) (ψ : QState (Option (BitVec m))) :
    stdDecompLocal m ψ none =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ y : BitVec m, ψ (some y) := by
  rw [stdDecompLocal_apply, Fintype.sum_option, Finset.mul_sum]; simp [stdDecompMat]

/-- Explicit `some y` coordinate of `stdDecompLocal m ψ`. -/
theorem stdDecompLocal_apply_some (m : ℕ) (ψ : QState (Option (BitVec m))) (y : BitVec m) :
    stdDecompLocal m ψ (some y) =
      ψ (some y) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, ψ (some y')) +
        ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ψ none := by
  rw [stdDecompLocal_apply, Fintype.sum_option]
  simp only [stdDecompMat, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdelta : ∑ y' : BitVec m, (if y = y' then (1 : ℂ) else 0) * ψ (some y') = ψ (some y) := by
    rw [Finset.sum_eq_single y (fun y' _ h => by simp [h.symm]) (by simp)]; simp
  rw [hdelta]; ring

/-- `stdDecompLocal m` is self-adjoint. -/
theorem stdDecompLocal_selfAdjoint (m : ℕ) (ψ φ : QState (Option (BitVec m))) :
    ⟪stdDecompLocal m ψ, φ⟫_ℂ = ⟪ψ, stdDecompLocal m φ⟫_ℂ :=
  matrixOp_selfAdjoint (stdDecompMat m) (stdDecompLocal m) (stdDecompLocal_apply m)
    (stdDecompMat_symm m) (star_stdDecompMat m) ψ φ

/-- Applying `stdDecompLocal m` twice recovers `ψ`. -/
theorem stdDecompLocal_apply_self (m : ℕ) (ψ : QState (Option (BitVec m))) :
    stdDecompLocal m (stdDecompLocal m ψ) = ψ :=
  matrixOp_apply_self (stdDecompMat m) (stdDecompLocal m) (stdDecompLocal_apply m)
    (stdDecompMat_mul_self m) ψ

/-- `stdDecompLocal m` is involutive. -/
theorem stdDecompLocal_involutive (m : ℕ) :
    (stdDecompLocal m).comp (stdDecompLocal m) = LinearMap.id := by
  ext ψ d; exact congrArg (· d) (stdDecompLocal_apply_self m ψ)

/-- `stdDecompLocal m` is unitary. -/
theorem stdDecompLocal_isUnitary (m : ℕ) : IsUnitary (stdDecompLocal m) := fun ψ φ => by
  rw [stdDecompLocal_selfAdjoint, stdDecompLocal_apply_self]

/-! ## Local compressed oracle `compOLocal` and its Fourier diagonalization -/

/-- Local XOR operator on `BitVec m × Option (BitVec m)`: `y ↦ y ^^^ v` on `some v`, identity on
`none`. -/
def xorLocal (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p =>
    match p.2 with
    | none => ψ (p.1, none)
    | some v => ψ (p.1 ^^^ v, some v)
  map_add' ψ φ := by ext ⟨y, d⟩; cases d <;> rfl
  map_smul' c ψ := by ext ⟨y, d⟩; cases d <;> rfl

/-- `xorLocal m` on `none`. -/
@[simp] theorem xorLocal_apply_none (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y : BitVec m) : xorLocal m ψ (y, none) = ψ (y, none) := rfl

/-- `xorLocal m` on `some v`. -/
@[simp] theorem xorLocal_apply_some (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y v : BitVec m) : xorLocal m ψ (y, some v) = ψ (y ^^^ v, some v) := rfl

/-- `xorLocal m` is self-inverse. -/
theorem xorLocal_apply_self (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    xorLocal m (xorLocal m ψ) = ψ := by
  ext ⟨y, d⟩; cases d with | none => rfl | some v => simp [BitVec.xor_assoc]

/-- `xorLocal m` is involutive. -/
theorem xorLocal_involutive (m : ℕ) : (xorLocal m).comp (xorLocal m) = LinearMap.id := by
  ext ψ p; exact congrArg (· p) (xorLocal_apply_self m ψ)

/-- `xorLocal m` is unitary. -/
theorem xorLocal_isUnitary (m : ℕ) : IsUnitary (xorLocal m) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  cases d with
  | none => rfl
  | some v => exact Fintype.sum_equiv (bitVecXorEquiv v) _ _ fun _ => rfl

/-- Lift `stdDecompLocal m` to the second coordinate of `BitVec m × Option (BitVec m)`. -/
noncomputable def decompLocalPair (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p =>
    ∑ d' : Option (BitVec m), stdDecompMat m p.2 d' * ψ (p.1, d')
  map_add' ψ φ := by ext ⟨y, d⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨y, d⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d' _ => by ring

/-- Coordinate formula for `decompLocalPair m`. -/
theorem decompLocalPair_apply (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y : BitVec m) (d : Option (BitVec m)) :
    decompLocalPair m ψ (y, d) =
      ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (y, d') := rfl

/-- `decompLocalPair m` acts fiberwise as `stdDecompLocal m`. -/
theorem decompLocalPair_eq_fiber (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y : BitVec m) (d : Option (BitVec m)) :
    decompLocalPair m ψ (y, d) =
      stdDecompLocal m (WithLp.toLp 2 fun d' => ψ (y, d')) d := rfl

/-- `decompLocalPair m` is involutive. -/
theorem decompLocalPair_apply_self (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    decompLocalPair m (decompLocalPair m ψ) = ψ := by
  ext ⟨y, d⟩
  simpa [decompLocalPair_apply, stdDecompLocal_apply] using
    congrArg (· d) (stdDecompLocal_apply_self m (WithLp.toLp 2 fun d' => ψ (y, d')))

/-- `decompLocalPair m` is unitary. -/
theorem decompLocalPair_isUnitary (m : ℕ) : IsUnitary (decompLocalPair m) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simpa [QState.inner_eq_sum, decompLocalPair_apply, stdDecompLocal_apply] using
    stdDecompLocal_isUnitary m (WithLp.toLp 2 fun d => ψ (y, d))
      (WithLp.toLp 2 fun d => φ (y, d))

/-- Local compressed-oracle operator `(I ⊗ stdDecompLocal) ∘ xorLocal ∘ (I ⊗ stdDecompLocal)`. -/
noncomputable def compOLocal (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) :=
  (decompLocalPair m).comp ((xorLocal m).comp (decompLocalPair m))

/-- `compOLocal m` is unitary. -/
theorem compOLocal_isUnitary (m : ℕ) : IsUnitary (compOLocal m) :=
  (decompLocalPair_isUnitary m).comp ((xorLocal_isUnitary m).comp (decompLocalPair_isUnitary m))

/-- `compOLocal m` is involutive. -/
theorem compOLocal_involutive (m : ℕ) : (compOLocal m).comp (compOLocal m) = LinearMap.id := by
  ext ψ p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, compOLocal,
    decompLocalPair_apply_self, xorLocal_apply_self]

/-- Lift `wht m` to the first coordinate of `BitVec m × Option (BitVec m)`. -/
noncomputable def whtPair (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p => wht m (WithLp.toLp 2 fun b => ψ (b, p.2)) p.1
  map_add' ψ φ := by
    ext ⟨u, d⟩
    exact congrArg (· u) (map_add (wht m) (WithLp.toLp 2 fun b => ψ (b, d))
      (WithLp.toLp 2 fun b => φ (b, d)))
  map_smul' c ψ := by
    ext ⟨u, d⟩
    exact congrArg (· u) (map_smul (wht m) c (WithLp.toLp 2 fun b => ψ (b, d)))

/-- Coordinate formula for `whtPair m`. -/
theorem whtPair_apply (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (u : BitVec m) (d : Option (BitVec m)) :
    whtPair m ψ (u, d) =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign u b : ℂ) * ψ (b, d) := rfl

/-- `whtPair m` is involutive. -/
theorem whtPair_apply_self (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    whtPair m (whtPair m ψ) = ψ := by
  ext ⟨u, d⟩
  simpa [whtPair_apply, wht_apply] using
    congrArg (· u) (wht_wht m (WithLp.toLp 2 fun b => ψ (b, d)))

/-- `whtPair m` is unitary. -/
theorem whtPair_isUnitary (m : ℕ) : IsUnitary (whtPair m) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  simpa [QState.inner_eq_sum, whtPair_apply, wht_apply] using
    wht_isUnitary m (WithLp.toLp 2 fun b => ψ (b, d)) (WithLp.toLp 2 fun b => φ (b, d))

/-- `whtPair m` commutes with `decompLocalPair m`. -/
theorem whtPair_decompLocalPair (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    whtPair m (decompLocalPair m ψ) = decompLocalPair m (whtPair m ψ) := by
  ext ⟨u, d⟩
  simp only [whtPair_apply, decompLocalPair_apply]
  calc ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign u b : ℂ) * ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (b, d')
      = ∑ b : BitVec m, ∑ d' : Option (BitVec m),
          stdDecompMat m d d' * (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
            ((walshSign u b : ℂ) * ψ (b, d'))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun d' _ => by ring
    _ = ∑ d' : Option (BitVec m), stdDecompMat m d d' *
          (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ b : BitVec m, (walshSign u b : ℂ) * ψ (b, d')) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- Phase-kickback operator on `Option (BitVec m)` at Fourier frequency `u`. -/
noncomputable def phaseLocalFiber {m : ℕ} (u : BitVec m) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun φ := WithLp.toLp 2 fun d =>
    match d with
    | none => φ none
    | some v => (walshSign u v : ℂ) * φ (some v)
  map_add' φ₁ φ₂ := by ext d; cases d <;> simp [mul_add]
  map_smul' c φ := by ext d; cases d <;> simp [mul_left_comm]

/-- `phaseLocalFiber u` on `none`. -/
@[simp] theorem phaseLocalFiber_apply_none {m : ℕ} (u : BitVec m)
    (φ : QState (Option (BitVec m))) : phaseLocalFiber u φ none = φ none := rfl

/-- `phaseLocalFiber u` on `some v`. -/
@[simp] theorem phaseLocalFiber_apply_some {m : ℕ} (u : BitVec m)
    (φ : QState (Option (BitVec m))) (v : BitVec m) :
    phaseLocalFiber u φ (some v) = (walshSign u v : ℂ) * φ (some v) := rfl

/-- Fourier-fiber compressed-oracle operator `stdDecompLocal ∘ phaseLocalFiber u ∘ stdDecompLocal`. -/
noncomputable def fourierFiberOp {m : ℕ} (u : BitVec m) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) :=
  (stdDecompLocal m).comp ((phaseLocalFiber u).comp (stdDecompLocal m))

/-- At zero frequency, `fourierFiberOp 0 = LinearMap.id`. -/
theorem fourierFiberOp_zero (m : ℕ) : fourierFiberOp (0 : BitVec m) = LinearMap.id := by
  have hphase : phaseLocalFiber (0 : BitVec m) = LinearMap.id := by
    ext φ d; cases d with
    | none => rfl
    | some v => simp [show (0 : BitVec m) = 0#m from rfl]
  rw [fourierFiberOp, hphase, LinearMap.id_comp, stdDecompLocal_involutive]

/-- Conjugating `compOLocal m` by `whtPair m` block-diagonalizes it into `fourierFiberOp u`. -/
theorem whtPair_compOLocal_apply (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (u : BitVec m) (d : Option (BitVec m)) :
    whtPair m (compOLocal m ψ) (u, d) =
      fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')) d := by
  have hmid : (WithLp.toLp 2 fun d' => whtPair m (xorLocal m (decompLocalPair m ψ)) (u, d')) =
      phaseLocalFiber u (stdDecompLocal m (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) := by
    ext d'
    have h1 : whtPair m (xorLocal m (decompLocalPair m ψ)) (u, d') =
        phaseLocalFiber u
          (WithLp.toLp 2 fun d'' => whtPair m (decompLocalPair m ψ) (u, d'')) d' := by
      cases d' with
      | none => rfl
      | some v =>
        simpa [whtPair_apply, wht_apply, xorShift_apply, phaseShift_apply, walshSign_symm] using
          congrArg (· u) (wht_xorShift v (WithLp.toLp 2 fun b => decompLocalPair m ψ (b, some v)))
    rw [h1]
    have harg : (WithLp.toLp 2 fun d'' => whtPair m (decompLocalPair m ψ) (u, d'')) =
        stdDecompLocal m (WithLp.toLp 2 fun d''' => whtPair m ψ (u, d''')) := by
      ext d''
      change whtPair m (decompLocalPair m ψ) (u, d'') = _
      rw [whtPair_decompLocalPair]; rfl
    rw [harg]
  change whtPair m (decompLocalPair m (xorLocal m (decompLocalPair m ψ))) (u, d) =
    stdDecompLocal m (phaseLocalFiber u
      (stdDecompLocal m (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')))) d
  rw [whtPair_decompLocalPair, decompLocalPair_eq_fiber, hmid]

/-! ## Local commutator norm bound via rank-3 decomposition -/

/-- Predicate characterizing database entries `some v` with `v ∈ T`. -/
def inSubsetOpt {m : ℕ} (T : Finset (BitVec m)) : Option (BitVec m) → Prop
  | none => False
  | some v => v ∈ T

/-- Decidability of `inSubsetOpt T`. -/
instance instDecidablePredInSubsetOpt {m : ℕ} (T : Finset (BitVec m)) :
    DecidablePred (inSubsetOpt T)
  | none => isFalse id
  | some v => inferInstanceAs (Decidable (v ∈ T))

/-- Orthogonal projector onto `{some v | v ∈ T}` in `QState (Option (BitVec m))`. -/
def subsetProj {m : ℕ} (T : Finset (BitVec m)) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) :=
  coordProj {d : Option (BitVec m) | inSubsetOpt T d}

/-- `subsetProj T` is an orthogonal projector. -/
theorem subsetProj_isProj {m : ℕ} (T : Finset (BitVec m)) : IsProj (subsetProj T) :=
  coordProj_isProj _

/-- `subsetProj T φ` vanishes at `none`. -/
@[simp] theorem subsetProj_apply_none {m : ℕ} (T : Finset (BitVec m))
    (φ : QState (Option (BitVec m))) : subsetProj T φ none = 0 := by
  change (if inSubsetOpt T none then φ none else 0) = 0; simp [inSubsetOpt]

/-- `subsetProj T φ` retains `φ (some v)` iff `v ∈ T`. -/
@[simp] theorem subsetProj_apply_some {m : ℕ} (T : Finset (BitVec m))
    (φ : QState (Option (BitVec m))) (v : BitVec m) :
    subsetProj T φ (some v) = if v ∈ T then φ (some v) else 0 := rfl

/-- The basis vector `|none⟩`. -/
noncomputable def ketNone (m : ℕ) : QState (Option (BitVec m)) :=
  QState.basis (none : Option (BitVec m))

/-- The uniform superposition `|0̂⟩ = (1 / √(2 ^ m)) ∑_v |some v⟩`. -/
noncomputable def ketUniform (m : ℕ) : QState (Option (BitVec m)) :=
  WithLp.toLp 2 fun
    | none => 0
    | some _ => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)

/-- The Fourier basis vector `|û⟩ = (1 / √(2 ^ m)) ∑_v walshSign u v |some v⟩`. -/
noncomputable def ketChar {m : ℕ} (u : BitVec m) : QState (Option (BitVec m)) :=
  WithLp.toLp 2 fun
    | none => 0
    | some v => ((walshSign u v / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)

private theorem inner_ketNone (m : ℕ) (φ : QState (Option (BitVec m))) :
    ⟪ketNone m, φ⟫_ℂ = φ none := by
  rw [QState.inner_eq_sum, Fintype.sum_option]; simp [ketNone, QState.basis]

private theorem inner_ketUniform (m : ℕ) (φ : QState (Option (BitVec m))) :
    ⟪ketUniform m, φ⟫_ℂ =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ v : BitVec m, φ (some v) := by
  rw [QState.inner_eq_sum, Fintype.sum_option, Finset.mul_sum]; simp [ketUniform]

private theorem inner_ketChar {m : ℕ} (u : BitVec m) (φ : QState (Option (BitVec m))) :
    ⟪ketChar u, φ⟫_ℂ =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ v : BitVec m, (walshSign u v : ℂ) * φ (some v) := by
  rw [QState.inner_eq_sum, Fintype.sum_option, Finset.mul_sum]
  simp only [ketChar, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.conj_ofReal, show walshSign u v / Real.sqrt (2 ^ m : ℝ) =
      (1 / Real.sqrt (2 ^ m : ℝ)) * walshSign u v by ring, Complex.ofReal_mul, mul_assoc]

private theorem norm_ketNone_sub_ketUniform (m : ℕ) :
    ‖ketNone m - ketUniform m‖ = Real.sqrt 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖ketNone m - ketUniform m‖ ^ 2 = 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    have hnone : ‖(ketNone m - ketUniform m) none‖ ^ 2 = 1 := by
      change ‖ketNone m none - ketUniform m none‖ ^ 2 = 1
      simp [ketNone, ketUniform, QState.basis]
    have hsome : ∑ v : BitVec m, ‖(ketNone m - ketUniform m) (some v)‖ ^ 2 = 1 := by
      have hterm : ∀ v : BitVec m, ‖(ketNone m - ketUniform m) (some v)‖ ^ 2 = 1 / (2 ^ m : ℝ) := by
        intro v
        change ‖ketNone m (some v) - ketUniform m (some v)‖ ^ 2 = _
        have hk0 : ketNone m (some v) = 0 := by simp [ketNone, QState.basis, EuclideanSpace.single]
        rw [hk0, zero_sub, norm_neg]
        change ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)),
          div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt hpos]
    linarith
  nlinarith [norm_nonneg (ketNone m - ketUniform m), Real.sqrt_nonneg 2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem norm_ketUniform_sub_ketChar {m : ℕ} {u : BitVec m} (hu : u ≠ 0) :
    ‖ketUniform m - ketChar u‖ = Real.sqrt 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖ketUniform m - ketChar u‖ ^ 2 = 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    have hnone : ‖(ketUniform m - ketChar u) none‖ ^ 2 = 0 := by
      change ‖ketUniform m none - ketChar u none‖ ^ 2 = 0; simp [ketUniform, ketChar]
    have hsome : ∑ v : BitVec m, ‖(ketUniform m - ketChar u) (some v)‖ ^ 2 = 2 := by
      have hterm : ∀ v : BitVec m,
          ‖(ketUniform m - ketChar u) (some v)‖ ^ 2 = (2 - 2 * walshSign u v) / (2 ^ m : ℝ) := by
        intro v
        change ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) -
          ((walshSign u v / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)‖ ^ 2 = _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sub_div,
          div_pow, Real.sq_sqrt (le_of_lt hpos)]
        congr 1; nlinarith [walshSign_mul_self u v]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_walshSign_eq u, ite_eq_right_iff.mpr fun h => absurd h hu]
      simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt hpos]
    linarith
  nlinarith [norm_nonneg (ketUniform m - ketChar u), Real.sqrt_nonneg 2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem norm_subsetProj_unit_some {m : ℕ} (T : Finset (BitVec m))
    (η : QState (Option (BitVec m))) (hη : ∀ v, ‖η (some v)‖ = 1 / Real.sqrt (2 ^ m : ℝ)) :
    ‖subsetProj T η‖ = Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖subsetProj T η‖ ^ 2 = (T.card : ℝ) / (2 ^ m : ℝ) := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    simp only [subsetProj_apply_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, subsetProj_apply_some]
    have hterm : ∀ v : BitVec m,
        ‖if v ∈ T then η (some v) else 0‖ ^ 2 = if v ∈ T then 1 / (2 ^ m : ℝ) else 0 := fun v => by
      by_cases hv : v ∈ T
      · simp [hv, hη v, Real.sq_sqrt (le_of_lt hpos)]
      · simp [hv]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  nlinarith [norm_nonneg (subsetProj T η), Real.sqrt_nonneg ((T.card : ℝ) / (2 ^ m : ℝ)),
    Real.sq_sqrt (by positivity : 0 ≤ (T.card : ℝ) / (2 ^ m : ℝ))]

private theorem norm_subsetProj_ketUniform {m : ℕ} (T : Finset (BitVec m)) :
    ‖subsetProj T (ketUniform m)‖ = Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) :=
  norm_subsetProj_unit_some T _ fun _ => by
    simp [ketUniform, Complex.norm_real, abs_of_pos (sqrt_two_pow_pos m)]

private theorem norm_subsetProj_ketChar {m : ℕ} (T : Finset (BitVec m)) (u : BitVec m) :
    ‖subsetProj T (ketChar u)‖ = Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) :=
  norm_subsetProj_unit_some T _ fun v => by
    simp [ketChar, Complex.norm_real, abs_of_pos (sqrt_two_pow_pos m)]

private noncomputable def diagPhase {m : ℕ} (u : BitVec m) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun φ := WithLp.toLp 2 fun
    | none => 0
    | some v => (walshSign u v : ℂ) * φ (some v)
  map_add' _ _ := by ext d; cases d <;> simp [mul_add]
  map_smul' _ _ := by ext d; cases d <;> simp [mul_left_comm]

private theorem subsetProj_diagPhase {m : ℕ} (T : Finset (BitVec m)) (u : BitVec m)
    (φ : QState (Option (BitVec m))) :
    subsetProj T (diagPhase u φ) = diagPhase u (subsetProj T φ) := by
  ext d; cases d with
  | none => rfl
  | some v => by_cases hv : v ∈ T <;> simp [diagPhase, hv]

private noncomputable def lowRankOp {m : ℕ} (u : BitVec m) (φ : QState (Option (BitVec m))) :
    QState (Option (BitVec m)) :=
  ⟪ketNone m - ketUniform m, φ⟫_ℂ • ketChar u +
  ⟪ketChar u, φ⟫_ℂ • (ketNone m - ketUniform m) +
  ⟪ketUniform m, φ⟫_ℂ • ketUniform m

private theorem fourierFiberOp_eq_diag_add_lowRank {m : ℕ} {u : BitVec m} (hu : u ≠ 0)
    (φ : QState (Option (BitVec m))) :
    fourierFiberOp u φ = diagPhase u φ + lowRankOp u φ := by
  set S : ℂ := ∑ v : BitVec m, φ (some v)
  set A : ℂ := ∑ v : BitVec m, (walshSign u v : ℂ) * φ (some v)
  set η : QState (Option (BitVec m)) := phaseLocalFiber u (stdDecompLocal m φ)
  have hS_eta : ∑ v : BitVec m, η (some v) = A := by
    have hterm : ∀ v : BitVec m, η (some v) = (walshSign u v : ℂ) * φ (some v) -
        (walshSign u v : ℂ) * (((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * S) +
        (walshSign u v : ℂ) * (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none) := fun v => by
      change (walshSign u v : ℂ) * stdDecompLocal m φ (some v) = _
      rw [stdDecompLocal_apply_some]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sum_walshSign_complex_eq u, ite_eq_right_iff.mpr fun h => absurd h hu]; simp [A]
  have heta_none : η none = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * S := stdDecompLocal_apply_none m φ
  have hsqC := inv_sqrt_two_pow_mul_self_complex m
  ext d; cases d with
  | none =>
    change stdDecompLocal m η none = diagPhase u φ none + lowRankOp u φ none
    rw [stdDecompLocal_apply_none, hS_eta]
    have hkC : ketChar u none = 0 := rfl
    have hkU : ketUniform m none = 0 := rfl
    have hkN : ketNone m none = 1 := by simp [ketNone, QState.basis]
    change _ = 0 + (⟪ketNone m - ketUniform m, φ⟫_ℂ * ketChar u none +
      ⟪ketChar u, φ⟫_ℂ * (ketNone m none - ketUniform m none) +
      ⟪ketUniform m, φ⟫_ℂ * ketUniform m none)
    rw [hkC, hkU, hkN, inner_ketChar]
    simp [A]
  | some v =>
    change stdDecompLocal m η (some v) = diagPhase u φ (some v) + lowRankOp u φ (some v)
    rw [stdDecompLocal_apply_some, hS_eta, heta_none]
    simp only [lowRankOp, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      inner_sub_left, inner_ketNone, inner_ketUniform, inner_ketChar]
    have heta_v : η (some v) = (walshSign u v : ℂ) *
        (φ (some v) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * S +
          ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none) := by
      change (walshSign u v : ℂ) * stdDecompLocal m φ (some v) = _
      rw [stdDecompLocal_apply_some]
    have hk0 : ketNone m (some v) = 0 := by simp [ketNone, QState.basis, EuclideanSpace.single]
    have hchar : ketChar u (some v) =
        (walshSign u v : ℂ) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := by
      change ((walshSign u v / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]; congr 1; ring
    change _ = (walshSign u v : ℂ) * φ (some v) + _
    rw [heta_v, hk0, hchar]
    change _ = _ + (_ * _ + _ * (0 - ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)) +
      _ * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ))
    linear_combination ((walshSign u v : ℂ) * S + A) * hsqC

private theorem norm_rank2_le {ι : Type*} [Fintype ι] (a₁ b₁ a₂ b₂ φ : QState ι) {r s : ℝ}
    (ha : ‖a₁‖ = r ∧ ‖a₂‖ = r) (hb : ‖b₁‖ = s ∧ ‖b₂‖ = s) :
    ‖⟪a₁, φ⟫_ℂ • b₁ + ⟪a₂, φ⟫_ℂ • b₂‖ ≤ 2 * r * s * ‖φ‖ := by
  calc ‖⟪a₁, φ⟫_ℂ • b₁ + ⟪a₂, φ⟫_ℂ • b₂‖
      ≤ ‖⟪a₁, φ⟫_ℂ‖ * ‖b₁‖ + ‖⟪a₂, φ⟫_ℂ‖ * ‖b₂‖ := by
          simpa [norm_smul] using norm_add_le (⟪a₁, φ⟫_ℂ • b₁) (⟪a₂, φ⟫_ℂ • b₂)
    _ ≤ (‖a₁‖ * ‖φ‖) * ‖b₁‖ + (‖a₂‖ * ‖φ‖) * ‖b₂‖ := by
          gcongr <;> exact norm_inner_le_norm _ _
    _ = 2 * r * s * ‖φ‖ := by rw [ha.1, ha.2, hb.1, hb.2]; ring

private theorem norm_subsetProj_lowRankOp_le {m : ℕ} (T : Finset (BitVec m)) {u : BitVec m}
    (hu : u ≠ 0) (φ : QState (Option (BitVec m))) :
    ‖subsetProj T (lowRankOp u φ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
  have hkN : subsetProj T (ketNone m) = 0 := by
    ext d; cases d <;> simp [ketNone, QState.basis]
  rw [show subsetProj T (lowRankOp u φ) =
      ⟪ketNone m - ketUniform m, φ⟫_ℂ • subsetProj T (ketChar u) +
      ⟪ketUniform m - ketChar u, φ⟫_ℂ • subsetProj T (ketUniform m) by
    simp only [lowRankOp, map_add, map_sub, map_smul, hkN, zero_sub, smul_neg, inner_sub_left,
      sub_smul]; abel]
  exact norm_rank2_le _ _ _ _ φ
    ⟨norm_ketNone_sub_ketUniform m, norm_ketUniform_sub_ketChar hu⟩
    ⟨norm_subsetProj_ketChar T u, norm_subsetProj_ketUniform T⟩

private theorem norm_lowRankOp_subsetProj_le {m : ℕ} (T : Finset (BitVec m)) {u : BitVec m}
    (hu : u ≠ 0) (φ : QState (Option (BitVec m))) :
    ‖lowRankOp u (subsetProj T φ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
  have hP := subsetProj_isProj T
  have hnone : ⟪ketNone m, subsetProj T φ⟫_ℂ = 0 := by rw [inner_ketNone, subsetProj_apply_none]
  rw [show lowRankOp u (subsetProj T φ) =
      ⟪subsetProj T (ketChar u), φ⟫_ℂ • (ketNone m - ketUniform m) +
      ⟪subsetProj T (ketUniform m), φ⟫_ℂ • (ketUniform m - ketChar u) by
    simp only [lowRankOp, inner_sub_left, hnone, zero_sub, neg_smul, smul_sub]
    rw [← hP.selfAdjoint (ketChar u) φ, ← hP.selfAdjoint (ketUniform m) φ]; abel]
  have h := norm_rank2_le _ _ _ _ φ
    ⟨norm_subsetProj_ketChar T u, norm_subsetProj_ketUniform T⟩
    ⟨norm_ketNone_sub_ketUniform m, norm_ketUniform_sub_ketChar hu⟩
  linarith

/-- **Local Fourier-fiber commutator squared-norm bound.** -/
theorem norm_sq_comm_subsetProj_fourierFiberOp {m : ℕ} (T : Finset (BitVec m)) (u : BitVec m)
    (φ : QState (Option (BitVec m))) :
    ‖subsetProj T (fourierFiberOp u φ) - fourierFiberOp u (subsetProj T φ)‖ ^ 2 ≤
      8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu; rw [fourierFiberOp_zero]; simp; positivity
  · set P := subsetProj T
    set K := fourierFiberOp u
    set Q := LinearMap.id - P
    set c := P (K φ) - K (P φ)
    have hP : IsProj P := subsetProj_isProj T
    have hPc : P c = P (lowRankOp u (φ - P φ)) := by
      have h1 : P c = P (K (φ - P φ)) := by simp only [c, map_sub, hP.idem]
      rw [h1, fourierFiberOp_eq_diag_add_lowRank hu, map_add, subsetProj_diagPhase,
        show P (φ - P φ) = 0 by rw [map_sub, hP.idem, sub_self], map_zero, zero_add]
    have hQc : c - P c = -(Q (lowRankOp u (P φ))) := by
      have h1 : c - P c = -(Q (K (P φ))) := by
        simp only [c, Q, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hP.idem]; abel
      rw [h1, fourierFiberOp_eq_diag_add_lowRank hu, map_add,
        show Q (diagPhase u (P φ)) = 0 by
          simp [Q, P, subsetProj_diagPhase, hP.idem], zero_add]
    have hconst_sq : (2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ))) ^ 2 =
        8 * ((T.card : ℝ) / (2 ^ m : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring
    have hterm1 : ‖P c‖ ^ 2 ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ - P φ‖ ^ 2 := by
      rw [hPc]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_subsetProj_lowRankOp_le T hu (φ - P φ)) 2
      rwa [mul_pow, hconst_sq] at hsq
    have hterm2 : ‖c - P c‖ ^ 2 ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖P φ‖ ^ 2 := by
      rw [hQc, norm_neg]
      have hle : ‖Q (lowRankOp u (P φ))‖ ≤
          2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖P φ‖ :=
        (hP.compl.norm_le _).trans
          (by simpa [P, hP.idem] using norm_lowRankOp_subsetProj_le T hu (P φ))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [mul_pow, hconst_sq] at hsq
    calc ‖c‖ ^ 2 = ‖P c‖ ^ 2 + ‖c - P c‖ ^ 2 := hP.pythagoras c
      _ ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * (‖P φ‖ ^ 2 + ‖φ - P φ‖ ^ 2) := by linarith
      _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by rw [← hP.pythagoras φ]

/-- Lift `subsetProj T` to the second coordinate of `BitVec m × Option (BitVec m)`. -/
def subsetProjPair {m : ℕ} (T : Finset (BitVec m)) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) :=
  coordProj {p : BitVec m × Option (BitVec m) | inSubsetOpt T p.2}

private theorem whtPair_subsetProjPair {m : ℕ} (T : Finset (BitVec m))
    (ψ : QState (BitVec m × Option (BitVec m))) :
    whtPair m (subsetProjPair T ψ) = subsetProjPair T (whtPair m ψ) := by
  ext ⟨u, d⟩
  simp only [whtPair_apply, subsetProjPair, coordProj_apply, Set.mem_ofPred_eq]
  by_cases hd : inSubsetOpt T d <;> simp [hd]

/-- **Local pair commutator squared-norm bound.** -/
theorem norm_sq_comm_subsetProjPair_compOLocal {m : ℕ} (T : Finset (BitVec m))
    (ψ : QState (BitVec m × Option (BitVec m))) :
    ‖subsetProjPair T (compOLocal m ψ) - compOLocal m (subsetProjPair T ψ)‖ ^ 2 ≤
      8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
  rw [← (whtPair_isUnitary m).norm_sq_eq, map_sub, whtPair_subsetProjPair,
    QState.norm_sq_eq, Fintype.sum_prod_type]
  have hfiber : ∀ u : BitVec m,
      ∑ d : Option (BitVec m),
          ‖(subsetProjPair T (whtPair m (compOLocal m ψ)) -
            whtPair m (compOLocal m (subsetProjPair T ψ))) (u, d)‖ ^ 2 =
        ‖subsetProj T (fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) -
          fourierFiberOp u (subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')))‖ ^ 2 := by
    intro u; rw [QState.norm_sq_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2
    have h1 : subsetProjPair T (whtPair m (compOLocal m ψ)) (u, d) =
        subsetProj T (fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) d := by
      simp only [subsetProjPair, subsetProj, coordProj_apply, Set.mem_ofPred_eq]
      by_cases hd : inSubsetOpt T d
      · simp [hd, whtPair_compOLocal_apply]
      · simp [hd]
    have h2 : whtPair m (compOLocal m (subsetProjPair T ψ)) (u, d) =
        fourierFiberOp u (subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) d := by
      rw [whtPair_compOLocal_apply]
      have harg : (WithLp.toLp 2 fun d' => whtPair m (subsetProjPair T ψ) (u, d')) =
          subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')) := by
        ext d'
        change whtPair m (subsetProjPair T ψ) (u, d') = _
        rw [whtPair_subsetProjPair]; rfl
      rw [harg]
    exact congrArg₂ Sub.sub h1 h2
  simp_rw [hfiber]
  calc ∑ u : BitVec m, _
      ≤ ∑ u : BitVec m, 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) *
          ‖(WithLp.toLp 2 fun d' => whtPair m ψ (u, d') : QState (Option (BitVec m)))‖ ^ 2 :=
        Finset.sum_le_sum fun u _ => norm_sq_comm_subsetProj_fourierFiberOp T u _
    _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖whtPair m ψ‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        rw [QState.norm_sq_eq, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ => QState.norm_sq_eq _
    _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by rw [(whtPair_isUnitary m).norm_sq_eq]

/-! ## Global compressed oracle `compO`, purified oracle `stdO`, and `decompAll` -/

/-- Global compressed-oracle operator applying `compOLocal m` to `(y, D x)` on each fiber. -/
noncomputable def compO {X Z : Type*} [DecidableEq X] (m : ℕ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    compOLocal m (WithLp.toLp 2 fun p => ψ (t.1, p.1, t.2.2.1, Function.update t.2.2.2 t.1 p.2))
      (t.2.1, t.2.2.2 t.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    exact congrArg (· (y, D x)) (map_add (compOLocal m)
      (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2))
      (WithLp.toLp 2 fun p => φ (x, p.1, z, Function.update D x p.2)))
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    exact congrArg (· (y, D x)) (map_smul (compOLocal m) c
      (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)))

/-- Coordinate formula for `compO m` on a merged database. -/
theorem compO_apply_merge {X Z : Type*} [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    compO m ψ (x, y, z, dbMerge x D_rest d) =
      compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2)) (y, d) := by
  change compOLocal m
    (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update (dbMerge x D_rest d) x p.2))
    (y, dbMerge x D_rest d x) = _
  simp only [update_dbMerge, dbMerge_self]

/-- **Unitarity of `compO m`.** -/
theorem compO_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ) :
    IsUnitary (compO (X := X) (Z := Z) m) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [sum_db_fiber, sum_db_fiber]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun D_rest _ => ?_
  simpa [QState.inner_eq_sum, compO_apply_merge] using compOLocal_isUnitary m
    (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2))
    (WithLp.toLp 2 fun p => φ (x, p.1, z, dbMerge x D_rest p.2))

/-- Standard purified XOR oracle `stdO m` on `QState (X × BitVec m × Z × DB X m)`. -/
def stdO {X Z : Type*} (m : ℕ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    match t.2.2.2 t.1 with
    | none => ψ t
    | some v => ψ (t.1, t.2.1 ^^^ v, t.2.2.1, t.2.2.2)
  map_add' ψ φ := by ext ⟨x, y, z, D⟩; cases h : D x <;> simp [h]
  map_smul' c ψ := by ext ⟨x, y, z, D⟩; cases h : D x <;> simp [h]

/-- Coordinate formula for `stdO m` on a merged database. -/
theorem stdO_apply_merge {X Z : Type*} [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    stdO m ψ (x, y, z, dbMerge x D_rest d) =
      xorLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2)) (y, d) := by
  change (match dbMerge x D_rest d x with
    | none => ψ (x, y, z, dbMerge x D_rest d)
    | some v => ψ (x, y ^^^ v, z, dbMerge x D_rest d)) = _
  rw [dbMerge_self]; cases d <;> rfl

/-- Tensor-product decompression operator `⨂_x stdDecompLocal` on `QState (DB X m)`. -/
noncomputable def decompAll {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    QState (DB X m) →ₗ[ℂ] QState (DB X m) where
  toFun ψ := WithLp.toLp 2 fun D =>
    ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ D'
  map_add' ψ φ := by ext D; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext D; simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate formula for `decompAll m`. -/
theorem decompAll_apply {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (ψ : QState (DB X m))
    (D : DB X m) :
    decompAll m ψ D = ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ D' := rfl

/-- `decompAll m` is self-adjoint. -/
theorem decompAll_selfAdjoint {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ φ : QState (DB X m)) : ⟪decompAll m ψ, φ⟫_ℂ = ⟪ψ, decompAll m φ⟫_ℂ :=
  matrixOp_selfAdjoint (fun D D' => ∏ x, stdDecompMat m (D x) (D' x))
    (decompAll m) (decompAll_apply m)
    (fun D D' => Finset.prod_congr rfl fun x _ => stdDecompMat_symm m (D x) (D' x))
    (fun D D' => by simp [map_prod, star_stdDecompMat]) ψ φ

/-- Applying `decompAll m` twice recovers `ψ`. -/
theorem decompAll_apply_self {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (DB X m)) : decompAll m (decompAll m ψ) = ψ :=
  matrixOp_apply_self (fun D D' => ∏ x, stdDecompMat m (D x) (D' x))
    (decompAll m) (decompAll_apply m) (fun D₁ D₂ => by
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun x d => stdDecompMat m (D₁ x) d * stdDecompMat m d (D₂ x))]
      simp_rw [stdDecompMat_mul_self]
      by_cases h : D₁ = D₂
      · subst h; simp
      · simp only [h, ↓reduceIte]
        have ⟨x, hx⟩ : ∃ x, D₁ x ≠ D₂ x := by
          by_contra hall; push Not at hall; exact h (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])) ψ

/-- `decompAll m` is unitary. -/
theorem decompAll_isUnitary {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    IsUnitary (decompAll (X := X) m) := fun ψ φ => by
  rw [decompAll_selfAdjoint, decompAll_apply_self]

/-- **Purification of `emptyDB`.** `decompAll m |emptyDB⟩` is the uniform superposition over total
function tables `X → BitVec m`. -/
theorem decompAll_emptyDB_apply {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (D : DB X m) :
    decompAll m (QState.basis (emptyDB X m)) D =
      if ∀ x : X, (D x).isSome then
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [decompAll_apply, Finset.sum_eq_single (emptyDB X m)
    (fun D' _ hne => by simp [QState.basis, hne.symm]) (by simp)]
  simp only [QState.basis, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]
  by_cases htot : ∀ x : X, (D x).isSome
  · rw [ite_eq_left_iff.mpr fun h => absurd htot h]
    have hterm : ∀ x : X, stdDecompMat m (D x) (emptyDB X m x) =
        ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := fun x => by
      cases hx : D x with
      | none => exact absurd (hx ▸ htot x) (by simp)
      | some y => simp [emptyDB, stdDecompMat]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ]
    rw [← Complex.ofReal_pow]; congr 1
    have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((2 ^ m : ℝ) ^ n) = (Real.sqrt (2 ^ m : ℝ)) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
    rw [show (Fintype.card (X → BitVec m) : ℝ) = (2 ^ m : ℝ) ^ Fintype.card X by
      rw [Fintype.card_fun, card_bitVec]; push_cast; rfl, hsqrt_pow, one_div_pow]
  · simp only [htot, ↓reduceIte]
    push Not at htot; rcases htot with ⟨x, hx⟩
    have hxnone : D x = none := by cases hdx : D x <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [emptyDB, hxnone, stdDecompMat])

/-- Lift `decompAll m` to the `DB X m` register of `QState (X × BitVec m × Z × DB X m)`. -/
noncomputable def decompAllLift {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    ∑ D' : DB X m, (∏ x : X, stdDecompMat m (t.2.2.2 x) (D' x)) * ψ (t.1, t.2.1, t.2.2.1, D')
  map_add' ψ φ := by ext ⟨x, y, z, D⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by ext ⟨x, y, z, D⟩; simp [Finset.mul_sum, mul_left_comm]

/-- Coordinate formula for `decompAllLift m`. -/
theorem decompAllLift_apply {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z) (D : DB X m) :
    decompAllLift m ψ (x, y, z, D) =
      ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) * ψ (x, y, z, D') := rfl

/-- `decompAllLift m` is unitary. -/
theorem decompAllLift_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ) :
    IsUnitary (decompAllLift (X := X) (Z := Z) m) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  simpa [QState.inner_eq_sum, decompAllLift_apply, decompAll_apply] using
    decompAll_isUnitary (X := X) m (WithLp.toLp 2 fun D => ψ (x, y, z, D))
      (WithLp.toLp 2 fun D => φ (x, y, z, D))

private theorem prod_stdDecompMat_split {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (x : X) (D_rest D'_rest : DBRest X m x) (d d' : Option (BitVec m)) :
    (∏ x' : X, stdDecompMat m (dbMerge x D_rest d x') (dbMerge x D'_rest d' x')) =
      stdDecompMat m d d' *
        ∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x), dbMerge_self, dbMerge_self]
  congr 1
  exact Finset.prod_bij (fun x' hx' => ⟨x', (Finset.mem_erase.mp hx').1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
    (fun x' hx' => by simp [dbMerge_ne (Finset.mem_erase.mp hx').1])

/-- **Exact intertwining:** `decompAllLift m (compO m ψ) = stdO m (decompAllLift m ψ)`. -/
theorem decompAllLift_compO {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompAllLift m (compO m ψ) = stdO m (decompAllLift m ψ) := by
  ext ⟨x, y, z, D⟩
  obtain ⟨⟨D_rest, d⟩, rfl⟩ := (dbSplitEquiv m x).symm.surjective D
  change decompAllLift m (compO m ψ) (x, y, z, dbMerge x D_rest d) =
    stdO m (decompAllLift m ψ) (x, y, z, dbMerge x D_rest d)
  rw [decompAllLift_apply, stdO_apply_merge, sum_db_split m x]
  have hlhs :
      ∑ D'_rest : DBRest X m x, ∑ d' : Option (BitVec m),
          (∏ x' : X, stdDecompMat m (dbMerge x D_rest d x') (dbMerge x D'_rest d' x')) *
            compO m ψ (x, y, z, dbMerge x D'_rest d') =
        ∑ D'_rest : DBRest X m x,
          (∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
            xorLocal m (decompLocalPair m
              (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2))) (y, d) := by
    refine Finset.sum_congr rfl fun D'_rest _ => ?_
    simp_rw [prod_stdDecompMat_split, compO_apply_merge]
    calc ∑ d' : Option (BitVec m),
            (stdDecompMat m d d' * ∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
              compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2)) (y, d')
        = (∏ u, stdDecompMat m (D_rest u) (D'_rest u)) *
            decompLocalPair m (compOLocal m
              (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2))) (y, d) := by
            rw [decompLocalPair_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d' _ => by ring
      _ = _ := by simp only [compOLocal, LinearMap.comp_apply, decompLocalPair_apply_self]
  rw [hlhs]
  cases d <;>
    simp only [xorLocal_apply_none, xorLocal_apply_some, decompLocalPair_apply,
      decompAllLift_apply] <;>
    rw [sum_db_split m x] <;>
    refine Finset.sum_congr rfl fun D'_rest _ => by
      simp_rw [prod_stdDecompMat_split, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d' _ => by ring

/-! ## Database-size support invariant -/

/-- `ψ` is supported on databases of size at most `k`. -/
def dbSupportLe {X Z : Type*} [Fintype X] {m : ℕ} (k : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ x y z D, k < dbSize D → ψ (x, y, z, D) = 0

/-- One compressed-oracle query increases database-size support by at most `1`. -/
theorem compO_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] {m k : ℕ}
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe k ψ) :
    dbSupportLe (k + 1) (compO m ψ) := by
  intro x y z D hD
  have hzero : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
    ext ⟨y', d'⟩
    have hle : dbSize D ≤ dbSize (Function.update D x d') + 1 := by
      have hupd : D = Function.update (Function.update D x d') x (D x) := by
        funext x'; by_cases h : x' = x <;> simp [h]
      conv_lhs => rw [hupd]
      exact dbSize_update_le _ _ _
    exact hψ x y' z (Function.update D x d') (by omega)
  change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
  rw [hzero, map_zero]; rfl

/-! ## General fiberwise commutator bound and instantiations -/

/-- Lift a database predicate `P : DB X m → Prop` to an orthogonal projector. -/
def dbPropProj {X Z : Type*} {m : ℕ} (P : DB X m → Prop) [DecidablePred P] :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  coordProj {t : X × BitVec m × Z × DB X m | P t.2.2.2}

/-- `dbPropProj P` is an orthogonal projector. -/
theorem dbPropProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (P : DB X m → Prop) [DecidablePred P] :
    IsProj (dbPropProj (X := X) (Z := Z) (m := m) P) :=
  coordProj_isProj _

/-- **General fiberwise commutator bound.** If on every nonzero `(x, z, D_rest)` fiber, `P` is
either constant in `d` or equivalent to `inSubsetOpt T d` with `T.card ≤ Γ`, then
`‖[dbPropProj P, compO m] ψ‖ ≤ 2 * √2 * √(Γ / 2 ^ m) * ‖ψ‖`. -/
theorem norm_comm_dbPropProj_compO_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m : ℕ} (P : DB X m → Prop) [DecidablePred P] (Γ : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m))
    (hfib : ∀ x z (D_rest : DBRest X m x),
      (∃ y d, ψ (x, y, z, dbMerge x D_rest d) ≠ 0) →
      (∀ d₁ d₂, P (dbMerge x D_rest d₁) ↔ P (dbMerge x D_rest d₂)) ∨
      (∃ T : Finset (BitVec m), T.card ≤ Γ ∧
        ∀ d, P (dbMerge x D_rest d) ↔ inSubsetOpt T d)) :
    ‖dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  have hsq : ‖dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)‖ ^ 2 ≤
      8 * ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq, sum_db_fiber, sum_db_fiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun D_rest _ => ?_
    set φ : QState (BitVec m × Option (BitVec m)) :=
      WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2)
    rw [show ∑ p : BitVec m × Option (BitVec m), ‖ψ (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 =
        ‖φ‖ ^ 2 from (QState.norm_sq_eq φ).symm]
    by_cases hnz : ∃ y d, ψ (x, y, z, dbMerge x D_rest d) ≠ 0
    · rcases hfib x z D_rest hnz with hconst | ⟨T, hTcard, hTiff⟩
      · have hsum0 : ∑ p : BitVec m × Option (BitVec m),
            ‖(dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
              (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun ⟨y, d⟩ _ => by
            change ‖dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) -
              compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d)‖ ^ 2 = 0
            rw [compO_apply_merge]
            by_cases hP0 : P (dbMerge x D_rest none)
            · have hPall : ∀ d', P (dbMerge x D_rest d') := fun d' => (hconst d' none).mpr hP0
              have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                  dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = φ := by
                ext ⟨y', d'⟩; simp [dbPropProj, hPall d', φ]
              have h1 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) =
                  compOLocal m φ (y, d) := by
                simp [dbPropProj, hPall d, compO_apply_merge, φ]
              rw [h1, harg, sub_self, norm_zero]; norm_num
            · have hPnone : ∀ d', ¬ P (dbMerge x D_rest d') :=
                fun d' h => hP0 ((hconst d' none).mp h)
              have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                  dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = 0 := by
                ext ⟨y', d'⟩; simp [dbPropProj, hPnone d']
              have h1 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) = 0 := by
                simp [dbPropProj, hPnone d]
              rw [h1, harg, map_zero]
              change ‖(0 : ℂ) - 0‖ ^ 2 = 0
              norm_num
        rw [hsum0]; positivity
      · have hsum_eq : ∑ p : BitVec m × Option (BitVec m),
            ‖(dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
              (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 =
            ‖subsetProjPair T (compOLocal m φ) - compOLocal m (subsetProjPair T φ)‖ ^ 2 := by
          rw [QState.norm_sq_eq]
          refine Finset.sum_congr rfl fun ⟨y, d⟩ _ => ?_
          congr 2
          have h1 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) =
              subsetProjPair T (compOLocal m φ) (y, d) := by
            simp only [dbPropProj, subsetProjPair, coordProj_apply, Set.mem_ofPred_eq, hTiff d]
            by_cases hd : inSubsetOpt T d
            · simp [hd, compO_apply_merge, φ]
            · simp [hd]
          have h2 : compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d) =
              compOLocal m (subsetProjPair T φ) (y, d) := by
            rw [compO_apply_merge]
            have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = subsetProjPair T φ := by
              ext ⟨y', d'⟩
              simp only [dbPropProj, subsetProjPair, coordProj_apply, Set.mem_ofPred_eq, hTiff d', φ]
            rw [harg]
          exact congrArg₂ Sub.sub h1 h2
        rw [hsum_eq]
        exact (norm_sq_comm_subsetProjPair_compOLocal T φ).trans (by
          have : (T.card : ℝ) ≤ (Γ : ℝ) := Nat.cast_le.mpr hTcard; gcongr)
    · push Not at hnz
      have hphi0 : φ = 0 := by ext ⟨y, d⟩; exact hnz y d
      have hsum0 : ∑ p : BitVec m × Option (BitVec m),
          ‖(dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
            (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun ⟨y, d⟩ _ => by
          change ‖dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) -
            compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d)‖ ^ 2 = 0
          have h1 : compO m ψ (x, y, z, dbMerge x D_rest d) = 0 := by
            rw [compO_apply_merge]; change compOLocal m φ (y, d) = 0; rw [hphi0, map_zero]; rfl
          have h2 : compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d) = 0 := by
            rw [compO_apply_merge]
            have : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = 0 := by
              ext ⟨y', d'⟩; simp [dbPropProj, hnz y' d']
            rw [this, map_zero]; rfl
          have h3 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) = 0 := by
            simp [dbPropProj, h1]
          change ‖dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) -
            compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d)‖ ^ 2 = 0
          rw [h3, h2, sub_self, norm_zero]; norm_num
      rw [hsum0]; positivity
  have hrhs_sq : (2 * Real.sqrt 2 * Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖) ^ 2 =
      8 * ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring
  nlinarith [norm_nonneg (dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)),
    show 0 ≤ 2 * Real.sqrt 2 * Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ by positivity]

/-- Database relation predicate: `D` contains some `(x, y)` with `R x y`. -/
def dbHasRel {X : Type*} {m : ℕ} (R : X → BitVec m → Prop) (D : DB X m) : Prop :=
  ∃ x : X, ∃ y : BitVec m, D x = some y ∧ R x y

/-- Decidability of `dbHasRel R`. -/
instance instDecidablePredDbHasRel {X : Type*} [Fintype X] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R] : DecidablePred (dbHasRel R) :=
  fun _ => Fintype.decidableExistsFintype

/-- Orthogonal projector onto databases satisfying `dbHasRel R`. -/
def dbRelProj {X Z : Type*} [Fintype X] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R] :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbPropProj (dbHasRel R)

/-- `dbRelProj R` is an orthogonal projector. -/
theorem dbRelProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R] :
    IsProj (dbRelProj (X := X) (Z := Z) R) := dbPropProj_isProj _

/-- **CFHL21 / DFMS22 operator-norm commutator bound.** -/
theorem commutator_extract_error_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m : ℕ} (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbRelProj R (compO m ψ) - compO m (dbRelProj R ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine norm_comm_dbPropProj_compO_le (dbHasRel R) Γ_R ψ fun x _ D_rest _ => ?_
  by_cases hrest : ∃ u : {x' : X // x' ≠ x}, ∃ y : BitVec m, D_rest u = some y ∧ R u.1 y
  · left; intro d₁ d₂
    rcases hrest with ⟨u, y, hu, hR⟩
    exact ⟨fun _ => ⟨u.1, y, by simpa [dbMerge_ne u.2] using hu, hR⟩,
           fun _ => ⟨u.1, y, by simpa [dbMerge_ne u.2] using hu, hR⟩⟩
  · right
    refine ⟨Finset.univ.filter (R x), hΓ x, fun d => ?_⟩
    cases d with
    | none =>
      simp only [inSubsetOpt, iff_false]
      rintro ⟨x', y, hx', hR⟩
      by_cases h : x' = x
      · subst h; simp at hx'
      · exact hrest ⟨⟨x', h⟩, y, by simpa [dbMerge_ne h] using hx', hR⟩
    | some v =>
      simp only [inSubsetOpt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x', y, hx', hR⟩ => ?_, fun hR => ⟨x, v, by simp, hR⟩⟩
      by_cases h : x' = x
      · subst h; simp only [dbMerge_self, Option.some.injEq] at hx'; subst hx'; exact hR
      · exact absurd ⟨⟨x', h⟩, y, by simpa [dbMerge_ne h] using hx', hR⟩ hrest

/-- Database collision predicate: `D` maps distinct `x₁ ≠ x₂` to the same `some y`. -/
def dbHasCollision {X : Type*} {m : ℕ} (D : DB X m) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∃ y : BitVec m, D x₁ = some y ∧ D x₂ = some y

/-- Decidability of `dbHasCollision`. -/
instance instDecidablePredDbHasCollision {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} :
    DecidablePred (dbHasCollision (X := X) (m := m)) := fun _ => Fintype.decidableExistsFintype

/-- Orthogonal projector onto databases containing a collision. -/
def dbCollisionProj {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ} :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbPropProj (dbHasCollision (X := X) (m := m))

/-- `dbCollisionProj` is an orthogonal projector. -/
theorem dbCollisionProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ} :
    IsProj (dbCollisionProj (X := X) (Z := Z) (m := m)) :=
  dbPropProj_isProj (dbHasCollision (X := X) (m := m))

/-- Dynamic collision commutator bound on states supported on databases of size `≤ k`. -/
theorem commutator_collision_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m k : ℕ} {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe k ψ) :
    ‖dbCollisionProj (compO m ψ) - compO m (dbCollisionProj ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine norm_comm_dbPropProj_compO_le dbHasCollision k ψ fun x z D_rest hnz => ?_
  have hrest_le : dbRestSize D_rest ≤ k := by
    rcases hnz with ⟨y, d, hne⟩
    have hle : dbSize (dbMerge x D_rest d) ≤ k := by
      by_contra hgt; push Not at hgt; exact hne (hψ x y z (dbMerge x D_rest d) hgt)
    exact (dbRestSize_le_dbSize_merge x D_rest d).trans hle
  by_cases hcoll : ∃ u₁ u₂ : {x' : X // x' ≠ x}, u₁ ≠ u₂ ∧
      ∃ y : BitVec m, D_rest u₁ = some y ∧ D_rest u₂ = some y
  · left; intro d₁ d₂
    rcases hcoll with ⟨u₁, u₂, hne, y, h1, h2⟩
    have hw : ∀ d, dbHasCollision (dbMerge x D_rest d) := fun _ =>
      ⟨u₁.1, u₂.1, fun h => hne (Subtype.ext h), y,
        by simpa [dbMerge_ne u₁.2] using h1, by simpa [dbMerge_ne u₂.2] using h2⟩
    exact ⟨fun _ => hw d₂, fun _ => hw d₁⟩
  · right
    set T : Finset (BitVec m) :=
      Finset.univ.filter fun v => ∃ u : {x' : X // x' ≠ x}, D_rest u = some v
    have hTcard : T.card ≤ k := by
      have hsub : T.image Option.some ⊆
          (Finset.univ.filter fun u : {x' : X // x' ≠ x} => (D_rest u).isSome).image D_rest := by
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
      rintro ⟨x₁, x₂, hne, y, h1, h2⟩
      by_cases hx1 : x₁ = x
      · subst hx1; simp at h1
      · by_cases hx2 : x₂ = x
        · subst hx2; simp at h2
        · exact hcoll ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, fun h => hne (congrArg Subtype.val h), y,
            by simpa [dbMerge_ne hx1] using h1, by simpa [dbMerge_ne hx2] using h2⟩
    | some v =>
      simp only [inSubsetOpt, T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x₁, x₂, hne, y, h1, h2⟩ => ?_,
              fun ⟨u, hu⟩ => ⟨x, u.1, u.2.symm, v, by simp, by simpa [dbMerge_ne u.2] using hu⟩⟩
      by_cases hx1 : x₁ = x
      · subst hx1; simp only [dbMerge_self, Option.some.injEq] at h1; subst h1
        exact ⟨⟨x₂, hne.symm⟩, by simpa [dbMerge_ne hne.symm] using h2⟩
      · by_cases hx2 : x₂ = x
        · subst hx2; simp only [dbMerge_self, Option.some.injEq] at h2; subst h2
          exact ⟨⟨x₁, hx1⟩, by simpa [dbMerge_ne hx1] using h1⟩
        · exact absurd ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, fun h => hne (congrArg Subtype.val h), y,
            by simpa [dbMerge_ne hx1] using h1, by simpa [dbMerge_ne hx2] using h2⟩ hcoll

/-! ## Lifting adversary operators and running quantum algorithms on `compO` -/

/-- Lift a linear operator on `(X, BitVec m, Z)` to act fiberwise, leaving `DB X m` untouched. -/
def liftAdvOp {X Z : Type*} {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, t.2.2.2)) (t.1, t.2.1, t.2.2.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    exact congrArg (· (x, y, z)) (map_add U
      (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
      (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D)))
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    exact congrArg (· (x, y, z)) (map_smul U c (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)))

/-- Coordinate formula for `liftAdvOp U`. -/
theorem liftAdvOp_apply {X Z : Type*} {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z) (D : DB X m) :
    liftAdvOp U ψ (x, y, z, D) =
      U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) (x, y, z) := rfl

/-- Lifting a unitary preserves unitarity. -/
theorem liftAdvOp_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    {U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)} (hU : IsUnitary U) :
    IsUnitary (liftAdvOp U) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [sum_prod_db_outer, sum_prod_db_outer]
  refine Finset.sum_congr rfl fun D _ => ?_
  simpa [QState.inner_eq_sum, liftAdvOp_apply] using
    hU (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
       (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D))

/-- Lifting an orthogonal projector yields an orthogonal projector. -/
theorem liftAdvOp_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)} (hP : IsProj P) :
    IsProj (liftAdvOp P) := by
  refine ⟨?_, fun ψ φ => ?_⟩
  · ext ψ ⟨x, y, z, D⟩
    exact congrArg (· (x, y, z)) (hP.idem (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)))
  · simp only [QState.inner_eq_sum]
    rw [sum_prod_db_outer, sum_prod_db_outer]
    refine Finset.sum_congr rfl fun D _ => ?_
    simpa [QState.inner_eq_sum, liftAdvOp_apply] using
      hP.selfAdjoint (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
                     (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D))

/-- `liftAdvOp U` commutes with `decompAllLift m`. -/
theorem liftAdvOp_comm_decompAllLift {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompAllLift m (liftAdvOp U ψ) = liftAdvOp U (decompAllLift m ψ) := by
  ext ⟨x, y, z, D⟩
  rw [decompAllLift_apply, liftAdvOp_apply]
  have hfib : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
      decompAllLift m ψ (s.1, s.2.1, s.2.2, D)) =
    ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) •
      (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D')) := by
    ext ⟨x', y', z'⟩; simp [decompAllLift_apply]
  rw [hfib, map_sum]; simp [map_smul, liftAdvOp_apply]

/-- `liftAdvOp U` commutes with every `dbPropProj P`. -/
theorem liftAdvOp_comm_dbPropProj {X Z : Type*} {m : ℕ}
    (P : DB X m → Prop) [DecidablePred P]
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    dbPropProj P (liftAdvOp U ψ) = liftAdvOp U (dbPropProj P ψ) := by
  ext ⟨x, y, z, D⟩
  change (if P D then U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) (x, y, z) else 0) =
    U (WithLp.toLp 2 fun s => if P D then ψ (s.1, s.2.1, s.2.2, D) else 0) (x, y, z)
  by_cases hD : P D
  · simp [hD]
  · simp only [hD, ↓reduceIte]
    rw [show (WithLp.toLp 2 fun _s : X × BitVec m × Z => (0 : ℂ)) = 0 from rfl, map_zero]; rfl

/-- `liftAdvOp U` commutes with `dbRelProj R`. -/
theorem liftAdvOp_comm_dbRelProj {X Z : Type*} [Fintype X] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R]
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    dbRelProj R (liftAdvOp U ψ) = liftAdvOp U (dbRelProj R ψ) :=
  liftAdvOp_comm_dbPropProj (dbHasRel R) U ψ

/-- `liftAdvOp U` commutes with `dbCollisionProj`. -/
theorem liftAdvOp_comm_dbCollisionProj {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    dbCollisionProj (liftAdvOp U ψ) = liftAdvOp U (dbCollisionProj ψ) :=
  liftAdvOp_comm_dbPropProj (dbHasCollision (X := X) (m := m)) U ψ

/-- `liftAdvOp U` preserves `dbSupportLe k`. -/
theorem liftAdvOp_dbSupportLe {X Z : Type*} [Fintype X] {m k : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe k ψ) :
    dbSupportLe k (liftAdvOp U ψ) := by
  intro x y z D hD
  rw [liftAdvOp_apply,
    show (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D)) = 0 by
      ext ⟨x', y', z'⟩; exact hψ x' y' z' D hD, map_zero]; rfl

/-- Product state `φ ⊗ χ` combining an adversary state with a database state. -/
def tensorDB {X Z : Type*} {m : ℕ} (φ : QState (X × BitVec m × Z)) (χ : QState (DB X m)) :
    QState (X × BitVec m × Z × DB X m) :=
  WithLp.toLp 2 fun t => φ (t.1, t.2.1, t.2.2.1) * χ t.2.2.2

/-- Coordinate formula for `tensorDB φ χ`. -/
@[simp] theorem tensorDB_apply {X Z : Type*} {m : ℕ} (φ : QState (X × BitVec m × Z))
    (χ : QState (DB X m)) (x : X) (y : BitVec m) (z : Z) (D : DB X m) :
    tensorDB φ χ (x, y, z, D) = φ (x, y, z) * χ D := rfl

/-- `‖tensorDB φ χ‖ = ‖φ‖ * ‖χ‖`. -/
theorem norm_tensorDB {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (φ : QState (X × BitVec m × Z)) (χ : QState (DB X m)) :
    ‖tensorDB φ χ‖ = ‖φ‖ * ‖χ‖ := by
  have hsq : ‖tensorDB φ χ‖ ^ 2 = (‖φ‖ * ‖χ‖) ^ 2 := by
    rw [QState.norm_sq_eq, sum_prod_db_outer, mul_pow, QState.norm_sq_eq, QState.norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by simp [tensorDB, mul_pow]
  nlinarith [norm_nonneg (tensorDB φ χ), mul_nonneg (norm_nonneg φ) (norm_nonneg χ)]

/-- Auxiliary recursion running `A` with purified oracle `O` from `init`. -/
def purifiedStateAux {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q)
    (O : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
    (init : QState (X × BitVec m × Z × DB X m)) :
    (n : ℕ) → n ≤ q → QState (X × BitVec m × Z × DB X m)
  | 0, _ => liftAdvOp (A.step ⟨0, Nat.zero_lt_succ q⟩) init
  | n + 1, hn =>
      liftAdvOp (A.step ⟨n + 1, Nat.lt_succ_of_le hn⟩)
        (O (purifiedStateAux A O init n (Nat.le_of_succ_le hn)))

/-- State of `A` after `k` calls to purified oracle `O` starting from `init`. -/
def purifiedState {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q)
    (O : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
    (init : QState (X × BitVec m × Z × DB X m)) (k : Fin (q + 1)) :
    QState (X × BitVec m × Z × DB X m) :=
  purifiedStateAux A O init k.val (Nat.le_of_lt_succ k.isLt)

/-- Base step unfolding for `purifiedState`. -/
@[simp] theorem purifiedState_zero {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q)
    (O : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
    (init : QState (X × BitVec m × Z × DB X m)) :
    purifiedState A O init 0 = liftAdvOp (A.step 0) init := rfl

/-- Successor step unfolding for `purifiedState`. -/
@[simp] theorem purifiedState_succ {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q)
    (O : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
    (init : QState (X × BitVec m × Z × DB X m)) (k : Fin q) :
    purifiedState A O init k.succ =
      liftAdvOp (A.step k.succ) (O (purifiedState A O init k.castSucc)) := rfl

/-- Initial state `A.initState ⊗ |emptyDB⟩`. -/
noncomputable def compInitState {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) : QState (X × BitVec m × Z × DB X m) :=
  tensorDB A.initState (QState.basis (emptyDB X m))

/-- `compInitState A` has unit norm. -/
theorem norm_compInitState {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) : ‖compInitState A‖ = 1 := by
  rw [compInitState, norm_tensorDB, A.initState_norm, QState.norm_basis, mul_one]

/-- State of `A` after `k` queries to `compO m` starting from `emptyDB`. -/
noncomputable def compStateBeforeQuery {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    QState (X × BitVec m × Z × DB X m) :=
  purifiedState A (compO m) (compInitState A) k

/-- Final state of `A` after all `q` queries to `compO m`. -/
noncomputable def runCompAlg {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) : QState (X × BitVec m × Z × DB X m) :=
  compStateBeforeQuery A (Fin.last q)

/-- Every intermediate compressed-oracle state has unit norm. -/
theorem norm_compStateBeforeQuery {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) : ‖compStateBeforeQuery A k‖ = 1 := by
  refine Fin.induction ?_ (fun i ih => ?_) k
  · rw [compStateBeforeQuery, purifiedState_zero,
      (liftAdvOp_isUnitary (A.step_unitary 0)).norm_eq, norm_compInitState]
  · rw [compStateBeforeQuery, purifiedState_succ,
      (liftAdvOp_isUnitary (A.step_unitary i.succ)).norm_eq, (compO_isUnitary m).norm_eq]
    exact ih

/-- `runCompAlg A` has unit norm. -/
theorem norm_runCompAlg {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) : ‖runCompAlg A‖ = 1 :=
  norm_compStateBeforeQuery A (Fin.last q)

/-! ## Purification equivalence (`compressed_oracle_equiv_uniform`) -/

/-- Intertwining across `k` queries between `compO m` and `stdO m`. -/
theorem decompAllLift_compStateBeforeQuery {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    decompAllLift m (compStateBeforeQuery A k) =
      purifiedState A (stdO m) (decompAllLift m (compInitState A)) k := by
  refine Fin.induction ?_ (fun i ih => ?_) k
  · simp only [compStateBeforeQuery, purifiedState_zero, liftAdvOp_comm_decompAllLift]
  · simp only [compStateBeforeQuery, purifiedState_succ]
    rw [liftAdvOp_comm_decompAllLift, decompAllLift_compO]
    exact congrArg (fun v => liftAdvOp (A.step i.succ) (stdO m v)) ih

private theorem stdPurified_decompInit_apply {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    (∀ D : DB X m, (¬ ∀ x : X, (D x).isSome) → ∀ x y z,
      purifiedState A (stdO m) (decompAllLift m (compInitState A)) k (x, y, z, D) = 0) ∧
    (∀ (H : X → BitVec m) (x : X) (y : BitVec m) (z : Z),
      purifiedState A (stdO m) (decompAllLift m (compInitState A)) k
          (x, y, z, fun x' => some (H x')) =
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) *
          stateBeforeQueryBitVec A H k (x, y, z)) := by
  have hinit : ∀ x y z D, decompAllLift m (compInitState A) (x, y, z, D) =
      A.initState (x, y, z) * decompAll m (QState.basis (emptyDB X m)) D := fun x y z D => by
    rw [decompAllLift_apply, decompAll_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D' _ => by simp only [compInitState, tensorDB_apply]; ring
  refine Fin.induction ?_ (fun i ⟨ih_ntot, ih_tot⟩ => ?_) k
  · refine ⟨fun D hntot x y z => ?_, fun H x y z => ?_⟩
    · rw [purifiedState_zero, liftAdvOp_apply,
        show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
            decompAllLift m (compInitState A) (s.1, s.2.1, s.2.2, D)) = 0 by
          ext ⟨x', y', z'⟩; simp [hinit, decompAll_emptyDB_apply, hntot], map_zero]; rfl
    · rw [purifiedState_zero, liftAdvOp_apply, stateBeforeQueryBitVec_zero,
        show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
            decompAllLift m (compInitState A) (s.1, s.2.1, s.2.2, fun x' => some (H x'))) =
          ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) • A.initState by
          ext ⟨x', y', z'⟩; simp [hinit, decompAll_emptyDB_apply, mul_comm], map_smul]; rfl
  · refine ⟨fun D hntot x y z => ?_, fun H x y z => ?_⟩
    · rw [purifiedState_succ, liftAdvOp_apply,
        show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
            stdO m (purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc)
              (s.1, s.2.1, s.2.2, D)) = 0 by
          ext ⟨x', y', z'⟩
          change (match D x' with
            | none => purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc
                (x', y', z', D)
            | some v => purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc
                (x', y' ^^^ v, z', D)) = 0
          cases D x' <;> exact ih_ntot D hntot _ _ _, map_zero]; rfl
    · rw [purifiedState_succ, liftAdvOp_apply, stateBeforeQueryBitVec_succ,
        show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
            stdO m (purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc)
              (s.1, s.2.1, s.2.2, fun x' => some (H x'))) =
          ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) •
            bitVecXorOracle H (stateBeforeQueryBitVec A H i.castSucc) by
          ext ⟨x', y', z'⟩; exact ih_tot H x' (y' ^^^ H x') z', map_smul]; rfl

/-- **Purification equivalence of the compressed random oracle.** Measuring `liftAdvOp P` on
`runCompAlg A` equals averaging `measProb P (runQAlgBitVec A H)` uniformly over all
`H : X → BitVec m`. -/
theorem compressed_oracle_equiv_uniform {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q)
    (P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)) :
    measProb (liftAdvOp P) (runCompAlg A) =
      (∑ H : X → BitVec m, measProb P (runQAlgBitVec A H)) /
        (Fintype.card (X → BitVec m) : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (X → BitVec m) := by
    rw [Fintype.card_fun, card_bitVec]; positivity
  unfold measProb
  rw [← (decompAllLift_isUnitary (X := X) (Z := Z) m).norm_sq_eq,
    liftAdvOp_comm_decompAllLift, runCompAlg, decompAllLift_compStateBeforeQuery,
    QState.norm_sq_eq, sum_prod_db_outer]
  obtain ⟨hntot, htot⟩ := stdPurified_decompInit_apply A (Fin.last q)
  set ψstd := purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : DB X m => ∀ x, (D x).isSome)]
  have hrest0 : ∑ D ∈ Finset.univ.filter (fun D : DB X m => ¬ ∀ x, (D x).isSome),
      ∑ s : X × BitVec m × Z, ‖liftAdvOp P ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun ⟨x, y, z⟩ _ => by
      rw [liftAdvOp_apply,
        show (WithLp.toLp 2 fun s : X × BitVec m × Z => ψstd (s.1, s.2.1, s.2.2, D)) = 0 by
          ext ⟨x', y', z'⟩; exact hntot D (Finset.mem_filter.mp hD).2 x' y' z', map_zero]; simp
  rw [hrest0, add_zero]
  have hbij : ∑ D ∈ Finset.univ.filter (fun D : DB X m => ∀ x, (D x).isSome),
      ∑ s : X × BitVec m × Z, ‖liftAdvOp P ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 =
      ∑ H : X → BitVec m,
        ∑ s : X × BitVec m × Z, ‖liftAdvOp P ψstd (s.1, s.2.1, s.2.2, fun x => some (H x))‖ ^ 2 :=
    (Finset.sum_bij (fun H _ => fun x => some (H x))
      (fun _ _ => by simp)
      (fun _ _ _ _ h => funext fun x => Option.some.inj (congrFun h x))
      (fun D hD =>
        let htotD : ∀ x, (D x).isSome := (Finset.mem_filter.mp hD).2
        ⟨fun x => Option.get (D x) (htotD x), Finset.mem_univ _,
         funext fun x => Option.some_get (htotD x)⟩)
      (fun _ _ => rfl)).symm
  rw [hbij]
  have hdiv : ∀ H : X → BitVec m,
      ∑ s : X × BitVec m × Z, ‖liftAdvOp P ψstd (s.1, s.2.1, s.2.2, fun x => some (H x))‖ ^ 2 =
        ‖P (runQAlgBitVec A H)‖ ^ 2 / (Fintype.card (X → BitVec m) : ℝ) := by
    intro H
    have hfib : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
        ψstd (s.1, s.2.1, s.2.2, fun x => some (H x))) =
      ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) • runQAlgBitVec A H := by
      ext ⟨x', y', z'⟩; exact htot H x' y' z'
    rw [QState.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun ⟨x, y, z⟩ _ => ?_
    rw [liftAdvOp_apply, hfib, map_smul]
    change ‖((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) *
        P (runQAlgBitVec A H) (x, y, z)‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hcard_pos)),
      div_pow, one_pow, Real.sq_sqrt (le_of_lt hcard_pos)]
    ring
  simp_rw [hdiv, ← Finset.sum_div]

/-! ## Database-size invariant, relation-hit bound, and Zhandry collision bound -/

/-- After `k` queries from `emptyDB`, `compStateBeforeQuery A k` is supported on `dbSize ≤ k`. -/
theorem compStateBeforeQuery_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    dbSupportLe k.val (compStateBeforeQuery A k) := by
  refine Fin.induction ?_ (fun i ih => ?_) k
  · rw [compStateBeforeQuery, purifiedState_zero]
    refine liftAdvOp_dbSupportLe (A.step 0) fun x y z D hD => ?_
    have hne : emptyDB X m ≠ D := fun h => by subst h; simp at hD
    simp [compInitState, QState.basis, EuclideanSpace.single, hne]
  · rw [compStateBeforeQuery, purifiedState_succ]
    exact liftAdvOp_dbSupportLe (A.step i.succ) (compO_dbSupportLe ih)

/-- **Compressed-oracle database-size invariant.** -/
theorem compressed_db_size_le_queries {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) : dbSupportLe q (runCompAlg A) :=
  compStateBeforeQuery_dbSupportLe A (Fin.last q)

/-- Generic amplitude induction for database projectors satisfying a per-step commutator bound. -/
private theorem norm_dbProj_compState_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (P : DB X m → Prop) [DecidablePred P]
    (hP0 : ¬ P (emptyDB X m)) (ε : Fin q → ℝ)
    (hcomm : ∀ i : Fin q,
      ‖dbPropProj P (compO m (compStateBeforeQuery A i.castSucc)) -
        compO m (dbPropProj P (compStateBeforeQuery A i.castSucc))‖ ≤ ε i)
    (k : Fin (q + 1)) :
    ‖dbPropProj P (compStateBeforeQuery A k)‖ ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin q => i.val < k.val), ε i := by
  refine Fin.induction ?_ (fun i ih => ?_) k
  · have hzero : dbPropProj P (compStateBeforeQuery A 0) = 0 := by
      ext ⟨x, y, z, D⟩
      by_cases hD : P D
      · have hpos : 0 < dbSize D := by
          by_contra h0; push Not at h0
          have heq : D = emptyDB X m := funext fun x' => by
            cases hx : D x' with
            | none => rfl
            | some _ =>
              have hcard := Finset.card_pos.mpr
                (⟨x', by simp [hx]⟩ : (Finset.univ.filter fun x => (D x).isSome).Nonempty)
              unfold dbSize at h0; omega
          exact hP0 (heq ▸ hD)
        change (if P D then compStateBeforeQuery A 0 (x, y, z, D) else 0) = 0
        rw [compStateBeforeQuery_dbSupportLe A 0 x y z D hpos]; simp
      · change (if P D then compStateBeforeQuery A 0 (x, y, z, D) else 0) = 0; simp [hD]
    rw [hzero, norm_zero]
    exact Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hcomm i)
  · rw [compStateBeforeQuery, purifiedState_succ, liftAdvOp_comm_dbPropProj,
      (liftAdvOp_isUnitary (A.step_unitary i.succ)).norm_eq]
    set ψ := compStateBeforeQuery A i.castSucc
    have hstep : ‖dbPropProj P (compO m ψ)‖ ≤ ‖dbPropProj P ψ‖ + ε i := by
      calc ‖dbPropProj P (compO m ψ)‖
          = ‖compO m (dbPropProj P ψ) + (dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))‖ :=
            by congr 1; abel
        _ ≤ ‖compO m (dbPropProj P ψ)‖ +
            ‖dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)‖ := norm_add_le _ _
        _ = ‖dbPropProj P ψ‖ + _ := by rw [(compO_isUnitary m).norm_eq]
        _ ≤ ‖dbPropProj P ψ‖ + ε i := by linarith [hcomm i]
    have hfilt : Finset.univ.filter (fun j : Fin q => j.val < i.succ.val) =
        insert i (Finset.univ.filter fun j : Fin q => j.val < i.castSucc.val) := by
      ext j; simp [Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    change ‖dbPropProj P (compO m ψ)‖ ≤ _
    linarith

private theorem card_filter_fin_lt {q : ℕ} (k : Fin (q + 1)) :
    (Finset.univ.filter (fun i : Fin q => i.val < k.val)).card = k.val := by
  refine Eq.trans (Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)) (Fintype.card_fin k.val)

/-- Amplitude bound for hitting `R` in the compressed database after `k` queries. -/
theorem norm_dbRelProj_compStateBeforeQuery_le {X Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] {m q : ℕ} (A : QAlg X (BitVec m) Z q)
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R) (k : Fin (q + 1)) :
    ‖dbRelProj R (compStateBeforeQuery A k)‖ ≤
      2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  have h := norm_dbProj_compState_le A (dbHasRel R) (by simp [dbHasRel, emptyDB])
    (fun _ => 2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)))
    (fun i => by
      have hc := commutator_extract_error_bound R Γ_R hΓ (compStateBeforeQuery A i.castSucc)
      rw [norm_compStateBeforeQuery, mul_one] at hc
      exact hc) k
  simp only [Finset.sum_const, card_filter_fin_lt k, nsmul_eq_mul] at h
  change ‖dbPropProj (dbHasRel R) (compStateBeforeQuery A k)‖ ≤ _
  linarith

/-- **Compressed-oracle database-hit probability bound:** `≤ 8 * q ^ 2 * (Γ_R / 2 ^ m)`. -/
theorem dbRel_hit_prob_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R) :
    measProb (dbRelProj R) (runCompAlg A) ≤
      8 * (q : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  have hle := norm_dbRelProj_compStateBeforeQuery_le A R Γ_R hΓ (Fin.last q)
  simp only [Fin.val_last] at hle
  calc ‖dbRelProj R (runCompAlg A)‖ ^ 2
      ≤ (2 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 8 * (q : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring

/-- Amplitude bound for finding a collision in the compressed database after `k` queries. -/
theorem norm_dbCollisionProj_compStateBeforeQuery_le {X Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    ‖dbCollisionProj (compStateBeforeQuery A k)‖ ≤
      2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((k.val : ℝ) / (2 ^ m : ℝ)) := by
  have h := norm_dbProj_compState_le A dbHasCollision (by simp [dbHasCollision, emptyDB])
    (fun i => 2 * Real.sqrt 2 * Real.sqrt ((i.val : ℝ) / (2 ^ m : ℝ)))
    (fun i => by
      have hc := commutator_collision_bound (compStateBeforeQuery_dbSupportLe A i.castSucc)
      rw [norm_compStateBeforeQuery, mul_one] at hc
      exact hc) k
  calc ‖dbCollisionProj (compStateBeforeQuery A k)‖
      ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin q => i.val < k.val),
          2 * Real.sqrt 2 * Real.sqrt ((k.val : ℝ) / (2 ^ m : ℝ)) :=
        h.trans (Finset.sum_le_sum fun i hi => by
          have hle : (i.val : ℝ) ≤ (k.val : ℝ) :=
            Nat.cast_le.mpr (le_of_lt (Finset.mem_filter.mp hi).2)
          gcongr)
    _ = 2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((k.val : ℝ) / (2 ^ m : ℝ)) := by
        simp only [Finset.sum_const, card_filter_fin_lt k, nsmul_eq_mul]; ring

/-- **Zhandry quantum collision bound:** `measProb dbCollisionProj (runCompAlg A) ≤ 8 * q ^ 3 / 2 ^ m`. -/
theorem qrom_collision_prob_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) :
    measProb dbCollisionProj (runCompAlg A) ≤ 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) := by
  have hle := norm_dbCollisionProj_compStateBeforeQuery_le A (Fin.last q)
  simp only [Fin.val_last] at hle
  calc ‖dbCollisionProj (runCompAlg A)‖ ^ 2
      ≤ (2 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((q : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; ring

/-! ## DFMS22 straight-line online extraction disturbance bound -/

/-- Auxiliary recursion building the evolution operator of a `q₂`-query suffix on `compO m`. -/
noncomputable def compSuffixOpAux {X Z : Type*} [DecidableEq X] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    (n : ℕ) → n ≤ q₂ →
      QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m)
  | 0, _ => liftAdvOp (step ⟨0, Nat.zero_lt_succ q₂⟩)
  | n + 1, hn =>
      (liftAdvOp (step ⟨n + 1, Nat.lt_succ_of_le hn⟩)).comp
        ((compO m).comp (compSuffixOpAux step n (Nat.le_of_succ_le hn)))

/-- Evolution operator of a `q₂`-query suffix through step `k`. -/
noncomputable def compSuffixOpAt {X Z : Type*} [DecidableEq X] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (k : Fin (q₂ + 1)) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  compSuffixOpAux step k.val (Nat.le_of_lt_succ k.isLt)

/-- Full `q₂`-query suffix evolution operator. -/
noncomputable def compSuffixOp {X Z : Type*} [DecidableEq X] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  compSuffixOpAt step (Fin.last q₂)

/-- Every prefix `compSuffixOpAt step k` is unitary. -/
theorem compSuffixOpAt_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k, IsUnitary (step k)) (k : Fin (q₂ + 1)) :
    IsUnitary (compSuffixOpAt step k) :=
  Fin.induction (liftAdvOp_isUnitary (hstep 0))
    (fun i ih => (liftAdvOp_isUnitary (hstep i.succ)).comp ((compO_isUnitary m).comp ih)) k

/-- `compSuffixOp step` is unitary. -/
theorem compSuffixOp_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k, IsUnitary (step k)) : IsUnitary (compSuffixOp step) :=
  compSuffixOpAt_isUnitary step hstep (Fin.last q₂)

/-- Multi-step commutator telescope across `k` queries of a suffix evolution. -/
theorem norm_comm_dbRelProj_compSuffixOpAt_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k, IsUnitary (step k))
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) (k : Fin (q₂ + 1)) :
    ‖dbRelProj R (compSuffixOpAt step k ψ) - compSuffixOpAt step k (dbRelProj R ψ)‖ ≤
      2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine Fin.induction ?_ (fun i ih => ?_) k
  · change ‖dbRelProj R (liftAdvOp (step 0) ψ) - liftAdvOp (step 0) (dbRelProj R ψ)‖ ≤ _
    rw [liftAdvOp_comm_dbRelProj, sub_self, norm_zero]; simp
  · set U_i := compSuffixOpAt step i.castSucc
    have hU_i := compSuffixOpAt_isUnitary step hstep i.castSucc
    change ‖dbRelProj R (liftAdvOp (step i.succ) (compO m (U_i ψ))) -
        liftAdvOp (step i.succ) (compO m (U_i (dbRelProj R ψ)))‖ ≤ _
    rw [liftAdvOp_comm_dbRelProj, ← map_sub, (liftAdvOp_isUnitary (hstep i.succ)).norm_eq]
    calc ‖dbRelProj R (compO m (U_i ψ)) - compO m (U_i (dbRelProj R ψ))‖
        = ‖(dbRelProj R (compO m (U_i ψ)) - compO m (dbRelProj R (U_i ψ))) +
            compO m (dbRelProj R (U_i ψ) - U_i (dbRelProj R ψ))‖ := by
            congr 1; rw [map_sub]; abel
      _ ≤ ‖dbRelProj R (compO m (U_i ψ)) - compO m (dbRelProj R (U_i ψ))‖ +
            ‖dbRelProj R (U_i ψ) - U_i (dbRelProj R ψ)‖ := by
            refine (norm_add_le _ _).trans ?_; rw [(compO_isUnitary m).norm_eq]
      _ ≤ 2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖U_i ψ‖ +
            2 * Real.sqrt 2 * (i.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ :=
            add_le_add (commutator_extract_error_bound R Γ_R hΓ (U_i ψ)) ih
      _ = 2 * Real.sqrt 2 * (i.succ.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
            rw [hU_i.norm_eq, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

/-- **DFMS22 multi-query commutator bound.** -/
theorem commutator_compSuffix_error_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k, IsUnitary (step k))
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbRelProj R (compSuffixOp step ψ) - compSuffixOp step (dbRelProj R ψ)‖ ≤
      2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  simpa [compSuffixOp] using
    norm_comm_dbRelProj_compSuffixOpAt_le step hstep R Γ_R hΓ ψ (Fin.last q₂)

/-- **DFMS22 straight-line online-extraction disturbance bound:** measuring `dbRelProj R` before
a `q₂`-query suffix disturbs any final adversary measurement probability by at most
`8 * q₂ * √(Γ_R / 2 ^ m)`. -/
theorem online_extract_error_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k, IsUnitary (step k))
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)} (hP : IsProj P)
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : ‖ψ‖ ≤ 1) :
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj R ψ)))| ≤
      8 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  set U := compSuffixOp step
  set Q_R := dbRelProj (X := X) (Z := Z) R
  set Pl := liftAdvOp (m := m) P
  have hU := compSuffixOp_isUnitary step hstep
  have hQR := dbRelProj_isProj (X := X) (Z := Z) (m := m) R
  have hPl := liftAdvOp_isProj (m := m) hP
  set u₁ := Pl (Q_R (U ψ))
  set u₂ := Pl (U ψ - Q_R (U ψ))
  set v₁ := Pl (U (Q_R ψ))
  set v₂ := Pl (U (ψ - Q_R ψ))
  set Δ := ‖Q_R (U ψ) - U (Q_R ψ)‖
  have hu_pyth : ‖Pl (U ψ)‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    have hpy := hQR.pythagoras (Pl (U ψ))
    rw [liftAdvOp_comm_dbRelProj R P (U ψ),
      show Pl (U ψ) - u₁ = u₂ by change Pl (U ψ) - Pl (Q_R (U ψ)) = _; rw [← map_sub]] at hpy
    exact hpy
  have hΔ_le : Δ ≤ 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) :=
    (commutator_compSuffix_error_bound step hstep R Γ_R hΓ ψ).trans
      (by
        have hnn : 0 ≤ 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
          positivity
        nlinarith)
  have hd1 : ‖u₁ - v₁‖ ≤ Δ := by
    change ‖Pl (Q_R (U ψ)) - Pl (U (Q_R ψ))‖ ≤ Δ; rw [← map_sub]; exact hPl.norm_le _
  have hd2 : ‖u₂ - v₂‖ ≤ Δ := by
    change ‖Pl (U ψ - Q_R (U ψ)) - Pl (U (ψ - Q_R ψ))‖ ≤ Δ
    rw [← map_sub, show (U ψ - Q_R (U ψ)) - U (ψ - Q_R ψ) = -(Q_R (U ψ) - U (Q_R ψ)) by
      rw [map_sub]; abel, map_neg, norm_neg]
    exact hPl.norm_le _
  have hsum_le_sqrt2 : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 ≤ 1 → a + b ≤ Real.sqrt 2 :=
    fun {a b} ha hb h => by
      nlinarith [sq_nonneg (a - b), Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum_u : ‖u₁‖ + ‖u₂‖ ≤ Real.sqrt 2 := hsum_le_sqrt2 (norm_nonneg _) (norm_nonneg _) (by
    rw [← hu_pyth]
    have hle : ‖Pl (U ψ)‖ ≤ 1 := (hPl.norm_le (U ψ)).trans (by rw [hU.norm_eq]; exact hψ)
    nlinarith [norm_nonneg (Pl (U ψ))])
  have hsum_v : ‖v₁‖ + ‖v₂‖ ≤ Real.sqrt 2 := hsum_le_sqrt2 (norm_nonneg _) (norm_nonneg _) (by
    have h1 : ‖v₁‖ ^ 2 ≤ ‖Q_R ψ‖ ^ 2 := (hPl.norm_sq_le _).trans_eq (hU.norm_sq_eq _)
    have h2 : ‖v₂‖ ^ 2 ≤ ‖ψ - Q_R ψ‖ ^ 2 := (hPl.norm_sq_le _).trans_eq (hU.norm_sq_eq _)
    nlinarith [hQR.pythagoras ψ, norm_nonneg ψ])
  have hdiff_sq : ∀ x y : QState (X × BitVec m × Z × DB X m),
      ‖x - y‖ ≤ Δ → |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (‖x‖ + ‖y‖) * Δ := fun x y hd => by
    have hsum_nn : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul, abs_of_nonneg hsum_nn]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le x y).trans hd) hsum_nn
  have hb1 := hdiff_sq u₁ v₁ hd1
  have hb2 := hdiff_sq u₂ v₂ hd2
  unfold measProb
  calc |‖Pl (U ψ)‖ ^ 2 - (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)|
      = |(‖u₁‖ ^ 2 - ‖v₁‖ ^ 2) + (‖u₂‖ ^ 2 - ‖v₂‖ ^ 2)| := by rw [hu_pyth]; ring_nf
    _ ≤ |‖u₁‖ ^ 2 - ‖v₁‖ ^ 2| + |‖u₂‖ ^ 2 - ‖v₂‖ ^ 2| := abs_add_le _ _
    _ ≤ ((‖u₁‖ + ‖u₂‖) + (‖v₁‖ + ‖v₂‖)) * Δ := by linarith
    _ ≤ (Real.sqrt 2 + Real.sqrt 2) *
          (2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) :=
        mul_le_mul (add_le_add hsum_u hsum_v) hΔ_le (norm_nonneg _) (by positivity)
    _ = 8 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc (Real.sqrt 2 + Real.sqrt 2) *
              (2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)))
            = 4 * (Real.sqrt 2 * Real.sqrt 2) * (q₂ : ℝ) *
                Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by ring
          _ = 8 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by rw [hsq2]; ring

end Xiphos.QROM
