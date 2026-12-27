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

This module formalizes Zhandry's compressed random oracle
(Zhandry, <a href="https://eprint.iacr.org/2018/276">How to Record Quantum Queries, and
Applications to Quantum Indifferentiability</a>), the database commutator framework of
(Chung–Fehr–Huang–Liao, <a href="https://eprint.iacr.org/2020/1305">On the Compressed-Oracle
Technique, and Post-Quantum Security of Proofs of Sequential Work</a>), and the straight-line
online-extraction disturbance bound of (Don–Fehr–Majenz–Schaffner,
<a href="https://eprint.iacr.org/2021/280">Online-Extractability in the Quantum Random-Oracle
Model</a>) over finite-dimensional complex Hilbert spaces `QState`.

## What is here

* `DB`, `emptyDB`, and `dbSize` model partial random-oracle databases `X → Option (BitVec m)` and
  their populated entry count.
* `stdDecompLocal` and `compOLocal` define the single-coordinate decompression involution and
  local compressed oracle on `BitVec m × Option (BitVec m)`, proving unitarity, self-adjointness,
  involutivity, and Fourier-basis block diagonalization via `wht m`.
* `compO`, `stdO`, and `decompAllLift` lift the local operators to `X × BitVec m × Z × DB X m`,
  proving `compO_isUnitary`, exact intertwining `decompAllLift_compO`, and database-size growth
  by at most `1` per query.
* `commutator_extract_error_bound` bounds `‖dbRelProj R (compO ψ) - compO (dbRelProj R ψ)‖` by
  `2 * √2 * √(Γ_R / 2 ^ m) * ‖ψ‖` for any relation `R` of maximal fiber size `Γ_R`.
* `compressed_oracle_equiv_uniform` proves exact equivalence between running a `QAlg` against
  `compO m` starting from `emptyDB` and averaging `measProb P (runQAlgBitVec A H)` uniformly
  over all total tables `H : X → BitVec m`.
* `compressed_db_size_le_queries` proves that after `q` queries, all nonzero amplitudes lie on
  databases of size at most `q`.
* `dbRel_hit_prob_le` and `qrom_collision_prob_le` prove the database-hit bound
  `8 * q ^ 2 * (Γ_R / 2 ^ m)` and Zhandry's quantum collision bound `8 * q ^ 3 / 2 ^ m`.
* `online_extract_error_bound` proves DFMS22 straight-line online-extraction disturbance:
  measuring `dbRelProj R` before a `q₂`-query suffix disturbs any final adversary measurement
  probability by at most `8 * q₂ * √(Γ_R / 2 ^ m)`.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Compressed databases and coordinate splitting -/

/-- A partial random-oracle database mapping each input `x : X` either to `none` (unqueried) or
to `some y` (recorded output `y : BitVec m`). -/
abbrev DB (X : Type*) (m : ℕ) := X → Option (BitVec m)

/-- The empty compressed database with every input unqueried (`none`). -/
def emptyDB (X : Type*) (m : ℕ) : DB X m := fun _ => none

/-- The number of populated (`some`) entries in a compressed database `D`. -/
def dbSize {X : Type*} [Fintype X] {m : ℕ} (D : DB X m) : ℕ :=
  (Finset.univ.filter fun x => (D x).isSome).card

/-- The empty database has size `0`. -/
@[simp] theorem dbSize_emptyDB (X : Type*) [Fintype X] (m : ℕ) :
    dbSize (emptyDB X m) = 0 := by
  simp [dbSize, emptyDB]

/-- Updating a single coordinate of a database increases `dbSize` by at most `1`. -/
theorem dbSize_update_le {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (D : DB X m) (x : X) (d : Option (BitVec m)) :
    dbSize (Function.update D x d) ≤ dbSize D + 1 := by
  unfold dbSize
  have hsub :
      (Finset.univ.filter fun x' => (Function.update D x d x').isSome) ⊆
        insert x (Finset.univ.filter fun x' => (D x').isSome) := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    by_cases h : x' = x
    · subst h
      exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne h] at hx'
      exact Finset.mem_insert_of_mem (by simp [hx'])
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The restriction of a database to all coordinates other than `x`. -/
abbrev DBRest (X : Type*) (m : ℕ) (x : X) := {x' : X // x' ≠ x} → Option (BitVec m)

/-- Merge a rest-of-database assignment `D_rest` with an entry `d` at coordinate `x`. -/
def dbMerge {X : Type*} [DecidableEq X] {m : ℕ} (x : X)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) : DB X m :=
  fun x' => if h : x' = x then d else D_rest ⟨x', h⟩

/-- Evaluating `dbMerge x D_rest d` at `x` returns `d`. -/
@[simp] theorem dbMerge_self {X : Type*} [DecidableEq X] {m : ℕ} (x : X)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    dbMerge x D_rest d x = d := by
  simp [dbMerge]

/-- Evaluating `dbMerge x D_rest d` at `x' ≠ x` returns `D_rest ⟨x', h⟩`. -/
@[simp] theorem dbMerge_ne {X : Type*} [DecidableEq X] {m : ℕ} {x x' : X} (h : x' ≠ x)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    dbMerge x D_rest d x' = D_rest ⟨x', h⟩ := by
  simp [dbMerge, h]

/-- Updating a merged database at `x` simply replaces the slot `d`. -/
@[simp] theorem update_dbMerge {X : Type*} [DecidableEq X] {m : ℕ} (x : X)
    (D_rest : DBRest X m x) (d d' : Option (BitVec m)) :
    Function.update (dbMerge x D_rest d) x d' = dbMerge x D_rest d' := by
  funext x'
  by_cases h : x' = x
  · subst h; simp
  · simp [h]

/-- Bijection splitting `DB X m` into its entries outside `x` and its single entry at `x`. -/
def dbSplitEquiv {X : Type*} [DecidableEq X] (m : ℕ) (x : X) :
    DB X m ≃ DBRest X m x × Option (BitVec m) where
  toFun D := (fun ⟨x', _⟩ => D x', D x)
  invFun p := dbMerge x p.1 p.2
  left_inv D := by
    funext x'
    by_cases h : x' = x
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨D_rest, d⟩
    refine Prod.ext ?_ (by simp)
    funext u
    simp [dbMerge_ne u.2]

/-- The number of populated entries in `D_rest` (strictly outside `x`). -/
def dbRestSize {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {x : X}
    (D_rest : DBRest X m x) : ℕ :=
  (Finset.univ.filter fun u : {x' : X // x' ≠ x} => (D_rest u).isSome).card

/-- The rest-size `dbRestSize D_rest` never exceeds `dbSize (dbMerge x D_rest d)`. -/
theorem dbRestSize_le_dbSize_merge {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (x : X) (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    dbRestSize D_rest ≤ dbSize (dbMerge x D_rest d) := by
  unfold dbRestSize dbSize
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    simpa [dbMerge_ne u.property] using hu
  · intro u _ v _ huv
    exact Subtype.ext huv

/-! ## Local decompression operator `stdDecompLocal` -/

/-- Matrix entry of the single-coordinate decompression involution `stdDecompLocal` on
`Option (BitVec m)`, swapping `|none⟩` with the uniform superposition `|0̂⟩` over `some _` and
fixing the orthogonal complement. -/
noncomputable def stdDecompMat (m : ℕ) : Option (BitVec m) → Option (BitVec m) → ℂ
  | none, none => 0
  | none, some _ => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)
  | some _, none => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)
  | some y, some y' => (if y = y' then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)

/-- `stdDecompMat` is symmetric in its two arguments. -/
theorem stdDecompMat_symm (m : ℕ) (d₁ d₂ : Option (BitVec m)) :
    stdDecompMat m d₁ d₂ = stdDecompMat m d₂ d₁ := by
  cases d₁ <;> cases d₂ <;> simp [stdDecompMat, eq_comm]

/-- Every entry of `stdDecompMat` is real, so complex conjugation leaves it invariant. -/
theorem star_stdDecompMat (m : ℕ) (d₁ d₂ : Option (BitVec m)) :
    starRingEnd ℂ (stdDecompMat m d₁ d₂) = stdDecompMat m d₁ d₂ := by
  cases d₁ with
  | none =>
    cases d₂ with
    | none => simp [stdDecompMat]
    | some _ => simp [stdDecompMat]
  | some y =>
    cases d₂ with
    | none => simp [stdDecompMat]
    | some y' =>
      by_cases h : y = y'
      · simp only [stdDecompMat, h, ↓reduceIte, map_sub, map_one, Complex.conj_ofReal]
      · simp only [stdDecompMat, h, ↓reduceIte, map_sub, map_zero, Complex.conj_ofReal]

/-- Matrix multiplication of `stdDecompMat m` with itself equals the Kronecker delta. -/
theorem stdDecompMat_mul_self (m : ℕ) (d₁ d₂ : Option (BitVec m)) :
    ∑ d : Option (BitVec m), stdDecompMat m d₁ d * stdDecompMat m d d₂ =
      if d₁ = d₂ then (1 : ℂ) else 0 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : (1 / Real.sqrt (2 ^ m : ℝ)) * (1 / Real.sqrt (2 ^ m : ℝ)) = 1 / (2 ^ m : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]
  have hNinv : (2 : ℂ) ^ m * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) = 1 := by
    have h1 : (2 ^ m : ℝ) * (1 / (2 ^ m : ℝ)) = 1 := by field_simp [ne_of_gt hpos]
    have h2 : ((2 ^ m : ℝ) : ℂ) * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, h1, Complex.ofReal_one]
    rw [Complex.ofReal_pow] at h2
    exact h2
  rw [Fintype.sum_option]
  cases d₁ with
  | none =>
    cases d₂ with
    | none =>
      simp only [stdDecompMat, mul_zero, zero_add, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        card_bitVec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Complex.ofReal_mul, hsq]
      exact hNinv
    | some y₂ =>
      simp only [stdDecompMat, zero_mul, zero_add, reduceCtorEq, ↓reduceIte]
      calc
        ∑ y : BitVec m, ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
            ((if y = y₂ then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ))
            = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
                ((∑ y : BitVec m, if y = y₂ then (1 : ℂ) else 0) -
                  ∑ _y : BitVec m, ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) := by
                rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * (1 - 1) := by
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
                  Finset.card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hNinv]
        _ = 0 := by ring
  | some y₁ =>
    cases d₂ with
    | none =>
      simp only [stdDecompMat, mul_zero, zero_add, reduceCtorEq, ↓reduceIte]
      calc
        ∑ y : BitVec m, ((if y₁ = y then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
            ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)
            = ((∑ y : BitVec m, if y₁ = y then (1 : ℂ) else 0) -
                ∑ _y : BitVec m, ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
                ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := by
                rw [← Finset.sum_mul, Finset.sum_sub_distrib]
        _ = (1 - 1) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := by
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
                  Finset.card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hNinv]
        _ = 0 := by ring
    | some y₂ =>
      simp only [stdDecompMat, Option.some.injEq]
      have hnone :
          ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) =
            ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hsq]
      rw [hnone]
      have hterm :
          ∑ y : BitVec m,
              ((if y₁ = y then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
                ((if y = y₂ then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ))
            = (if y₁ = y₂ then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
        have hexpand :
            ∀ y : BitVec m,
              ((if y₁ = y then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
                ((if y = y₂ then (1 : ℂ) else 0) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ))
              = (if y₁ = y then (if y = y₂ then (1 : ℂ) else 0) else 0)
                - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (if y₁ = y then (1 : ℂ) else 0)
                - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (if y = y₂ then (1 : ℂ) else 0)
                + ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
          intro y
          split_ifs <;> ring
        simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : (∑ y : BitVec m, if y₁ = y then (if y = y₂ then (1 : ℂ) else 0) else 0) =
            if y₁ = y₂ then (1 : ℂ) else 0 := by
          simp
        have hs2 : (∑ y : BitVec m, ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) *
            (if y₁ = y then (1 : ℂ) else 0)) = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
          rw [← Finset.mul_sum]; simp
        have hs3 : (∑ y : BitVec m, ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) *
            (if y = y₂ then (1 : ℂ) else 0)) = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
          rw [← Finset.mul_sum]; simp
        have hs4 :
            ∑ _y : BitVec m, ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) =
              ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
          simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          rw [← mul_assoc, hNinv, one_mul]
        rw [hs1, hs2, hs3, hs4]
        ring
      rw [hterm]
      ring

/-- Single-coordinate compressed-oracle decompression operator on `QState (Option (BitVec m))`.
Maps `|none⟩` to the uniform superposition `|0̂⟩` over `some _` and fixes the subspace orthogonal
to `span{|none⟩, |0̂⟩}`. -/
noncomputable def stdDecompLocal (m : ℕ) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun d => ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ d'
  map_add' ψ φ := by
    ext d
    change ∑ d' : Option (BitVec m), stdDecompMat m d d' * (ψ d' + φ d') =
      (∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ d') +
      (∑ d' : Option (BitVec m), stdDecompMat m d d' * φ d')
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d' _ => by ring
  map_smul' c ψ := by
    ext d
    change ∑ d' : Option (BitVec m), stdDecompMat m d d' * (c * ψ d') =
      c * ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ d'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => by ring

/-- Coordinate formula for `stdDecompLocal m`. -/
theorem stdDecompLocal_apply (m : ℕ) (ψ : QState (Option (BitVec m))) (d : Option (BitVec m)) :
    stdDecompLocal m ψ d = ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ d' := rfl

/-- Explicit `none` coordinate of `stdDecompLocal m ψ`: `(1 / √(2 ^ m)) * ∑ y, ψ (some y)`. -/
theorem stdDecompLocal_apply_none (m : ℕ) (ψ : QState (Option (BitVec m))) :
    stdDecompLocal m ψ none =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ y : BitVec m, ψ (some y) := by
  rw [stdDecompLocal_apply, Fintype.sum_option, Finset.mul_sum]
  simp [stdDecompMat]

/-- Explicit `some y` coordinate of `stdDecompLocal m ψ`:
`ψ (some y) - (1 / 2 ^ m) * ∑ y', ψ (some y') + (1 / √(2 ^ m)) * ψ none`. -/
theorem stdDecompLocal_apply_some (m : ℕ) (ψ : QState (Option (BitVec m))) (y : BitVec m) :
    stdDecompLocal m ψ (some y) =
      ψ (some y) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * (∑ y' : BitVec m, ψ (some y')) +
        ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ψ none := by
  rw [stdDecompLocal_apply, Fintype.sum_option]
  simp only [stdDecompMat, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdelta : ∑ y' : BitVec m, (if y = y' then (1 : ℂ) else 0) * ψ (some y') = ψ (some y) := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      have hne : y ≠ y' := hy'.symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ y) hmem
  rw [hdelta]
  ring

/-- `stdDecompLocal m` is self-adjoint. -/
theorem stdDecompLocal_selfAdjoint (m : ℕ) (ψ φ : QState (Option (BitVec m))) :
    ⟪stdDecompLocal m ψ, φ⟫_ℂ = ⟪ψ, stdDecompLocal m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum, stdDecompLocal_apply, map_sum, map_mul, star_stdDecompMat]
  calc
    ∑ d : Option (BitVec m),
        (∑ d' : Option (BitVec m), stdDecompMat m d d' * starRingEnd ℂ (ψ d')) * φ d
        = ∑ d : Option (BitVec m), ∑ d' : Option (BitVec m),
            stdDecompMat m d d' * starRingEnd ℂ (ψ d') * φ d := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_mul _ _ _
    _ = ∑ d' : Option (BitVec m), ∑ d : Option (BitVec m),
            starRingEnd ℂ (ψ d') * (stdDecompMat m d' d * φ d) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun d _ => ?_
            rw [stdDecompMat_symm]
            ring
    _ = ∑ d' : Option (BitVec m),
          starRingEnd ℂ (ψ d') * ∑ d : Option (BitVec m), stdDecompMat m d' d * φ d := by
            refine Finset.sum_congr rfl fun d' _ => (Finset.mul_sum _ _ _).symm

/-- Applying `stdDecompLocal m` twice recovers the original state. -/
theorem stdDecompLocal_apply_self (m : ℕ) (ψ : QState (Option (BitVec m))) :
    stdDecompLocal m (stdDecompLocal m ψ) = ψ := by
  ext d₁
  simp only [stdDecompLocal_apply]
  calc
    ∑ d : Option (BitVec m), stdDecompMat m d₁ d *
        ∑ d₂ : Option (BitVec m), stdDecompMat m d d₂ * ψ d₂
        = ∑ d : Option (BitVec m), ∑ d₂ : Option (BitVec m),
            (stdDecompMat m d₁ d * stdDecompMat m d d₂) * ψ d₂ := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₂ _ => by ring
    _ = ∑ d₂ : Option (BitVec m),
          (∑ d : Option (BitVec m), stdDecompMat m d₁ d * stdDecompMat m d d₂) * ψ d₂ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ => (Finset.sum_mul _ _ _).symm
    _ = ψ d₁ := by
            simp_rw [stdDecompMat_mul_self]
            rw [Finset.sum_eq_single d₁]
            · simp
            · intro d₂ _ hd₂
              have hne : d₁ ≠ d₂ := hd₂.symm
              simp [hne]
            · intro hmem
              exact absurd (Finset.mem_univ d₁) hmem

/-- `stdDecompLocal m` is involutive: `(stdDecompLocal m).comp (stdDecompLocal m) = id`. -/
theorem stdDecompLocal_involutive (m : ℕ) :
    (stdDecompLocal m).comp (stdDecompLocal m) = LinearMap.id := by
  ext ψ d
  exact congrArg (fun v : QState (Option (BitVec m)) => v d) (stdDecompLocal_apply_self m ψ)

/-- `stdDecompLocal m` is unitary. -/
theorem stdDecompLocal_isUnitary (m : ℕ) : IsUnitary (stdDecompLocal m) := by
  intro ψ φ
  rw [stdDecompLocal_selfAdjoint, stdDecompLocal_apply_self]

/-! ## Local compressed oracle `compOLocal` and its Fourier diagonalization -/

/-- Local XOR query operator on `BitVec m × Option (BitVec m)`: applies `y ↦ y ^^^ v` on
`some v` and acts as the identity on `none`. -/
def xorLocal (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p =>
    match p.2 with
    | none => ψ (p.1, none)
    | some v => ψ (p.1 ^^^ v, some v)
  map_add' ψ φ := by
    ext ⟨y, d⟩
    cases d <;> rfl
  map_smul' c ψ := by
    ext ⟨y, d⟩
    cases d <;> rfl

/-- Coordinate formula for `xorLocal m` on `none`. -/
@[simp] theorem xorLocal_apply_none (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y : BitVec m) :
    xorLocal m ψ (y, none) = ψ (y, none) := rfl

/-- Coordinate formula for `xorLocal m` on `some v`. -/
@[simp] theorem xorLocal_apply_some (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y v : BitVec m) :
    xorLocal m ψ (y, some v) = ψ (y ^^^ v, some v) := rfl

/-- `xorLocal m` is self-inverse on every state. -/
theorem xorLocal_apply_self (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    xorLocal m (xorLocal m ψ) = ψ := by
  ext ⟨y, d⟩
  cases d with
  | none => rfl
  | some v => simp [BitVec.xor_assoc]

/-- `xorLocal m` is involutive. -/
theorem xorLocal_involutive (m : ℕ) : (xorLocal m).comp (xorLocal m) = LinearMap.id := by
  ext ψ p
  exact congrArg (fun v : QState (BitVec m × Option (BitVec m)) => v p) (xorLocal_apply_self m ψ)

/-- `xorLocal m` is unitary because it permutes coordinates inside each `Option` fiber. -/
theorem xorLocal_isUnitary (m : ℕ) : IsUnitary (xorLocal m) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  cases d with
  | none => rfl
  | some v =>
    refine Fintype.sum_equiv (bitVecXorEquiv v) _ _ fun y => rfl

/-- Lift `stdDecompLocal m` to the second coordinate of `BitVec m × Option (BitVec m)`. -/
noncomputable def decompLocalPair (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p =>
    ∑ d' : Option (BitVec m), stdDecompMat m p.2 d' * ψ (p.1, d')
  map_add' ψ φ := by
    ext ⟨y, d⟩
    change ∑ d' : Option (BitVec m), stdDecompMat m d d' * (ψ (y, d') + φ (y, d')) =
      (∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (y, d')) +
      (∑ d' : Option (BitVec m), stdDecompMat m d d' * φ (y, d'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d' _ => by ring
  map_smul' c ψ := by
    ext ⟨y, d⟩
    change ∑ d' : Option (BitVec m), stdDecompMat m d d' * (c * ψ (y, d')) =
      c * ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (y, d')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => by ring

/-- Coordinate formula for `decompLocalPair m`. -/
theorem decompLocalPair_apply (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y : BitVec m) (d : Option (BitVec m)) :
    decompLocalPair m ψ (y, d) =
      ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (y, d') := rfl

/-- `decompLocalPair m` acts fiberwise as `stdDecompLocal m` on each fixed `y`. -/
theorem decompLocalPair_eq_fiber (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (y : BitVec m) (d : Option (BitVec m)) :
    decompLocalPair m ψ (y, d) =
      stdDecompLocal m (WithLp.toLp 2 fun d' => ψ (y, d')) d := rfl

/-- `decompLocalPair m` is involutive. -/
theorem decompLocalPair_apply_self (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    decompLocalPair m (decompLocalPair m ψ) = ψ := by
  ext ⟨y, d⟩
  have h := congrArg (fun v : QState (Option (BitVec m)) => v d)
    (stdDecompLocal_apply_self m (WithLp.toLp 2 fun d' => ψ (y, d')))
  simpa [decompLocalPair_apply, stdDecompLocal_apply] using h

/-- `decompLocalPair m` is unitary as a fiberwise sum of unitary `stdDecompLocal m` blocks. -/
theorem decompLocalPair_isUnitary (m : ℕ) : IsUnitary (decompLocalPair m) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := stdDecompLocal_isUnitary m
    (WithLp.toLp 2 fun d => ψ (y, d)) (WithLp.toLp 2 fun d => φ (y, d))
  simpa [QState.inner_eq_sum, decompLocalPair_apply, stdDecompLocal_apply] using h

/-- The local compressed-oracle query operator on `BitVec m × Option (BitVec m)`, defined as
`(I ⊗ stdDecompLocal) ∘ xorLocal ∘ (I ⊗ stdDecompLocal)`. -/
noncomputable def compOLocal (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) :=
  (decompLocalPair m).comp ((xorLocal m).comp (decompLocalPair m))

/-- `compOLocal m` is unitary as a composition of unitary operators. -/
theorem compOLocal_isUnitary (m : ℕ) : IsUnitary (compOLocal m) :=
  (decompLocalPair_isUnitary m).comp ((xorLocal_isUnitary m).comp (decompLocalPair_isUnitary m))

/-- `compOLocal m` is involutive: `(compOLocal m).comp (compOLocal m) = id`. -/
theorem compOLocal_involutive (m : ℕ) : (compOLocal m).comp (compOLocal m) = LinearMap.id := by
  ext ψ p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, compOLocal]
  rw [decompLocalPair_apply_self, xorLocal_apply_self, decompLocalPair_apply_self]

/-- Lift `wht m` to the first coordinate of `BitVec m × Option (BitVec m)`. -/
noncomputable def whtPair (m : ℕ) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) where
  toFun ψ := WithLp.toLp 2 fun p =>
    wht m (WithLp.toLp 2 fun b => ψ (b, p.2)) p.1
  map_add' ψ φ := by
    ext ⟨u, d⟩
    change wht m (WithLp.toLp 2 fun b => ψ (b, d) + φ (b, d)) u =
      wht m (WithLp.toLp 2 fun b => ψ (b, d)) u + wht m (WithLp.toLp 2 fun b => φ (b, d)) u
    have hadd : (WithLp.toLp 2 fun b => ψ (b, d) + φ (b, d)) =
        (WithLp.toLp 2 fun b => ψ (b, d)) + (WithLp.toLp 2 fun b => φ (b, d)) := rfl
    rw [hadd, map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨u, d⟩
    change wht m (WithLp.toLp 2 fun b => c * ψ (b, d)) u =
      c * wht m (WithLp.toLp 2 fun b => ψ (b, d)) u
    have hsmul : (WithLp.toLp 2 fun b => c * ψ (b, d)) =
        c • (WithLp.toLp 2 fun b => ψ (b, d)) := rfl
    rw [hsmul, map_smul]
    rfl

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
  have h := congrArg (fun v : QState (BitVec m) => v u)
    (wht_wht m (WithLp.toLp 2 fun b => ψ (b, d)))
  simpa [whtPair_apply, wht_apply] using h

/-- `whtPair m` is unitary. -/
theorem whtPair_isUnitary (m : ℕ) : IsUnitary (whtPair m) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h := wht_isUnitary m
    (WithLp.toLp 2 fun b => ψ (b, d)) (WithLp.toLp 2 fun b => φ (b, d))
  simpa [QState.inner_eq_sum, whtPair_apply, wht_apply] using h

/-- `whtPair m` and `decompLocalPair m` commute because they act on separate tensor factors. -/
theorem whtPair_decompLocalPair (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m))) :
    whtPair m (decompLocalPair m ψ) = decompLocalPair m (whtPair m ψ) := by
  ext ⟨u, d⟩
  simp only [whtPair_apply, decompLocalPair_apply]
  calc
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign u b : ℂ) *
          ∑ d' : Option (BitVec m), stdDecompMat m d d' * ψ (b, d')
        = ∑ b : BitVec m, ∑ d' : Option (BitVec m),
            stdDecompMat m d d' *
              (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ((walshSign u b : ℂ) * ψ (b, d'))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d' _ => by ring
    _ = ∑ d' : Option (BitVec m), stdDecompMat m d d' *
          (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
            ∑ b : BitVec m, (walshSign u b : ℂ) * ψ (b, d')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]

/-- Phase-kickback operator on `Option (BitVec m)` at Fourier frequency `u`: fixes `none` and
multiplies `some v` by `walshSign u v`. -/
noncomputable def phaseLocalFiber {m : ℕ} (u : BitVec m) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun φ := WithLp.toLp 2 fun d =>
    match d with
    | none => φ none
    | some v => (walshSign u v : ℂ) * φ (some v)
  map_add' φ₁ φ₂ := by
    ext d
    cases d with
    | none => rfl
    | some v =>
      change (walshSign u v : ℂ) * (φ₁ (some v) + φ₂ (some v)) =
        (walshSign u v : ℂ) * φ₁ (some v) + (walshSign u v : ℂ) * φ₂ (some v)
      ring
  map_smul' c φ := by
    ext d
    cases d with
    | none => rfl
    | some v =>
      change (walshSign u v : ℂ) * (c * φ (some v)) = c * ((walshSign u v : ℂ) * φ (some v))
      ring

/-- Coordinate formula for `phaseLocalFiber u` on `none`. -/
@[simp] theorem phaseLocalFiber_apply_none {m : ℕ} (u : BitVec m)
    (φ : QState (Option (BitVec m))) :
    phaseLocalFiber u φ none = φ none := rfl

/-- Coordinate formula for `phaseLocalFiber u` on `some v`. -/
@[simp] theorem phaseLocalFiber_apply_some {m : ℕ} (u : BitVec m)
    (φ : QState (Option (BitVec m))) (v : BitVec m) :
    phaseLocalFiber u φ (some v) = (walshSign u v : ℂ) * φ (some v) := rfl

/-- The Fourier-fiber compressed-oracle operator
`K_u := stdDecompLocal ∘ phaseLocalFiber u ∘ stdDecompLocal` on `QState (Option (BitVec m))`. -/
noncomputable def fourierFiberOp {m : ℕ} (u : BitVec m) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) :=
  (stdDecompLocal m).comp ((phaseLocalFiber u).comp (stdDecompLocal m))

/-- At zero Fourier frequency `u = 0`, `phaseLocalFiber 0` is the identity, so
`fourierFiberOp 0 = LinearMap.id`. -/
theorem fourierFiberOp_zero (m : ℕ) :
    fourierFiberOp (0 : BitVec m) = LinearMap.id := by
  have hphase : phaseLocalFiber (0 : BitVec m) = LinearMap.id := by
    ext φ d
    cases d with
    | none => rfl
    | some v =>
      have h0 : (0 : BitVec m) = 0#m := rfl
      simp [h0]
  rw [fourierFiberOp, hphase, LinearMap.id_comp, stdDecompLocal_involutive]

/-- Conjugating `compOLocal m` by `whtPair m` block-diagonalizes it into `fourierFiberOp u` on
each Fourier frequency `u : BitVec m`. -/
theorem whtPair_compOLocal_apply (m : ℕ) (ψ : QState (BitVec m × Option (BitVec m)))
    (u : BitVec m) (d : Option (BitVec m)) :
    whtPair m (compOLocal m ψ) (u, d) =
      fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')) d := by
  -- Commute `whtPair` past the outer `decompLocalPair`, apply `wht_xorShift` in the middle,
  -- and commute `whtPair` past the inner `decompLocalPair`.
  have hxor : ∀ η : QState (BitVec m × Option (BitVec m)),
      whtPair m (xorLocal m η) (u, d) =
        phaseLocalFiber u (WithLp.toLp 2 fun d' => whtPair m η (u, d')) d := by
    intro η
    cases d with
    | none => rfl
    | some v =>
      have h := congrArg (fun w : QState (BitVec m) => w u)
        (wht_xorShift v (WithLp.toLp 2 fun b => η (b, some v)))
      simpa [whtPair_apply, wht_apply, xorShift_apply, phaseShift_apply, walshSign_symm] using h
  have hmid :
      (WithLp.toLp 2 fun d' => whtPair m (xorLocal m (decompLocalPair m ψ)) (u, d')) =
        phaseLocalFiber u
          (stdDecompLocal m (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) := by
    ext d'
    have h1 : whtPair m (xorLocal m (decompLocalPair m ψ)) (u, d') =
        phaseLocalFiber u
          (WithLp.toLp 2 fun d'' => whtPair m (decompLocalPair m ψ) (u, d'')) d' := by
      cases d' with
      | none => rfl
      | some v =>
        have h := congrArg (fun w : QState (BitVec m) => w u)
          (wht_xorShift v (WithLp.toLp 2 fun b => decompLocalPair m ψ (b, some v)))
        simpa [whtPair_apply, wht_apply, xorShift_apply, phaseShift_apply, walshSign_symm] using h
    rw [h1]
    have harg : (WithLp.toLp 2 fun d'' => whtPair m (decompLocalPair m ψ) (u, d'')) =
        stdDecompLocal m (WithLp.toLp 2 fun d''' => whtPair m ψ (u, d''')) := by
      ext d''
      change whtPair m (decompLocalPair m ψ) (u, d'') =
        stdDecompLocal m (WithLp.toLp 2 fun d''' => whtPair m ψ (u, d''')) d''
      rw [whtPair_decompLocalPair]
      rfl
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

/-- Orthogonal projector onto `{some v | v ∈ T}` inside `QState (Option (BitVec m))`. -/
def subsetProj {m : ℕ} (T : Finset (BitVec m)) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) :=
  coordProj {d : Option (BitVec m) | inSubsetOpt T d}

/-- `subsetProj T` is an orthogonal projector. -/
theorem subsetProj_isProj {m : ℕ} (T : Finset (BitVec m)) : IsProj (subsetProj T) :=
  coordProj_isProj _

/-- `subsetProj T φ` vanishes at `none`. -/
@[simp] theorem subsetProj_apply_none {m : ℕ} (T : Finset (BitVec m))
    (φ : QState (Option (BitVec m))) :
    subsetProj T φ none = 0 := by
  change (if inSubsetOpt T none then φ none else 0) = 0
  simp [inSubsetOpt]

/-- `subsetProj T φ` keeps `φ (some v)` when `v ∈ T` and zeroes it otherwise. -/
@[simp] theorem subsetProj_apply_some {m : ℕ} (T : Finset (BitVec m))
    (φ : QState (Option (BitVec m))) (v : BitVec m) :
    subsetProj T φ (some v) = if v ∈ T then φ (some v) else 0 := by
  change (if inSubsetOpt T (some v) then φ (some v) else 0) = if v ∈ T then φ (some v) else 0
  rfl

/-- The basis vector `|none⟩` in `QState (Option (BitVec m))`. -/
noncomputable def ketNone (m : ℕ) : QState (Option (BitVec m)) :=
  QState.basis (none : Option (BitVec m))

/-- The uniform superposition `|0̂⟩ = (1 / √(2 ^ m)) ∑_v |some v⟩` on `Option (BitVec m)`. -/
noncomputable def ketUniform (m : ℕ) : QState (Option (BitVec m)) :=
  WithLp.toLp 2 fun d =>
    match d with
    | none => 0
    | some _ => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)

/-- The Fourier basis vector `|û⟩ = (1 / √(2 ^ m)) ∑_v walshSign u v |some v⟩` on
`Option (BitVec m)`. -/
noncomputable def ketChar {m : ℕ} (u : BitVec m) : QState (Option (BitVec m)) :=
  WithLp.toLp 2 fun d =>
    match d with
    | none => 0
    | some v => ((walshSign u v / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)

/-- Inner product with `ketNone m` extracts the `none` amplitude. -/
private theorem inner_ketNone (m : ℕ) (φ : QState (Option (BitVec m))) :
    ⟪ketNone m, φ⟫_ℂ = φ none := by
  rw [QState.inner_eq_sum, Fintype.sum_option]
  simp [ketNone, QState.basis]

/-- Inner product with `ketUniform m` sums all `some` amplitudes divided by `√(2 ^ m)`. -/
private theorem inner_ketUniform (m : ℕ) (φ : QState (Option (BitVec m))) :
    ⟪ketUniform m, φ⟫_ℂ =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ v : BitVec m, φ (some v) := by
  rw [QState.inner_eq_sum, Fintype.sum_option, Finset.mul_sum]
  simp [ketUniform]

/-- Inner product with `ketChar u` computes the `u`-th Walsh–Hadamard coefficient of the `some`
amplitudes. -/
private theorem inner_ketChar {m : ℕ} (u : BitVec m) (φ : QState (Option (BitVec m))) :
    ⟪ketChar u, φ⟫_ℂ =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ v : BitVec m, (walshSign u v : ℂ) * φ (some v) := by
  rw [QState.inner_eq_sum, Fintype.sum_option, Finset.mul_sum]
  simp only [ketChar, map_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.conj_ofReal]
  have hdiv : (walshSign u v / Real.sqrt (2 ^ m : ℝ) : ℝ) =
      (1 / Real.sqrt (2 ^ m : ℝ)) * walshSign u v := by ring
  rw [hdiv, Complex.ofReal_mul, mul_assoc]

/-- `subsetProj T` annihilates `ketNone m`. -/
private theorem subsetProj_ketNone {m : ℕ} (T : Finset (BitVec m)) :
    subsetProj T (ketNone m) = 0 := by
  ext d
  cases d with
  | none => simp
  | some v => simp [ketNone, QState.basis]

/-- Norm of `ketNone m - ketUniform m` equals `√2`. -/
private theorem norm_ketNone_sub_ketUniform (m : ℕ) :
    ‖ketNone m - ketUniform m‖ = Real.sqrt 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖ketNone m - ketUniform m‖ ^ 2 = 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    have hnone : ‖(ketNone m - ketUniform m) none‖ ^ 2 = 1 := by
      change ‖ketNone m none - ketUniform m none‖ ^ 2 = 1
      simp [ketNone, ketUniform, QState.basis]
    have hsome : ∑ v : BitVec m, ‖(ketNone m - ketUniform m) (some v)‖ ^ 2 = 1 := by
      have hterm : ∀ v : BitVec m,
          ‖(ketNone m - ketUniform m) (some v)‖ ^ 2 = 1 / (2 ^ m : ℝ) := by
        intro v
        change ‖ketNone m (some v) - ketUniform m (some v)‖ ^ 2 = 1 / (2 ^ m : ℝ)
        have hk0 : ketNone m (some v) = 0 := by
          simp [ketNone, QState.basis, EuclideanSpace.single]
        rw [hk0, zero_sub, norm_neg]
        change ‖((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)‖ ^ 2 = 1 / (2 ^ m : ℝ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)),
          div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      field_simp [ne_of_gt hpos]
    rw [hnone, hsome]
    norm_num
  have hnn : 0 ≤ ‖ketNone m - ketUniform m‖ := norm_nonneg _
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- For any nonzero frequency `u ≠ 0`, `‖ketUniform m - ketChar u‖ = √2`. -/
private theorem norm_ketUniform_sub_ketChar {m : ℕ} {u : BitVec m} (hu : u ≠ 0) :
    ‖ketUniform m - ketChar u‖ = Real.sqrt 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖ketUniform m - ketChar u‖ ^ 2 = 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    have hnone : ‖(ketUniform m - ketChar u) none‖ ^ 2 = 0 := by
      change ‖ketUniform m none - ketChar u none‖ ^ 2 = 0
      simp [ketUniform, ketChar]
    have hsome : ∑ v : BitVec m, ‖(ketUniform m - ketChar u) (some v)‖ ^ 2 = 2 := by
      have hterm : ∀ v : BitVec m,
          ‖(ketUniform m - ketChar u) (some v)‖ ^ 2 =
            (2 - 2 * walshSign u v) / (2 ^ m : ℝ) := by
        intro v
        change ‖ketUniform m (some v) - ketChar u (some v)‖ ^ 2 =
          (2 - 2 * walshSign u v) / (2 ^ m : ℝ)
        simp only [ketUniform, ketChar]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hdiff : (1 / Real.sqrt (2 ^ m : ℝ) - walshSign u v / Real.sqrt (2 ^ m : ℝ)) ^ 2 =
            (1 - walshSign u v) ^ 2 / (2 ^ m : ℝ) := by
          rw [← sub_div, div_pow, Real.sq_sqrt (le_of_lt hpos)]
        rw [hdiff]
        have hsqw : (1 - walshSign u v) ^ 2 = 2 - 2 * walshSign u v := by
          have h1 := walshSign_mul_self u v
          nlinarith
        rw [hsqw]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_walshSign_eq u, ite_eq_right_iff.mpr (fun h => absurd h hu)]
      simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt hpos]
    rw [hnone, hsome, zero_add]
  have hnn : 0 ≤ ‖ketUniform m - ketChar u‖ := norm_nonneg _
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Projected norm of `ketUniform m` onto `T`: `‖subsetProj T (ketUniform m)‖ = √(|T| / 2 ^ m)`. -/
private theorem norm_subsetProj_ketUniform {m : ℕ} (T : Finset (BitVec m)) :
    ‖subsetProj T (ketUniform m)‖ = Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖subsetProj T (ketUniform m)‖ ^ 2 = (T.card : ℝ) / (2 ^ m : ℝ) := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    simp only [subsetProj_apply_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, subsetProj_apply_some]
    have hterm : ∀ v : BitVec m,
        ‖if v ∈ T then ketUniform m (some v) else 0‖ ^ 2 =
          if v ∈ T then 1 / (2 ^ m : ℝ) else 0 := by
      intro v
      by_cases hv : v ∈ T
      · simp only [hv, ↓reduceIte, ketUniform, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m))]
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
      · simp [hv]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ ‖subsetProj T (ketUniform m)‖ := norm_nonneg _
  have hrat_nn : 0 ≤ (T.card : ℝ) / (2 ^ m : ℝ) := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) ^ 2 = (T.card : ℝ) / (2 ^ m : ℝ) :=
    Real.sq_sqrt hrat_nn
  nlinarith

/-- Projected norm of `ketChar u` onto `T`: `‖subsetProj T (ketChar u)‖ = √(|T| / 2 ^ m)`. -/
private theorem norm_subsetProj_ketChar {m : ℕ} (T : Finset (BitVec m)) (u : BitVec m) :
    ‖subsetProj T (ketChar u)‖ = Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖subsetProj T (ketChar u)‖ ^ 2 = (T.card : ℝ) / (2 ^ m : ℝ) := by
    rw [QState.norm_sq_eq, Fintype.sum_option]
    simp only [subsetProj_apply_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, subsetProj_apply_some]
    have hterm : ∀ v : BitVec m,
        ‖if v ∈ T then ketChar u (some v) else 0‖ ^ 2 =
          if v ∈ T then 1 / (2 ^ m : ℝ) else 0 := by
      intro v
      by_cases hv : v ∈ T
      · simp only [hv, ↓reduceIte, ketChar, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_walshSign, abs_of_pos (sqrt_two_pow_pos m)]
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
      · simp [hv]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnn : 0 ≤ ‖subsetProj T (ketChar u)‖ := norm_nonneg _
  have hrat_nn : 0 ≤ (T.card : ℝ) / (2 ^ m : ℝ) := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) ^ 2 = (T.card : ℝ) / (2 ^ m : ℝ) :=
    Real.sq_sqrt hrat_nn
  nlinarith

/-- Diagonal phase component of `fourierFiberOp u`: zeroes `none` and multiplies `some v` by
`walshSign u v`. Commutes with every `subsetProj T`. -/
private noncomputable def diagPhase {m : ℕ} (u : BitVec m) :
    QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) where
  toFun φ := WithLp.toLp 2 fun d =>
    match d with
    | none => 0
    | some v => (walshSign u v : ℂ) * φ (some v)
  map_add' φ₁ φ₂ := by
    ext d
    cases d with
    | none => simp
    | some v =>
      change (walshSign u v : ℂ) * (φ₁ (some v) + φ₂ (some v)) =
        (walshSign u v : ℂ) * φ₁ (some v) + (walshSign u v : ℂ) * φ₂ (some v)
      ring
  map_smul' c φ := by
    ext d
    cases d with
    | none => simp
    | some v =>
      change (walshSign u v : ℂ) * (c * φ (some v)) = c * ((walshSign u v : ℂ) * φ (some v))
      ring

/-- `diagPhase u` commutes with `subsetProj T`. -/
private theorem subsetProj_diagPhase {m : ℕ} (T : Finset (BitVec m)) (u : BitVec m)
    (φ : QState (Option (BitVec m))) :
    subsetProj T (diagPhase u φ) = diagPhase u (subsetProj T φ) := by
  ext d
  cases d with
  | none => rfl
  | some v =>
    change (if v ∈ T then (walshSign u v : ℂ) * φ (some v) else 0) =
      (walshSign u v : ℂ) * (if v ∈ T then φ (some v) else 0)
    by_cases hv : v ∈ T <;> simp [hv]

/-- Rank-3 residual operator `R_u = fourierFiberOp u - diagPhase u` for `u ≠ 0`. -/
private noncomputable def lowRankOp {m : ℕ} (u : BitVec m) (φ : QState (Option (BitVec m))) :
    QState (Option (BitVec m)) :=
  ⟪ketNone m - ketUniform m, φ⟫_ℂ • ketChar u +
  ⟪ketChar u, φ⟫_ℂ • (ketNone m - ketUniform m) +
  ⟪ketUniform m, φ⟫_ℂ • ketUniform m

/-- For `u ≠ 0`, `fourierFiberOp u φ` decomposes exactly as `diagPhase u φ + lowRankOp u φ`. -/
private theorem fourierFiberOp_eq_diag_add_lowRank {m : ℕ} {u : BitVec m} (hu : u ≠ 0)
    (φ : QState (Option (BitVec m))) :
    fourierFiberOp u φ = diagPhase u φ + lowRankOp u φ := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : (1 / Real.sqrt (2 ^ m : ℝ)) * (1 / Real.sqrt (2 ^ m : ℝ)) = 1 / (2 ^ m : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]
  set S : ℂ := ∑ v : BitVec m, φ (some v)
  set A : ℂ := ∑ v : BitVec m, (walshSign u v : ℂ) * φ (some v)
  set η : QState (Option (BitVec m)) := phaseLocalFiber u (stdDecompLocal m φ)
  have hS_eta : ∑ v : BitVec m, η (some v) = A := by
    have hterm : ∀ v : BitVec m,
        η (some v) = (walshSign u v : ℂ) * φ (some v) -
          (walshSign u v : ℂ) * (((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * S) +
          (walshSign u v : ℂ) * (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none) := by
      intro v
      change (walshSign u v : ℂ) * stdDecompLocal m φ (some v) = _
      rw [stdDecompLocal_apply_some]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sum_walshSign_complex_eq u, ite_eq_right_iff.mpr (fun h => absurd h hu)]
    simp [A]
  have heta_none : η none = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * S := by
    change stdDecompLocal m φ none = _
    exact stdDecompLocal_apply_none m φ
  ext d
  cases d with
  | none =>
    change stdDecompLocal m η none =
      diagPhase u φ none +
        (⟪ketNone m - ketUniform m, φ⟫_ℂ * ketChar u none +
          ⟪ketChar u, φ⟫_ℂ * (ketNone m none - ketUniform m none) +
          ⟪ketUniform m, φ⟫_ℂ * ketUniform m none)
    rw [stdDecompLocal_apply_none, hS_eta, inner_ketChar]
    simp [diagPhase, ketChar, ketNone, ketUniform, QState.basis, A]
  | some v =>
    change stdDecompLocal m η (some v) =
      diagPhase u φ (some v) +
        (⟪ketNone m - ketUniform m, φ⟫_ℂ * ketChar u (some v) +
          ⟪ketChar u, φ⟫_ℂ * (ketNone m (some v) - ketUniform m (some v)) +
          ⟪ketUniform m, φ⟫_ℂ * ketUniform m (some v))
    rw [stdDecompLocal_apply_some, hS_eta, heta_none, inner_sub_left, inner_ketNone,
      inner_ketUniform, inner_ketChar]
    have heta_v : η (some v) = (walshSign u v : ℂ) *
        (φ (some v) - ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) * S +
          ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * φ none) := by
      change (walshSign u v : ℂ) * stdDecompLocal m φ (some v) = _
      rw [stdDecompLocal_apply_some]
    have hk0 : ketNone m (some v) = 0 := by
      simp [ketNone, QState.basis, EuclideanSpace.single]
    have hdiag : diagPhase u φ (some v) = (walshSign u v : ℂ) * φ (some v) := rfl
    have hchar : ketChar u (some v) =
        (walshSign u v : ℂ) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := by
      change ((walshSign u v / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    have hunif : ketUniform m (some v) = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := rfl
    have hsqC : ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) =
        ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsq]
    rw [heta_v, hk0, hdiag, hchar, hunif]
    linear_combination ((walshSign u v : ℂ) * S + A) * hsqC

/-- Bound `‖subsetProj T (lowRankOp u φ)‖ ≤ 2 * √2 * √(|T| / 2 ^ m) * ‖φ‖` for `u ≠ 0`. -/
private theorem norm_subsetProj_lowRankOp_le {m : ℕ} (T : Finset (BitVec m)) {u : BitVec m}
    (hu : u ≠ 0) (φ : QState (Option (BitVec m))) :
    ‖subsetProj T (lowRankOp u φ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
  have hrew : subsetProj T (lowRankOp u φ) =
      ⟪ketNone m - ketUniform m, φ⟫_ℂ • subsetProj T (ketChar u) +
      ⟪ketUniform m - ketChar u, φ⟫_ℂ • subsetProj T (ketUniform m) := by
    simp only [lowRankOp, map_add, map_sub, map_smul, subsetProj_ketNone, zero_sub, smul_neg,
      inner_sub_left, sub_smul]
    abel
  rw [hrew]
  calc
    ‖⟪ketNone m - ketUniform m, φ⟫_ℂ • subsetProj T (ketChar u) +
        ⟪ketUniform m - ketChar u, φ⟫_ℂ • subsetProj T (ketUniform m)‖
        ≤ ‖⟪ketNone m - ketUniform m, φ⟫_ℂ • subsetProj T (ketChar u)‖ +
          ‖⟪ketUniform m - ketChar u, φ⟫_ℂ • subsetProj T (ketUniform m)‖ :=
            norm_add_le _ _
    _ = ‖⟪ketNone m - ketUniform m, φ⟫_ℂ‖ * ‖subsetProj T (ketChar u)‖ +
        ‖⟪ketUniform m - ketChar u, φ⟫_ℂ‖ * ‖subsetProj T (ketUniform m)‖ := by
            simp only [norm_smul]
    _ ≤ (‖ketNone m - ketUniform m‖ * ‖φ‖) * ‖subsetProj T (ketChar u)‖ +
        (‖ketUniform m - ketChar u‖ * ‖φ‖) * ‖subsetProj T (ketUniform m)‖ := by
            gcongr <;> exact norm_inner_le_norm _ _
    _ = 2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
            rw [norm_ketNone_sub_ketUniform, norm_ketUniform_sub_ketChar hu,
              norm_subsetProj_ketChar, norm_subsetProj_ketUniform]
            ring

/-- Bound `‖lowRankOp u (subsetProj T φ)‖ ≤ 2 * √2 * √(|T| / 2 ^ m) * ‖φ‖` for `u ≠ 0`. -/
private theorem norm_lowRankOp_subsetProj_le {m : ℕ} (T : Finset (BitVec m)) {u : BitVec m}
    (hu : u ≠ 0) (φ : QState (Option (BitVec m))) :
    ‖lowRankOp u (subsetProj T φ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
  have hP := subsetProj_isProj T
  have hnone : ⟪ketNone m, subsetProj T φ⟫_ℂ = 0 := by
    rw [inner_ketNone, subsetProj_apply_none]
  have hrew : lowRankOp u (subsetProj T φ) =
      ⟪subsetProj T (ketChar u), φ⟫_ℂ • (ketNone m - ketUniform m) +
      ⟪subsetProj T (ketUniform m), φ⟫_ℂ • (ketUniform m - ketChar u) := by
    simp only [lowRankOp, inner_sub_left, hnone, zero_sub, neg_smul, smul_sub]
    rw [← hP.selfAdjoint (ketChar u) φ, ← hP.selfAdjoint (ketUniform m) φ]
    abel
  rw [hrew]
  calc
    ‖⟪subsetProj T (ketChar u), φ⟫_ℂ • (ketNone m - ketUniform m) +
        ⟪subsetProj T (ketUniform m), φ⟫_ℂ • (ketUniform m - ketChar u)‖
        ≤ ‖⟪subsetProj T (ketChar u), φ⟫_ℂ • (ketNone m - ketUniform m)‖ +
          ‖⟪subsetProj T (ketUniform m), φ⟫_ℂ • (ketUniform m - ketChar u)‖ :=
            norm_add_le _ _
    _ = ‖⟪subsetProj T (ketChar u), φ⟫_ℂ‖ * ‖ketNone m - ketUniform m‖ +
        ‖⟪subsetProj T (ketUniform m), φ⟫_ℂ‖ * ‖ketUniform m - ketChar u‖ := by
            simp only [norm_smul]
    _ ≤ (‖subsetProj T (ketChar u)‖ * ‖φ‖) * ‖ketNone m - ketUniform m‖ +
        (‖subsetProj T (ketUniform m)‖ * ‖φ‖) * ‖ketUniform m - ketChar u‖ := by
            gcongr <;> exact norm_inner_le_norm _ _
    _ = 2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ := by
            rw [norm_ketNone_sub_ketUniform, norm_ketUniform_sub_ketChar hu,
              norm_subsetProj_ketChar, norm_subsetProj_ketUniform]
            ring

/-- **Local Fourier-fiber commutator squared-norm bound.** For every frequency `u : BitVec m` and
subset `T : Finset (BitVec m)`,
`‖[subsetProj T, fourierFiberOp u] φ‖ ^ 2 ≤ 8 * (|T| / 2 ^ m) * ‖φ‖ ^ 2`. -/
theorem norm_sq_comm_subsetProj_fourierFiberOp {m : ℕ} (T : Finset (BitVec m)) (u : BitVec m)
    (φ : QState (Option (BitVec m))) :
    ‖subsetProj T (fourierFiberOp u φ) - fourierFiberOp u (subsetProj T φ)‖ ^ 2 ≤
      8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    rw [fourierFiberOp_zero]
    simp only [LinearMap.id_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · set P := subsetProj T
    set K := fourierFiberOp u
    have hP : IsProj P := subsetProj_isProj T
    set c := P (K φ) - K (P φ)
    -- Apply Pythagoras to `c`: `P c = P (K (φ - P φ))` and `c - P c = -(I - P) (K (P φ))`.
    have hPc : P c = P (lowRankOp u (φ - P φ)) := by
      have h1 : P c = P (K (φ - P φ)) := by
        simp only [c, map_sub, hP.idem]
      rw [h1, fourierFiberOp_eq_diag_add_lowRank hu, map_add, subsetProj_diagPhase]
      have hzero : P (φ - P φ) = 0 := by rw [map_sub, hP.idem, sub_self]
      rw [hzero, map_zero, zero_add]
    set Q : QState (Option (BitVec m)) →ₗ[ℂ] QState (Option (BitVec m)) := LinearMap.id - P
    have hQc : c - P c = -(Q (lowRankOp u (P φ))) := by
      have h1 : c - P c = -(Q (K (P φ))) := by
        simp only [c, Q, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hP.idem]
        abel
      rw [h1, fourierFiberOp_eq_diag_add_lowRank hu, map_add]
      have hzero : Q (diagPhase u (P φ)) = 0 := by
        simp only [Q, LinearMap.sub_apply, LinearMap.id_apply, P, subsetProj_diagPhase,
          (subsetProj_isProj T).idem, sub_self]
      rw [hzero, zero_add]
    have hpyth : ‖c‖ ^ 2 = ‖P c‖ ^ 2 + ‖c - P c‖ ^ 2 := hP.pythagoras c
    have hr_nn : 0 ≤ (T.card : ℝ) / (2 ^ m : ℝ) := by positivity
    have hconst_sq :
        (2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ))) ^ 2 =
          8 * ((T.card : ℝ) / (2 ^ m : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hr_nn]
      ring
    have hterm1 : ‖P c‖ ^ 2 ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ - P φ‖ ^ 2 := by
      rw [hPc]
      have hle := norm_subsetProj_lowRankOp_le T hu (φ - P φ)
      have hsq : ‖P (lowRankOp u (φ - P φ))‖ ^ 2 ≤
          (2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ - P φ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [mul_pow, hconst_sq] at hsq
      exact hsq
    have hterm2 : ‖c - P c‖ ^ 2 ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖P φ‖ ^ 2 := by
      rw [hQc, norm_neg]
      have hle1 : ‖Q (lowRankOp u (P φ))‖ ≤ ‖lowRankOp u (P φ)‖ :=
        hP.compl.norm_le _
      have hle2 : ‖lowRankOp u (P φ)‖ ≤
          2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖P φ‖ := by
        have h := norm_lowRankOp_subsetProj_le T hu (P φ)
        simpa [P, hP.idem] using h
      have hle := hle1.trans hle2
      have hsq : ‖Q (lowRankOp u (P φ))‖ ^ 2 ≤
          (2 * Real.sqrt 2 * Real.sqrt ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖P φ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      rw [mul_pow, hconst_sq] at hsq
      exact hsq
    calc
      ‖c‖ ^ 2 = ‖P c‖ ^ 2 + ‖c - P c‖ ^ 2 := hpyth
      _ ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ - P φ‖ ^ 2 +
          8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖P φ‖ ^ 2 := add_le_add hterm1 hterm2
      _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * (‖P φ‖ ^ 2 + ‖φ - P φ‖ ^ 2) := by ring
      _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by rw [← hP.pythagoras φ]

/-- Lift `subsetProj T` to the second coordinate of `BitVec m × Option (BitVec m)`. -/
def subsetProjPair {m : ℕ} (T : Finset (BitVec m)) :
    QState (BitVec m × Option (BitVec m)) →ₗ[ℂ] QState (BitVec m × Option (BitVec m)) :=
  coordProj {p : BitVec m × Option (BitVec m) | inSubsetOpt T p.2}

/-- `subsetProjPair T` commutes with `whtPair m` because they act on separate tensor factors. -/
private theorem whtPair_subsetProjPair {m : ℕ} (T : Finset (BitVec m))
    (ψ : QState (BitVec m × Option (BitVec m))) :
    whtPair m (subsetProjPair T ψ) = subsetProjPair T (whtPair m ψ) := by
  ext ⟨u, d⟩
  simp only [whtPair_apply, subsetProjPair, coordProj_apply, Set.mem_ofPred_eq]
  by_cases hd : inSubsetOpt T d <;> simp [hd]

/-- **Local pair commutator squared-norm bound.** On `QState (BitVec m × Option (BitVec m))`,
`‖[subsetProjPair T, compOLocal m] ψ‖ ^ 2 ≤ 8 * (|T| / 2 ^ m) * ‖ψ‖ ^ 2`. -/
theorem norm_sq_comm_subsetProjPair_compOLocal {m : ℕ} (T : Finset (BitVec m))
    (ψ : QState (BitVec m × Option (BitVec m))) :
    ‖subsetProjPair T (compOLocal m ψ) - compOLocal m (subsetProjPair T ψ)‖ ^ 2 ≤
      8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
  -- Conjugate by the unitary `whtPair m` and sum the fiber bounds over `u : BitVec m`.
  have hunit := (whtPair_isUnitary m).norm_sq_eq
    (subsetProjPair T (compOLocal m ψ) - compOLocal m (subsetProjPair T ψ))
  rw [← hunit, map_sub, whtPair_subsetProjPair]
  rw [QState.norm_sq_eq, Fintype.sum_prod_type]
  have hfiber : ∀ u : BitVec m,
      ∑ d : Option (BitVec m),
          ‖(subsetProjPair T (whtPair m (compOLocal m ψ)) -
            whtPair m (compOLocal m (subsetProjPair T ψ))) (u, d)‖ ^ 2
        = ‖subsetProj T (fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) -
            fourierFiberOp u (subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')))‖ ^ 2 := by
    intro u
    rw [QState.norm_sq_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 2
    change subsetProjPair T (whtPair m (compOLocal m ψ)) (u, d) -
        whtPair m (compOLocal m (subsetProjPair T ψ)) (u, d) =
      subsetProj T (fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) d -
        fourierFiberOp u (subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) d
    have h1 : subsetProjPair T (whtPair m (compOLocal m ψ)) (u, d) =
        subsetProj T (fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) d := by
      simp only [subsetProjPair, subsetProj, coordProj_apply, Set.mem_ofPred_eq]
      by_cases hd : inSubsetOpt T d
      · simp only [hd, ↓reduceIte]
        exact whtPair_compOLocal_apply m ψ u d
      · simp [hd]
    have h2 : whtPair m (compOLocal m (subsetProjPair T ψ)) (u, d) =
        fourierFiberOp u (subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) d := by
      rw [whtPair_compOLocal_apply]
      have harg : (WithLp.toLp 2 fun d' => whtPair m (subsetProjPair T ψ) (u, d')) =
          subsetProj T (WithLp.toLp 2 fun d'' => whtPair m ψ (u, d'')) := by
        ext d'
        change whtPair m (subsetProjPair T ψ) (u, d') =
          subsetProj T (WithLp.toLp 2 fun d'' => whtPair m ψ (u, d'')) d'
        rw [whtPair_subsetProjPair]
        simp [subsetProjPair, subsetProj]
      rw [harg]
    rw [h1, h2]
  simp_rw [hfiber]
  calc
    ∑ u : BitVec m,
        ‖subsetProj T (fourierFiberOp u (WithLp.toLp 2 fun d' => whtPair m ψ (u, d'))) -
          fourierFiberOp u (subsetProj T (WithLp.toLp 2 fun d' => whtPair m ψ (u, d')))‖ ^ 2
        ≤ ∑ u : BitVec m,
            8 * ((T.card : ℝ) / (2 ^ m : ℝ)) *
              ‖(WithLp.toLp 2 fun d' => whtPair m ψ (u, d') : QState (Option (BitVec m)))‖ ^ 2 := by
          refine Finset.sum_le_sum fun u _ =>
            norm_sq_comm_subsetProj_fourierFiberOp T u _
    _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖whtPair m ψ‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          rw [QState.norm_sq_eq, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => QState.norm_sq_eq _
    _ = 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
          rw [(whtPair_isUnitary m).norm_sq_eq]

/-! ## Global compressed oracle `compO`, standard purified oracle `stdO`, and `decompAll` -/

/-- Global compressed-oracle query operator on `QState (X × BitVec m × Z × DB X m)`: holds
`(x, z, D|_{X \ {x}})` fixed and applies `compOLocal m` to `(y, D x)`. -/
noncomputable def compO {X Z : Type*} [DecidableEq X] (m : ℕ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    let x := t.1
    let y := t.2.1
    let z := t.2.2.1
    let D := t.2.2.2
    compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    change compOLocal m (WithLp.toLp 2 fun p =>
        ψ (x, p.1, z, Function.update D x p.2) + φ (x, p.1, z, Function.update D x p.2)) (y, D x) =
      compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) +
      compOLocal m (WithLp.toLp 2 fun p => φ (x, p.1, z, Function.update D x p.2)) (y, D x)
    have hadd : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          ψ (x, p.1, z, Function.update D x p.2) + φ (x, p.1, z, Function.update D x p.2)) =
        (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) +
        (WithLp.toLp 2 fun p => φ (x, p.1, z, Function.update D x p.2)) := rfl
    rw [hadd, map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    change compOLocal m (WithLp.toLp 2 fun p =>
        c * ψ (x, p.1, z, Function.update D x p.2)) (y, D x) =
      c * compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x)
    have hsmul : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
          c * ψ (x, p.1, z, Function.update D x p.2)) =
        c • (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) := rfl
    rw [hsmul, map_smul]
    rfl

/-- Coordinate formula for `compO m` on a merged database `dbMerge x D_rest d`. -/
theorem compO_apply_merge {X Z : Type*} [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    compO m ψ (x, y, z, dbMerge x D_rest d) =
      compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2)) (y, d) := by
  change compOLocal m
    (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update (dbMerge x D_rest d) x p.2))
    (y, dbMerge x D_rest d x) = _
  simp only [update_dbMerge, dbMerge_self]

/-- **Unitarity of the global compressed oracle `compO m`.** Follows directly from the
block-diagonal unitarity of `compOLocal m` on each `(x, z, D|_{X \ {x}})` fiber. -/
theorem compO_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ) :
    IsUnitary (compO (X := X) (Z := Z) m) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  -- Split `(x, y, z, D)` into `x`, `z`, `D_rest`, and `(y, d)`.
  have hreidx : ∀ F : X × BitVec m × Z × DB X m → ℂ,
      ∑ t : X × BitVec m × Z × DB X m, F t =
        ∑ x : X, ∑ z : Z, ∑ D_rest : DBRest X m x,
          ∑ p : BitVec m × Option (BitVec m), F (x, p.1, z, dbMerge x D_rest p.2) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsplit : ∀ y : BitVec m,
        ∑ D : DB X m, F (x, y, z, D) =
          ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m), F (x, y, z, dbMerge x D_rest d) := by
      intro y
      calc
        ∑ D : DB X m, F (x, y, z, D)
            = ∑ p : DBRest X m x × Option (BitVec m), F (x, y, z, dbMerge x p.1 p.2) :=
              (Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl).symm
        _ = ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m), F (x, y, z, dbMerge x D_rest d) :=
              Fintype.sum_prod_type _
    simp_rw [hsplit]
    rw [Finset.sum_comm]
  rw [hreidx, hreidx]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun D_rest _ => ?_
  have hloc := compOLocal_isUnitary m
    (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2))
    (WithLp.toLp 2 fun p => φ (x, p.1, z, dbMerge x D_rest p.2))
  simp only [QState.inner_eq_sum] at hloc
  convert hloc using 2 with p
  rw [compO_apply_merge, compO_apply_merge]

/-- The standard purified XOR oracle `stdO m` on `QState (X × BitVec m × Z × DB X m)`: XORs `y`
with `v` when `D x = some v`, and leaves `y` unchanged when `D x = none`. -/
def stdO {X Z : Type*} (m : ℕ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    match t.2.2.2 t.1 with
    | none => ψ t
    | some v => ψ (t.1, t.2.1 ^^^ v, t.2.2.1, t.2.2.2)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    cases h : D x <;> simp [h]
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    cases h : D x <;> simp [h]

/-- Coordinate formula for `stdO m` on a merged database `dbMerge x D_rest d`. -/
theorem stdO_apply_merge {X Z : Type*} [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z)
    (D_rest : DBRest X m x) (d : Option (BitVec m)) :
    stdO m ψ (x, y, z, dbMerge x D_rest d) =
      xorLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2)) (y, d) := by
  change (match dbMerge x D_rest d x with
    | none => ψ (x, y, z, dbMerge x D_rest d)
    | some v => ψ (x, y ^^^ v, z, dbMerge x D_rest d)) = _
  rw [dbMerge_self]
  cases d <;> rfl

/-- Tensor-product decompression operator `DecompAll := ⨂_{x : X} stdDecompLocal` on
`QState (DB X m)`, defined directly by its product matrix `∏ x, stdDecompMat m (D x) (D' x)`. -/
noncomputable def decompAll {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    QState (DB X m) →ₗ[ℂ] QState (DB X m) where
  toFun ψ := WithLp.toLp 2 fun D =>
    ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ D'
  map_add' ψ φ := by
    ext D
    change ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * (ψ D' + φ D') =
      (∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ D') +
      (∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * φ D')
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D' _ => by ring
  map_smul' c ψ := by
    ext D
    change ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * (c * ψ D') =
      c * ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ D'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D' _ => by ring

/-- Coordinate formula for `decompAll m`. -/
theorem decompAll_apply {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (ψ : QState (DB X m))
    (D : DB X m) :
    decompAll m ψ D = ∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * ψ D' := rfl

/-- `decompAll m` is self-adjoint because `stdDecompMat` is real and symmetric. -/
theorem decompAll_selfAdjoint {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ φ : QState (DB X m)) :
    ⟪decompAll m ψ, φ⟫_ℂ = ⟪ψ, decompAll m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum, decompAll_apply, map_sum, map_mul, map_prod, star_stdDecompMat]
  calc
    ∑ D : DB X m,
        (∑ D' : DB X m, (∏ x : X, stdDecompMat m (D x) (D' x)) * starRingEnd ℂ (ψ D')) * φ D
        = ∑ D : DB X m, ∑ D' : DB X m,
            (∏ x : X, stdDecompMat m (D x) (D' x)) * starRingEnd ℂ (ψ D') * φ D := by
            refine Finset.sum_congr rfl fun D _ => Finset.sum_mul _ _ _
    _ = ∑ D' : DB X m, ∑ D : DB X m,
            starRingEnd ℂ (ψ D') * ((∏ x : X, stdDecompMat m (D' x) (D x)) * φ D) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun D' _ => Finset.sum_congr rfl fun D _ => ?_
            have hsymm : (∏ x : X, stdDecompMat m (D x) (D' x)) =
                ∏ x : X, stdDecompMat m (D' x) (D x) :=
              Finset.prod_congr rfl fun x _ => stdDecompMat_symm m (D x) (D' x)
            rw [hsymm]
            ring
    _ = ∑ D' : DB X m,
          starRingEnd ℂ (ψ D') *
            ∑ D : DB X m, (∏ x : X, stdDecompMat m (D' x) (D x)) * φ D := by
            refine Finset.sum_congr rfl fun D' _ => (Finset.mul_sum _ _ _).symm

/-- Applying `decompAll m` twice recovers the original database state. -/
theorem decompAll_apply_self {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (DB X m)) :
    decompAll m (decompAll m ψ) = ψ := by
  ext D₁
  simp only [decompAll_apply]
  calc
    ∑ D : DB X m, (∏ x : X, stdDecompMat m (D₁ x) (D x)) *
        ∑ D₂ : DB X m, (∏ x : X, stdDecompMat m (D x) (D₂ x)) * ψ D₂
        = ∑ D₂ : DB X m,
            (∑ D : DB X m, ∏ x : X, stdDecompMat m (D₁ x) (D x) * stdDecompMat m (D x) (D₂ x)) *
              ψ D₂ := by
            have hstep : ∀ D : DB X m,
                (∏ x : X, stdDecompMat m (D₁ x) (D x)) *
                  ∑ D₂ : DB X m, (∏ x : X, stdDecompMat m (D x) (D₂ x)) * ψ D₂ =
                ∑ D₂ : DB X m,
                  (∏ x : X, stdDecompMat m (D₁ x) (D x) * stdDecompMat m (D x) (D₂ x)) * ψ D₂ := by
              intro D
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun D₂ _ => ?_
              rw [Finset.prod_mul_distrib, mul_assoc]
            simp_rw [hstep]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun D₂ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ D₂ : DB X m, (if D₁ = D₂ then (1 : ℂ) else 0) * ψ D₂ := by
            refine Finset.sum_congr rfl fun D₂ _ => ?_
            congr 1
            rw [← Fintype.prod_sum
              (fun x d => stdDecompMat m (D₁ x) d * stdDecompMat m d (D₂ x))]
            simp_rw [stdDecompMat_mul_self]
            by_cases h : D₁ = D₂
            · subst h; simp
            · simp only [h, ↓reduceIte]
              have hex : ∃ x : X, D₁ x ≠ D₂ x := by
                by_contra hall
                push Not at hall
                exact h (funext hall)
              rcases hex with ⟨x, hx⟩
              exact Finset.prod_eq_zero (Finset.mem_univ x)
                (ite_eq_right_iff.mpr fun h' => absurd h' hx)
    _ = ψ D₁ := by
            rw [Finset.sum_eq_single D₁]
            · simp
            · intro D₂ _ hne
              have hne' : D₁ ≠ D₂ := hne.symm
              simp [hne']
            · intro hmem
              exact absurd (Finset.mem_univ D₁) hmem

/-- `decompAll m` is unitary on `QState (DB X m)`. -/
theorem decompAll_isUnitary {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    IsUnitary (decompAll (X := X) m) := by
  intro ψ φ
  rw [decompAll_selfAdjoint, decompAll_apply_self]

/-- **Purification of the empty database.** `decompAll m |emptyDB⟩` vanishes on every database
with any `none` entry and assigns amplitude `1 / √(Fintype.card (X → BitVec m))` to every total
function table `fun x => some (H x)`. -/
theorem decompAll_emptyDB_apply {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (D : DB X m) :
    decompAll m (QState.basis (emptyDB X m)) D =
      if ∀ x : X, (D x).isSome then
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [decompAll_apply, Finset.sum_eq_single (emptyDB X m)]
  · simp only [QState.basis, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]
    by_cases htot : ∀ x : X, (D x).isSome
    · rw [ite_eq_left_iff.mpr fun h => absurd htot h]
      have hterm : ∀ x : X,
          stdDecompMat m (D x) (emptyDB X m x) =
            ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := by
        intro x
        cases hx : D x with
        | none =>
          have h := htot x
          simp [hx] at h
        | some y =>
          simp [emptyDB, stdDecompMat]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
      rw [← Complex.ofReal_pow]
      congr 1
      have hcard : (Fintype.card (X → BitVec m) : ℝ) = ((2 ^ m : ℝ)) ^ Fintype.card X := by
        rw [Fintype.card_fun, card_bitVec]
        push_cast
        rfl
      have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((2 ^ m : ℝ) ^ n) = (Real.sqrt (2 ^ m : ℝ)) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
      rw [hcard, hsqrt_pow, one_div_pow]
    · simp only [htot, ↓reduceIte]
      push Not at htot
      rcases htot with ⟨x, hx⟩
      have hxnone : D x = none := by
        cases hdx : D x with
        | none => rfl
        | some _ => simp [hdx] at hx
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [emptyDB, hxnone, stdDecompMat])
  · intro D' _ hne
    have hne' : emptyDB X m ≠ D' := hne.symm
    simp [QState.basis, hne']
  · intro hmem
    exact absurd (Finset.mem_univ (emptyDB X m)) hmem

/-- Lift `decompAll m` to act on the `DB X m` register of `QState (X × BitVec m × Z × DB X m)`. -/
noncomputable def decompAllLift {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    ∑ D' : DB X m, (∏ x : X, stdDecompMat m (t.2.2.2 x) (D' x)) * ψ (t.1, t.2.1, t.2.2.1, D')
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    change ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) *
        (ψ (x, y, z, D') + φ (x, y, z, D')) =
      (∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) * ψ (x, y, z, D')) +
      (∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) * φ (x, y, z, D'))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D' _ => by ring
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    change ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) *
        (c * ψ (x, y, z, D')) =
      c * ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) * ψ (x, y, z, D')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D' _ => by ring

/-- Coordinate formula for `decompAllLift m`. -/
theorem decompAllLift_apply {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z) (D : DB X m) :
    decompAllLift m ψ (x, y, z, D) =
      ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) * ψ (x, y, z, D') := rfl

/-- `decompAllLift m` is unitary as a fiberwise sum of `decompAll m` blocks. -/
theorem decompAllLift_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ) :
    IsUnitary (decompAllLift (X := X) (Z := Z) m) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h := decompAll_isUnitary (X := X) m
    (WithLp.toLp 2 fun D => ψ (x, y, z, D)) (WithLp.toLp 2 fun D => φ (x, y, z, D))
  simpa [QState.inner_eq_sum, decompAllLift_apply, decompAll_apply] using h

/-- Factor the database product kernel at a single coordinate `x`: splitting `D` and `D'` via
`dbMerge x` separates `stdDecompMat m d d'` from the product over `{x' // x' ≠ x}`. -/
private theorem prod_stdDecompMat_split {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (x : X) (D_rest D'_rest : DBRest X m x) (d d' : Option (BitVec m)) :
    (∏ x' : X, stdDecompMat m (dbMerge x D_rest d x') (dbMerge x D'_rest d' x')) =
      stdDecompMat m d d' *
        ∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  simp only [dbMerge_self]
  congr 1
  refine Finset.prod_bij (fun x' hx' => ⟨x', (Finset.mem_erase.mp hx').1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
    (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
    (fun x' hx' => by
      have hne : x' ≠ x := (Finset.mem_erase.mp hx').1
      simp [dbMerge_ne hne])

/-- **Exact intertwining between compressed and standard purified oracles.** Applying
`decompAllLift m` after `compO m` equals applying `stdO m` after `decompAllLift m` on every
quantum state. -/
theorem decompAllLift_compO {X Z : Type*} [Fintype X] [DecidableEq X] (m : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompAllLift m (compO m ψ) = stdO m (decompAllLift m ψ) := by
  ext ⟨x, y, z, D⟩
  -- Rewrite `D` as `dbMerge x D_rest d`.
  obtain ⟨⟨D_rest, d⟩, rfl⟩ := (dbSplitEquiv m x).symm.surjective D
  change decompAllLift m (compO m ψ) (x, y, z, dbMerge x D_rest d) =
    stdO m (decompAllLift m ψ) (x, y, z, dbMerge x D_rest d)
  rw [decompAllLift_apply, stdO_apply_merge]
  -- Reindex `∑ D'` into `∑ D'_rest, ∑ d'` via `dbSplitEquiv m x`.
  have hsum_split : ∀ F : DB X m → ℂ,
      ∑ D' : DB X m, F D' =
        ∑ D'_rest : DBRest X m x, ∑ d' : Option (BitVec m), F (dbMerge x D'_rest d') := by
    intro F
    calc
      ∑ D' : DB X m, F D'
          = ∑ p : DBRest X m x × Option (BitVec m), F (dbMerge x p.1 p.2) :=
            (Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl).symm
      _ = ∑ D'_rest : DBRest X m x, ∑ d' : Option (BitVec m), F (dbMerge x D'_rest d') :=
            Fintype.sum_prod_type _
  rw [hsum_split]
  -- Simplify LHS: `decompLocalPair` cancels the outer `decompLocalPair` of `compOLocal`.
  have hlhs :
      ∑ D'_rest : DBRest X m x, ∑ d' : Option (BitVec m),
          (∏ x' : X, stdDecompMat m (dbMerge x D_rest d x') (dbMerge x D'_rest d' x')) *
            compO m ψ (x, y, z, dbMerge x D'_rest d')
        = ∑ D'_rest : DBRest X m x,
            (∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
              (xorLocal m (decompLocalPair m
                (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2))) (y, d)) := by
    refine Finset.sum_congr rfl fun D'_rest _ => ?_
    simp_rw [prod_stdDecompMat_split, compO_apply_merge]
    calc
      ∑ d' : Option (BitVec m),
          (stdDecompMat m d d' *
            ∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
            compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2)) (y, d')
          = (∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
              ∑ d' : Option (BitVec m), stdDecompMat m d d' *
                compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2)) (y, d') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d' _ => by ring
      _ = (∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
            (decompLocalPair m (compOLocal m
              (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2))) (y, d)) := rfl
      _ = (∏ u : {x' : X // x' ≠ x}, stdDecompMat m (D_rest u) (D'_rest u)) *
            (xorLocal m (decompLocalPair m
              (WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D'_rest p.2))) (y, d)) := by
            congr 1
            simp only [compOLocal, LinearMap.comp_apply]
            rw [decompLocalPair_apply_self]
  rw [hlhs]
  -- Simplify RHS: expand `xorLocal` on `d = none` and `d = some v`.
  cases d with
  | none =>
    simp only [xorLocal_apply_none, decompLocalPair_apply, decompAllLift_apply]
    rw [hsum_split]
    refine Finset.sum_congr rfl fun D'_rest _ => ?_
    simp_rw [prod_stdDecompMat_split]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => by ring
  | some v =>
    simp only [xorLocal_apply_some, decompLocalPair_apply, decompAllLift_apply]
    rw [hsum_split]
    refine Finset.sum_congr rfl fun D'_rest _ => ?_
    simp_rw [prod_stdDecompMat_split]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d' _ => by ring

/-! ## Database-size support invariant -/

/-- A state `ψ` on `X × BitVec m × Z × DB X m` is supported on databases of size at most `k` if
every basis amplitude with `k < dbSize D` vanishes. -/
def dbSupportLe {X Z : Type*} [Fintype X] {m : ℕ} (k : ℕ)
    (ψ : QState (X × BitVec m × Z × DB X m)) : Prop :=
  ∀ x y z D, k < dbSize D → ψ (x, y, z, D) = 0

/-- One compressed-oracle query increases the database-size support bound by at most `1`. -/
theorem compO_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ} {k : ℕ}
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe k ψ) :
    dbSupportLe (k + 1) (compO m ψ) := by
  intro x y z D hD
  -- Every term in the local fiber at `(x, z, D|_{X \ {x}})` has `dbSize > k`, so the fiber is `0`.
  have hzero : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
      ψ (x, p.1, z, Function.update D x p.2)) = 0 := by
    ext ⟨y', d'⟩
    have hle : dbSize D ≤ dbSize (Function.update D x d') + 1 := by
      have hupd : D = Function.update (Function.update D x d') x (D x) := by
        funext x'
        by_cases h : x' = x
        · subst h; simp
        · simp [Function.update_of_ne h]
      conv_lhs => rw [hupd]
      exact dbSize_update_le _ _ _
    have hk : k < dbSize (Function.update D x d') := by omega
    exact hψ x y' z (Function.update D x d') hk
  change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) = 0
  rw [hzero, map_zero]
  rfl

/-! ## General fiberwise commutator bound and instantiations -/

/-- Lift a database predicate `P : DB X m → Prop` to an orthogonal coordinate projector on
`QState (X × BitVec m × Z × DB X m)`. -/
def dbPropProj {X Z : Type*} {m : ℕ} (P : DB X m → Prop) [DecidablePred P] :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  coordProj {t : X × BitVec m × Z × DB X m | P t.2.2.2}

/-- `dbPropProj P` is an orthogonal projector. -/
theorem dbPropProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (P : DB X m → Prop) [DecidablePred P] :
    IsProj (dbPropProj (X := X) (Z := Z) (m := m) P) :=
  coordProj_isProj _

/-- **General fiberwise commutator bound.** If on every `(x, z, D_rest)` fiber where `ψ` is
nonzero, the database predicate `P (dbMerge x D_rest d)` is either constant in `d` or equivalent
to `d = some v` for `v` in a finset `T` of size at most `Γ`, then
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
  have hsq :
      ‖dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)‖ ^ 2 ≤
        8 * ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
    -- Reindex `‖·‖ ^ 2` across `(x, z, D_rest)` fibers and bound each fiber.
    have hreidx : ∀ F : X × BitVec m × Z × DB X m → ℝ,
        ∑ t : X × BitVec m × Z × DB X m, F t =
          ∑ x : X, ∑ z : Z, ∑ D_rest : DBRest X m x,
            ∑ p : BitVec m × Option (BitVec m), F (x, p.1, z, dbMerge x D_rest p.2) := by
      intro F
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsplit : ∀ y : BitVec m,
          ∑ D : DB X m, F (x, y, z, D) =
            ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m), F (x, y, z, dbMerge x D_rest d) := by
        intro y
        calc
          ∑ D : DB X m, F (x, y, z, D)
              = ∑ p : DBRest X m x × Option (BitVec m), F (x, y, z, dbMerge x p.1 p.2) :=
                (Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl).symm
          _ = ∑ D_rest : DBRest X m x, ∑ d : Option (BitVec m), F (x, y, z, dbMerge x D_rest d) :=
                Fintype.sum_prod_type _
      simp_rw [hsplit]
      rw [Finset.sum_comm]
    rw [QState.norm_sq_eq, QState.norm_sq_eq, hreidx, hreidx]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D_rest _ => ?_
    set φ : QState (BitVec m × Option (BitVec m)) :=
      WithLp.toLp 2 fun p => ψ (x, p.1, z, dbMerge x D_rest p.2)
    have hphi_norm : ∑ p : BitVec m × Option (BitVec m),
        ‖ψ (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 = ‖φ‖ ^ 2 :=
      (QState.norm_sq_eq φ).symm
    rw [hphi_norm]
    by_cases hnz : ∃ y d, ψ (x, y, z, dbMerge x D_rest d) ≠ 0
    · rcases hfib x z D_rest hnz with hconst | ⟨T, hTcard, hTiff⟩
      · -- Constant fiber: `dbPropProj P` acts as `id` or `0` on the fiber, so commutator is `0`.
        have hzero : ∀ p : BitVec m × Option (BitVec m),
            (dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
              (x, p.1, z, dbMerge x D_rest p.2) = 0 := by
          intro ⟨y, d⟩
          change dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) -
            compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d) = 0
          rw [compO_apply_merge]
          by_cases hP0 : P (dbMerge x D_rest none)
          · have hPall : ∀ d', P (dbMerge x D_rest d') := fun d' => (hconst d' none).mpr hP0
            have h1 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) =
                compOLocal m φ (y, d) := by
              simp [dbPropProj, hPall d, compO_apply_merge, φ]
            have h2 : (WithLp.toLp 2 fun p =>
                dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = φ := by
              ext ⟨y', d'⟩
              simp [dbPropProj, hPall d', φ]
            rw [h1, h2, sub_self]
          · have hPnone : ∀ d', ¬ P (dbMerge x D_rest d') :=
              fun d' h => hP0 ((hconst d' none).mp h)
            have h1 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) = 0 := by
              simp [dbPropProj, hPnone d]
            have h2 : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = 0 := by
              ext ⟨y', d'⟩
              simp [dbPropProj, hPnone d']
            rw [h1, h2, map_zero]
            simp
        have hsum0 : ∑ p : BitVec m × Option (BitVec m),
            ‖(dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
              (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun p _ => by rw [hzero p]; simp
        rw [hsum0]
        positivity
      · -- Local subset fiber: reduces directly to `norm_sq_comm_subsetProjPair_compOLocal T φ`.
        have heq : ∀ p : BitVec m × Option (BitVec m),
            (dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
              (x, p.1, z, dbMerge x D_rest p.2) =
            (subsetProjPair T (compOLocal m φ) - compOLocal m (subsetProjPair T φ)) p := by
          intro ⟨y, d⟩
          change dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) -
              compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d) =
            subsetProjPair T (compOLocal m φ) (y, d) - compOLocal m (subsetProjPair T φ) (y, d)
          have h1 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) =
              subsetProjPair T (compOLocal m φ) (y, d) := by
            simp only [dbPropProj, subsetProjPair, coordProj_apply, Set.mem_ofPred_eq, hTiff d]
            by_cases hd : inSubsetOpt T d
            · simp only [hd, ↓reduceIte]
              exact compO_apply_merge m ψ x y z D_rest d
            · simp [hd]
          have h2 : compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d) =
              compOLocal m (subsetProjPair T φ) (y, d) := by
            rw [compO_apply_merge]
            have harg : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = subsetProjPair T φ := by
              ext ⟨y', d'⟩
              simp only [dbPropProj, subsetProjPair, coordProj_apply, Set.mem_ofPred_eq, hTiff d',
                φ]
            rw [harg]
          rw [h1, h2]
        have hsum_eq :
            ∑ p : BitVec m × Option (BitVec m),
                ‖(dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
                  (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2
              = ‖subsetProjPair T (compOLocal m φ) - compOLocal m (subsetProjPair T φ)‖ ^ 2 := by
          rw [QState.norm_sq_eq]
          refine Finset.sum_congr rfl fun p _ => by rw [heq p]
        rw [hsum_eq]
        calc
          ‖subsetProjPair T (compOLocal m φ) - compOLocal m (subsetProjPair T φ)‖ ^ 2
              ≤ 8 * ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 :=
                norm_sq_comm_subsetProjPair_compOLocal T φ
          _ ≤ 8 * ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
                have hcard : (T.card : ℝ) ≤ (Γ : ℝ) := Nat.cast_le.mpr hTcard
                gcongr
    · -- Zero fiber: `φ = 0`, so both `compO m ψ` and `compO m (dbPropProj P ψ)` vanish on it.
      push Not at hnz
      have hphi0 : φ = 0 := by
        ext ⟨y, d⟩
        exact hnz y d
      have hsum0 : ∑ p : BitVec m × Option (BitVec m),
          ‖(dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ))
            (x, p.1, z, dbMerge x D_rest p.2)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun ⟨y, d⟩ _ => ?_
        have h1 : compO m ψ (x, y, z, dbMerge x D_rest d) = 0 := by
          rw [compO_apply_merge]
          change compOLocal m φ (y, d) = 0
          rw [hphi0, map_zero]
          rfl
        have h2 : compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d) = 0 := by
          rw [compO_apply_merge]
          have hsub0 : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
              dbPropProj P ψ (x, p.1, z, dbMerge x D_rest p.2)) = 0 := by
            ext ⟨y', d'⟩
            simp [dbPropProj, hnz y' d']
          rw [hsub0, map_zero]
          rfl
        have h3 : dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) = 0 := by
          simp [dbPropProj, h1]
        change ‖dbPropProj P (compO m ψ) (x, y, z, dbMerge x D_rest d) -
            compO m (dbPropProj P ψ) (x, y, z, dbMerge x D_rest d)‖ ^ 2 = 0
        rw [h3, h2]
        simp
      rw [hsum0]
      positivity
  -- Take square roots of `hsq`.
  have hrhs_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by positivity
  have hrhs_sq :
      (2 * Real.sqrt 2 * Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖) ^ 2 =
        8 * ((Γ : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  have hlhs_nn : 0 ≤ ‖dbPropProj P (compO m ψ) - compO m (dbPropProj P ψ)‖ := norm_nonneg _
  nlinarith

/-- Database relation predicate: `D` contains some entry `(x, y)` satisfying `R x y`. -/
def dbHasRel {X : Type*} {m : ℕ} (R : X → BitVec m → Prop) (D : DB X m) : Prop :=
  ∃ x : X, ∃ y : BitVec m, D x = some y ∧ R x y

/-- Decidability of `dbHasRel R` over finite `X`. -/
instance instDecidablePredDbHasRel {X : Type*} [Fintype X] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R] :
    DecidablePred (dbHasRel R) := fun _ =>
  Fintype.decidableExistsFintype

/-- Orthogonal projector onto databases containing an entry satisfying `R x y`. -/
def dbRelProj {X Z : Type*} [Fintype X] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R] :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbPropProj (dbHasRel R)

/-- `dbRelProj R` is an orthogonal projector. -/
theorem dbRelProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (R : X → BitVec m → Prop) [DecidableRel R] :
    IsProj (dbRelProj (X := X) (Z := Z) R) :=
  dbPropProj_isProj _

/-- **CFHL21 / DFMS22 operator-norm commutator bound.** For any decidable relation
`R : X → BitVec m → Prop` with maximal fiber size `∀ x, (univ.filter (R x)).card ≤ Γ_R`, the
commutator `[dbRelProj R, compO m]` has operator norm at most
`2 * √2 * √(Γ_R / 2 ^ m)`. -/
theorem commutator_extract_error_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m : ℕ} (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbRelProj R (compO m ψ) - compO m (dbRelProj R ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine norm_comm_dbPropProj_compO_le (dbHasRel R) Γ_R ψ fun x _ D_rest _ => ?_
  by_cases hrest : ∃ u : {x' : X // x' ≠ x}, ∃ y : BitVec m, D_rest u = some y ∧ R u.1 y
  · left
    intro d₁ d₂
    have hall : ∀ d, dbHasRel R (dbMerge x D_rest d) := by
      intro d
      rcases hrest with ⟨u, y, hu, hR⟩
      exact ⟨u.1, y, by simpa [dbMerge_ne u.2] using hu, hR⟩
    exact ⟨fun _ => hall d₂, fun _ => hall d₁⟩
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
      constructor
      · rintro ⟨x', y, hx', hR⟩
        by_cases h : x' = x
        · subst h
          simp only [dbMerge_self, Option.some.injEq] at hx'
          subst hx'
          exact hR
        · exact absurd ⟨⟨x', h⟩, y, by simpa [dbMerge_ne h] using hx', hR⟩ hrest
      · intro hR
        exact ⟨x, v, by simp, hR⟩

/-- Database collision predicate: `D` contains two distinct inputs `x₁ ≠ x₂` mapped to the same
output `some y`. -/
def dbHasCollision {X : Type*} {m : ℕ} (D : DB X m) : Prop :=
  ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ∃ y : BitVec m, D x₁ = some y ∧ D x₂ = some y

/-- Decidability of `dbHasCollision` over finite `X`. -/
instance instDecidablePredDbHasCollision {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ} :
    DecidablePred (dbHasCollision (X := X) (m := m)) := fun _ =>
  Fintype.decidableExistsFintype

/-- Orthogonal projector onto databases containing a collision. -/
def dbCollisionProj {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ} :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  dbPropProj (dbHasCollision (X := X) (m := m))

/-- `dbCollisionProj` is an orthogonal projector. -/
theorem dbCollisionProj_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ} :
    IsProj (dbCollisionProj (X := X) (Z := Z) (m := m)) :=
  dbPropProj_isProj (X := X) (Z := Z) (m := m) (dbHasCollision (X := X) (m := m))

/-- Dynamic collision commutator bound on states supported on databases of size at most `k`:
`‖[dbCollisionProj, compO m] ψ‖ ≤ 2 * √2 * √(k / 2 ^ m) * ‖ψ‖`. -/
theorem commutator_collision_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m : ℕ} {k : ℕ} {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe k ψ) :
    ‖dbCollisionProj (compO m ψ) - compO m (dbCollisionProj ψ)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((k : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine norm_comm_dbPropProj_compO_le dbHasCollision k ψ fun x z D_rest hnz => ?_
  -- Since `ψ` is nonzero on this fiber, `dbRestSize D_rest ≤ k`.
  have hrest_le : dbRestSize D_rest ≤ k := by
    rcases hnz with ⟨y, d, hne⟩
    have hle : dbSize (dbMerge x D_rest d) ≤ k := by
      by_contra hgt
      push Not at hgt
      exact hne (hψ x y z (dbMerge x D_rest d) hgt)
    exact (dbRestSize_le_dbSize_merge x D_rest d).trans hle
  by_cases hcoll : ∃ u₁ u₂ : {x' : X // x' ≠ x}, u₁ ≠ u₂ ∧
      ∃ y : BitVec m, D_rest u₁ = some y ∧ D_rest u₂ = some y
  · left
    intro d₁ d₂
    have hall : ∀ d, dbHasCollision (dbMerge x D_rest d) := by
      intro d
      rcases hcoll with ⟨u₁, u₂, hne, y, h1, h2⟩
      exact ⟨u₁.1, u₂.1, fun h => hne (Subtype.ext h), y,
        by simpa [dbMerge_ne u₁.2] using h1, by simpa [dbMerge_ne u₂.2] using h2⟩
    exact ⟨fun _ => hall d₂, fun _ => hall d₁⟩
  · right
    -- Collect the outputs already present in `D_rest`; there are at most `dbRestSize D_rest ≤ k`.
    set T : Finset (BitVec m) :=
      Finset.univ.filter fun v : BitVec m => ∃ u : {x' : X // x' ≠ x}, D_rest u = some v
    have hTcard : T.card ≤ k := by
      have hT_le_rest : T.card ≤ dbRestSize D_rest := by
        unfold dbRestSize
        have hsub : T.image Option.some ⊆
            (Finset.univ.filter fun u : {x' : X // x' ≠ x} => (D_rest u).isSome).image D_rest := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨v, hv, rfl⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rcases hv with ⟨u, hu⟩
          exact Finset.mem_image.mpr ⟨u, by simp [hu], hu⟩
        calc
          T.card = (T.image Option.some).card :=
            (Finset.card_image_of_injective T (Option.some_injective (BitVec m))).symm
          _ ≤ ((Finset.univ.filter fun u : {x' : X // x' ≠ x} =>
                (D_rest u).isSome).image D_rest).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun u : {x' : X // x' ≠ x} => (D_rest u).isSome).card :=
            Finset.card_image_le
      exact hT_le_rest.trans hrest_le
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
      constructor
      · rintro ⟨x₁, x₂, hne, y, h1, h2⟩
        by_cases hx1 : x₁ = x
        · rw [hx1] at h1 hne
          simp only [dbMerge_self, Option.some.injEq] at h1
          subst h1
          have hx2 : x₂ ≠ x := hne.symm
          exact ⟨⟨x₂, hx2⟩, by simpa [dbMerge_ne hx2] using h2⟩
        · by_cases hx2 : x₂ = x
          · rw [hx2] at h2 hne
            simp only [dbMerge_self, Option.some.injEq] at h2
            subst h2
            exact ⟨⟨x₁, hx1⟩, by simpa [dbMerge_ne hx1] using h1⟩
          · exact absurd ⟨⟨x₁, hx1⟩, ⟨x₂, hx2⟩, fun h => hne (congrArg Subtype.val h), y,
              by simpa [dbMerge_ne hx1] using h1, by simpa [dbMerge_ne hx2] using h2⟩ hcoll
      · rintro ⟨u, hu⟩
        exact ⟨x, u.1, u.2.symm, v, by simp, by simpa [dbMerge_ne u.2] using hu⟩

/-! ## Lifting adversary operators and running quantum algorithms on `compO` -/

/-- Lift a linear operator `U` on the adversary registers `(X, BitVec m, Z)` to act fiberwise on
`QState (X × BitVec m × Z × DB X m)` while leaving the compressed database register untouched. -/
def liftAdvOp {X Z : Type*} {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, t.2.2.2)) (t.1, t.2.1, t.2.2.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    change U (WithLp.toLp 2 fun s =>
        ψ (s.1, s.2.1, s.2.2, D) + φ (s.1, s.2.1, s.2.2, D)) (x, y, z) =
      U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) (x, y, z) +
      U (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D)) (x, y, z)
    have hadd : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
          ψ (s.1, s.2.1, s.2.2, D) + φ (s.1, s.2.1, s.2.2, D)) =
        (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) +
        (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D)) := rfl
    rw [hadd, map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    change U (WithLp.toLp 2 fun s => c * ψ (s.1, s.2.1, s.2.2, D)) (x, y, z) =
      c * U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) (x, y, z)
    have hsmul : (WithLp.toLp 2 fun s : X × BitVec m × Z => c * ψ (s.1, s.2.1, s.2.2, D)) =
        c • (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) := rfl
    rw [hsmul, map_smul]
    rfl

/-- Coordinate formula for `liftAdvOp U`. -/
theorem liftAdvOp_apply {X Z : Type*} {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) (x : X) (y : BitVec m) (z : Z) (D : DB X m) :
    liftAdvOp U ψ (x, y, z, D) =
      U (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) (x, y, z) := rfl

/-- Reindex a sum over `X × BitVec m × Z × DB X m` into an outer sum over `DB X m` and an inner
sum over `X × BitVec m × Z`. -/
private theorem sum_prod_db_outer {X Z α : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    [AddCommMonoid α] {m : ℕ} (F : X × BitVec m × Z × DB X m → α) :
    ∑ t : X × BitVec m × Z × DB X m, F t =
      ∑ D : DB X m, ∑ s : X × BitVec m × Z, F (s.1, s.2.1, s.2.2, D) := by
  let e : (X × BitVec m × Z × DB X m) ≃ DB X m × (X × BitVec m × Z) :=
    { toFun := fun t => (t.2.2.2, (t.1, t.2.1, t.2.2.1))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  calc
    ∑ t : X × BitVec m × Z × DB X m, F t
        = ∑ p : DB X m × (X × BitVec m × Z), F (p.2.1, p.2.2.1, p.2.2.2, p.1) :=
          Fintype.sum_equiv e _ _ fun ⟨_, _, _, _⟩ => rfl
    _ = ∑ D : DB X m, ∑ s : X × BitVec m × Z, F (s.1, s.2.1, s.2.2, D) :=
          Fintype.sum_prod_type _

/-- Lifting a unitary adversary operator preserves unitarity. -/
theorem liftAdvOp_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    {U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)} (hU : IsUnitary U) :
    IsUnitary (liftAdvOp U) := by
  intro ψ φ
  simp only [QState.inner_eq_sum]
  rw [sum_prod_db_outer, sum_prod_db_outer]
  refine Finset.sum_congr rfl fun D _ => ?_
  have h := hU (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
    (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D))
  simpa [QState.inner_eq_sum, liftAdvOp_apply] using h

/-- Lifting an orthogonal projector on `(X, BitVec m, Z)` yields an orthogonal projector. -/
theorem liftAdvOp_isProj {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)} (hP : IsProj P) :
    IsProj (liftAdvOp P) := by
  refine ⟨?_, ?_⟩
  · ext ψ ⟨x, y, z, D⟩
    change P (WithLp.toLp 2 fun s =>
        P (WithLp.toLp 2 fun s' => ψ (s'.1, s'.2.1, s'.2.2, D)) (s.1, s.2.1, s.2.2)) (x, y, z) =
      P (WithLp.toLp 2 fun s' => ψ (s'.1, s'.2.1, s'.2.2, D)) (x, y, z)
    have harg : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
        P (WithLp.toLp 2 fun s' => ψ (s'.1, s'.2.1, s'.2.2, D)) (s.1, s.2.1, s.2.2)) =
      P (WithLp.toLp 2 fun s' => ψ (s'.1, s'.2.1, s'.2.2, D)) := by
      ext ⟨x', y', z'⟩; rfl
    rw [harg, hP.idem]
  · intro ψ φ
    simp only [QState.inner_eq_sum]
    rw [sum_prod_db_outer, sum_prod_db_outer]
    refine Finset.sum_congr rfl fun D _ => ?_
    have h := hP.selfAdjoint (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
      (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D))
    simpa [QState.inner_eq_sum, liftAdvOp_apply] using h

/-- `liftAdvOp U` commutes with `decompAllLift m` because they act on disjoint registers. -/
theorem liftAdvOp_comm_decompAllLift {X Z : Type*} [Fintype X] [DecidableEq X] {m : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    decompAllLift m (liftAdvOp U ψ) = liftAdvOp U (decompAllLift m ψ) := by
  ext ⟨x, y, z, D⟩
  rw [decompAllLift_apply, liftAdvOp_apply]
  have hfiber : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
      decompAllLift m ψ (s.1, s.2.1, s.2.2, D)) =
    ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) •
      (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D')) := by
    ext ⟨x', y', z'⟩
    change ∑ D' : DB X m, (∏ x'' : X, stdDecompMat m (D x'') (D' x'')) * ψ (x', y', z', D') =
      (∑ D' : DB X m, (∏ x'' : X, stdDecompMat m (D x'') (D' x'')) •
        (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D'))) (x', y', z')
    simp
  rw [hfiber, map_sum]
  have heval : (∑ D' : DB X m, U ((∏ x' : X, stdDecompMat m (D x') (D' x')) •
      (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D')))) (x, y, z) =
    ∑ D' : DB X m, (∏ x' : X, stdDecompMat m (D x') (D' x')) *
      U (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D')) (x, y, z) := by
    simp [map_smul]
  rw [heval]
  rfl

/-- `liftAdvOp U` commutes with every database projector `dbPropProj P`. -/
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
    have hzero : (WithLp.toLp 2 fun _s : X × BitVec m × Z => (0 : ℂ)) = 0 := rfl
    rw [hzero, map_zero]
    rfl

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

/-- `liftAdvOp U` preserves the database-size support bound `dbSupportLe k`. -/
theorem liftAdvOp_dbSupportLe {X Z : Type*} [Fintype X] {m k : ℕ}
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe k ψ) :
    dbSupportLe k (liftAdvOp U ψ) := by
  intro x y z D hD
  rw [liftAdvOp_apply]
  have hzero : (WithLp.toLp 2 fun s : X × BitVec m × Z => ψ (s.1, s.2.1, s.2.2, D)) = 0 := by
    ext ⟨x', y', z'⟩
    exact hψ x' y' z' D hD
  rw [hzero, map_zero]
  rfl

/-- Product state `φ ⊗ χ` combining an adversary state `φ : QState (X × BitVec m × Z)` with a
database state `χ : QState (DB X m)`. -/
def tensorDB {X Z : Type*} {m : ℕ} (φ : QState (X × BitVec m × Z)) (χ : QState (DB X m)) :
    QState (X × BitVec m × Z × DB X m) :=
  WithLp.toLp 2 fun t => φ (t.1, t.2.1, t.2.2.1) * χ t.2.2.2

/-- Coordinate formula for `tensorDB φ χ`. -/
@[simp] theorem tensorDB_apply {X Z : Type*} {m : ℕ} (φ : QState (X × BitVec m × Z))
    (χ : QState (DB X m)) (x : X) (y : BitVec m) (z : Z) (D : DB X m) :
    tensorDB φ χ (x, y, z, D) = φ (x, y, z) * χ D := rfl

/-- The norm of a product state `tensorDB φ χ` equals `‖φ‖ * ‖χ‖`. -/
theorem norm_tensorDB {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}
    (φ : QState (X × BitVec m × Z)) (χ : QState (DB X m)) :
    ‖tensorDB φ χ‖ = ‖φ‖ * ‖χ‖ := by
  have hsq : ‖tensorDB φ χ‖ ^ 2 = (‖φ‖ * ‖χ‖) ^ 2 := by
    rw [QState.norm_sq_eq, sum_prod_db_outer, mul_pow, QState.norm_sq_eq, QState.norm_sq_eq]
    calc
      ∑ D : DB X m, ∑ s : X × BitVec m × Z, ‖φ s * χ D‖ ^ 2
          = ∑ D : DB X m, (∑ s : X × BitVec m × Z, ‖φ s‖ ^ 2) * ‖χ D‖ ^ 2 := by
            refine Finset.sum_congr rfl fun D _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by rw [norm_mul, mul_pow]
      _ = (∑ s : X × BitVec m × Z, ‖φ s‖ ^ 2) * ∑ D : DB X m, ‖χ D‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
  have h1 : 0 ≤ ‖tensorDB φ χ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖φ‖ * ‖χ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Auxiliary recursion running a `QAlg` with an arbitrary purified oracle `O` on
`QState (X × BitVec m × Z × DB X m)` from an arbitrary initial state `init`. -/
def purifiedStateAux {X Z : Type*} [Fintype X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q)
    (O : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
    (init : QState (X × BitVec m × Z × DB X m)) :
    (n : ℕ) → n ≤ q → QState (X × BitVec m × Z × DB X m)
  | 0, _ => liftAdvOp (A.step ⟨0, Nat.zero_lt_succ q⟩) init
  | n + 1, hn =>
      liftAdvOp (A.step ⟨n + 1, Nat.lt_succ_of_le hn⟩)
        (O (purifiedStateAux A O init n (Nat.le_of_succ_le hn)))

/-- The state of `A` after `k` calls to purified oracle `O` starting from `init`. -/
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

/-- Initial state of `A` tensored with the empty compressed database `|emptyDB⟩`. -/
noncomputable def compInitState {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) : QState (X × BitVec m × Z × DB X m) :=
  tensorDB A.initState (QState.basis (emptyDB X m))

/-- The compressed-oracle initial state `compInitState A` has unit norm. -/
theorem norm_compInitState {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) :
    ‖compInitState A‖ = 1 := by
  rw [compInitState, norm_tensorDB, A.initState_norm, QState.norm_basis, mul_one]

/-- State of `A` after `k` queries to the compressed oracle `compO m` starting from `emptyDB`. -/
noncomputable def compStateBeforeQuery {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    QState (X × BitVec m × Z × DB X m) :=
  purifiedState A (compO m) (compInitState A) k

/-- Final state of `A` after all `q` queries to the compressed oracle `compO m`. -/
noncomputable def runCompAlg {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) : QState (X × BitVec m × Z × DB X m) :=
  compStateBeforeQuery A (Fin.last q)

/-- Every intermediate compressed-oracle state `compStateBeforeQuery A k` has unit norm. -/
theorem norm_compStateBeforeQuery {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    ‖compStateBeforeQuery A k‖ = 1 := by
  refine Fin.induction ?_ ?_ k
  · rw [compStateBeforeQuery, purifiedState_zero,
      (liftAdvOp_isUnitary (A.step_unitary 0)).norm_eq, norm_compInitState]
  · intro i ih
    rw [compStateBeforeQuery, purifiedState_succ,
      (liftAdvOp_isUnitary (A.step_unitary i.succ)).norm_eq, (compO_isUnitary m).norm_eq]
    exact ih

/-- The final compressed-oracle state `runCompAlg A` has unit norm. -/
theorem norm_runCompAlg {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) :
    ‖runCompAlg A‖ = 1 :=
  norm_compStateBeforeQuery A (Fin.last q)

/-! ## Purification equivalence (`compressed_oracle_equiv_uniform`) -/

/-- Intertwining across `k` queries: applying `decompAllLift m` to `compStateBeforeQuery A k`
produces the `k`-th state of `A` running against `stdO m` from `decompAllLift m (compInitState A)`.
-/
theorem decompAllLift_compStateBeforeQuery {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    decompAllLift m (compStateBeforeQuery A k) =
      purifiedState A (stdO m) (decompAllLift m (compInitState A)) k := by
  refine Fin.induction ?_ ?_ k
  · simp only [compStateBeforeQuery, purifiedState_zero, liftAdvOp_comm_decompAllLift]
  · intro i ih
    simp only [compStateBeforeQuery, purifiedState_succ]
    rw [liftAdvOp_comm_decompAllLift, decompAllLift_compO]
    exact congrArg (fun v => liftAdvOp (A.step i.succ) (stdO m v)) ih

/-- Explicit fiber amplitudes of the purified standard-oracle run starting from
`decompAllLift m (compInitState A)`: every non-total database has amplitude `0`, while every total
table `fun x => some (H x)` carries `(1 / √|X → BitVec m|) * stateBeforeQueryBitVec A H k`. -/
private theorem stdPurified_decompInit_apply {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    (∀ D : DB X m, (¬ ∀ x : X, (D x).isSome) → ∀ x y z,
      purifiedState A (stdO m) (decompAllLift m (compInitState A)) k (x, y, z, D) = 0) ∧
    (∀ (H : X → BitVec m) (x : X) (y : BitVec m) (z : Z),
      purifiedState A (stdO m) (decompAllLift m (compInitState A)) k
          (x, y, z, fun x' => some (H x')) =
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) *
          stateBeforeQueryBitVec A H k (x, y, z)) := by
  -- First compute `decompAllLift m (compInitState A)` explicitly.
  have hinit : ∀ x y z D,
      decompAllLift m (compInitState A) (x, y, z, D) =
        A.initState (x, y, z) * decompAll m (QState.basis (emptyDB X m)) D := by
    intro x y z D
    rw [decompAllLift_apply, decompAll_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D' _ => ?_
    simp only [compInitState, tensorDB_apply]
    ring
  refine Fin.induction ?_ ?_ k
  · constructor
    · intro D hntot x y z
      rw [purifiedState_zero, liftAdvOp_apply]
      have hzero : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
          decompAllLift m (compInitState A) (s.1, s.2.1, s.2.2, D)) = 0 := by
        ext ⟨x', y', z'⟩
        rw [hinit, decompAll_emptyDB_apply, ite_eq_right_iff.mpr fun h => absurd h hntot, mul_zero]
        rfl
      rw [hzero, map_zero]
      rfl
    · intro H x y z
      rw [purifiedState_zero, liftAdvOp_apply, stateBeforeQueryBitVec_zero]
      have htot : ∀ x' : X, ((fun x'' => some (H x'')) x').isSome := fun _ => rfl
      have hfib : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
          decompAllLift m (compInitState A) (s.1, s.2.1, s.2.2, fun x' => some (H x'))) =
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) • A.initState := by
        ext ⟨x', y', z'⟩
        change decompAllLift m (compInitState A) (x', y', z', fun x'' => some (H x'')) =
          ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) * A.initState (x', y', z')
        rw [hinit, decompAll_emptyDB_apply, ite_eq_left_iff.mpr fun h => absurd htot h, mul_comm]
      rw [hfib, map_smul]
      rfl
  · intro i ⟨ih_ntot, ih_tot⟩
    constructor
    · intro D hntot x y z
      rw [purifiedState_succ, liftAdvOp_apply]
      have hzero : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
          stdO m (purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc)
            (s.1, s.2.1, s.2.2, D)) = 0 := by
        ext ⟨x', y', z'⟩
        change (match D x' with
          | none => purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc
              (x', y', z', D)
          | some v => purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc
              (x', y' ^^^ v, z', D)) = 0
        cases D x' with
        | none => exact ih_ntot D hntot x' y' z'
        | some v => exact ih_ntot D hntot x' (y' ^^^ v) z'
      rw [hzero, map_zero]
      rfl
    · intro H x y z
      rw [purifiedState_succ, liftAdvOp_apply, stateBeforeQueryBitVec_succ]
      have hfib : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
          stdO m (purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc)
            (s.1, s.2.1, s.2.2, fun x' => some (H x'))) =
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) •
          bitVecXorOracle H (stateBeforeQueryBitVec A H i.castSucc) := by
        ext ⟨x', y', z'⟩
        change purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc
            (x', y' ^^^ H x', z', fun x'' => some (H x'')) =
          ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) *
            stateBeforeQueryBitVec A H i.castSucc (x', y' ^^^ H x', z')
        exact ih_tot H x' (y' ^^^ H x') z'
      rw [hfib, map_smul]
      rfl

/-- **Purification equivalence of the compressed random oracle.** Measuring any linear operator
`P` on the adversary registers `(X, BitVec m, Z)` after running `A` against the compressed oracle
`compO m` from `emptyDB` has the exact same Born-rule probability as averaging
`measProb P (runQAlgBitVec A H)` uniformly over all total functions `H : X → BitVec m`. -/
theorem compressed_oracle_equiv_uniform {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q)
    (P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)) :
    measProb (liftAdvOp P) (runCompAlg A) =
      (∑ H : X → BitVec m, measProb P (runQAlgBitVec A H)) /
        (Fintype.card (X → BitVec m) : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (X → BitVec m) : ℝ) := by
    rw [Fintype.card_fun, card_bitVec]
    positivity
  -- Apply the unitary `decompAllLift m` inside `measProb` and commute it past `liftAdvOp P`.
  unfold measProb
  rw [← (decompAllLift_isUnitary (X := X) (Z := Z) m).norm_sq_eq,
    liftAdvOp_comm_decompAllLift, runCompAlg, decompAllLift_compStateBeforeQuery]
  rw [QState.norm_sq_eq, sum_prod_db_outer]
  obtain ⟨hntot, htot⟩ := stdPurified_decompInit_apply A (Fin.last q)
  -- Split the outer sum over `DB X m` into total tables (`some ∘ H`) and non-total databases.
  have hfib_ntot : ∀ D : DB X m, (¬ ∀ x : X, (D x).isSome) →
      ∑ s : X × BitVec m × Z,
        ‖liftAdvOp P (purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q))
          (s.1, s.2.1, s.2.2, D)‖ ^ 2 = 0 := by
    intro D hD
    refine Finset.sum_eq_zero fun ⟨x, y, z⟩ _ => ?_
    rw [liftAdvOp_apply]
    have hzero : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
        purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q)
          (s.1, s.2.1, s.2.2, D)) = 0 := by
      ext ⟨x', y', z'⟩
      exact hntot D hD x' y' z'
    rw [hzero, map_zero]
    simp
  have hfib_tot : ∀ H : X → BitVec m,
      ∑ s : X × BitVec m × Z,
        ‖liftAdvOp P (purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q))
          (s.1, s.2.1, s.2.2, fun x => some (H x))‖ ^ 2 =
      ‖P (runQAlgBitVec A H)‖ ^ 2 / (Fintype.card (X → BitVec m) : ℝ) := by
    intro H
    have hfib : (WithLp.toLp 2 fun s : X × BitVec m × Z =>
        purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q)
          (s.1, s.2.1, s.2.2, fun x => some (H x))) =
      ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) • runQAlgBitVec A H := by
      ext ⟨x', y', z'⟩
      exact htot H x' y' z'
    have hstep : ∀ s : X × BitVec m × Z,
        ‖liftAdvOp P (purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q))
          (s.1, s.2.1, s.2.2, fun x => some (H x))‖ ^ 2 =
        ‖P (runQAlgBitVec A H) s‖ ^ 2 / (Fintype.card (X → BitVec m) : ℝ) := by
      intro ⟨x, y, z⟩
      rw [liftAdvOp_apply, hfib, map_smul]
      change ‖((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) *
          P (runQAlgBitVec A H) (x, y, z)‖ ^ 2 = _
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hcard_pos)),
        div_pow, one_pow, Real.sq_sqrt (le_of_lt hcard_pos)]
      ring
    simp_rw [hstep, ← Finset.sum_div, ← QState.norm_sq_eq]
  -- Reindex the surviving total databases via the injection `H ↦ (fun x => some (H x))`.
  have hsum_eq :
      ∑ D : DB X m, ∑ s : X × BitVec m × Z,
          ‖liftAdvOp P (purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q))
            (s.1, s.2.1, s.2.2, D)‖ ^ 2
        = ∑ H : X → BitVec m,
            ∑ s : X × BitVec m × Z,
              ‖liftAdvOp P (purifiedState A (stdO m) (decompAllLift m (compInitState A))
                (Fin.last q)) (s.1, s.2.1, s.2.2, fun x => some (H x))‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : DB X m => ∀ x, (D x).isSome)]
    have hrest0 :
        ∑ D ∈ Finset.univ.filter (fun D : DB X m => ¬ ∀ x, (D x).isSome),
          ∑ s : X × BitVec m × Z,
            ‖liftAdvOp P (purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q))
              (s.1, s.2.1, s.2.2, D)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun D hD => hfib_ntot D (Finset.mem_filter.mp hD).2
    rw [hrest0, add_zero]
    symm
    refine Finset.sum_bij (fun H _ => fun x => some (H x))
      (fun H _ => by simp)
      (fun H₁ _ H₂ _ h => by
        funext x
        have hx := congrFun h x
        exact Option.some.inj hx)
      (fun D hD => by
        have htotD : ∀ x, (D x).isSome := (Finset.mem_filter.mp hD).2
        refine ⟨fun x => Option.get (D x) (htotD x), Finset.mem_univ _, ?_⟩
        funext x
        exact Option.some_get (htotD x))
      (fun _ _ => rfl)
  rw [hsum_eq]
  simp_rw [hfib_tot, ← Finset.sum_div]

/-! ## Database-size invariant, relation-hit bound, and Zhandry collision bound -/

/-- After `k` queries to `compO m` starting from `emptyDB`, every nonzero amplitude of
`compStateBeforeQuery A k` lies on databases of size at most `k`. -/
theorem compStateBeforeQuery_dbSupportLe {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    dbSupportLe k.val (compStateBeforeQuery A k) := by
  refine Fin.induction ?_ ?_ k
  · rw [compStateBeforeQuery, purifiedState_zero]
    refine liftAdvOp_dbSupportLe (A.step 0) ?_
    intro x y z D hD
    have hne : D ≠ emptyDB X m := by
      intro h
      subst h
      simp at hD
    have hne' : emptyDB X m ≠ D := hne.symm
    simp [compInitState, QState.basis, EuclideanSpace.single, hne']
  · intro i ih
    rw [compStateBeforeQuery, purifiedState_succ]
    exact liftAdvOp_dbSupportLe (A.step i.succ) (compO_dbSupportLe ih)

/-- **Compressed-oracle database-size invariant.** After `q` queries starting from `emptyDB`, all
nonzero amplitudes of `runCompAlg A` lie on `{D | dbSize D ≤ q}`. -/
theorem compressed_db_size_le_queries {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q : ℕ} (A : QAlg X (BitVec m) Z q) :
    dbSupportLe q (runCompAlg A) :=
  compStateBeforeQuery_dbSupportLe A (Fin.last q)

/-- Amplitude bound for hitting a relation `R` in the compressed database after `k` queries:
`‖dbRelProj R (compStateBeforeQuery A k)‖ ≤ 2 * √2 * k * √(Γ_R / 2 ^ m)`. -/
theorem norm_dbRelProj_compStateBeforeQuery_le {X Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] {m q : ℕ} (A : QAlg X (BitVec m) Z q)
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R) (k : Fin (q + 1)) :
    ‖dbRelProj R (compStateBeforeQuery A k)‖ ≤
      2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  refine Fin.induction ?_ ?_ k
  · have hzero : dbRelProj R (compStateBeforeQuery A 0) = 0 := by
      ext ⟨x, y, z, D⟩
      have hsup := compStateBeforeQuery_dbSupportLe A 0
      by_cases hD : dbHasRel R D
      · rcases hD with ⟨x', y', hx', _⟩
        have hpos : 0 < dbSize D := by
          unfold dbSize
          exact Finset.card_pos.mpr ⟨x', by simp [hx']⟩
        change (if dbHasRel R D then compStateBeforeQuery A 0 (x, y, z, D) else 0) = 0
        rw [hsup x y z D hpos]
        simp
      · change (if dbHasRel R D then compStateBeforeQuery A 0 (x, y, z, D) else 0) = 0
        simp [hD]
    rw [hzero, norm_zero]
    simp
  · intro i ih
    rw [compStateBeforeQuery, purifiedState_succ, liftAdvOp_comm_dbRelProj,
      (liftAdvOp_isUnitary (A.step_unitary i.succ)).norm_eq]
    have hsplit : dbRelProj R (compO m (compStateBeforeQuery A i.castSucc)) =
        compO m (dbRelProj R (compStateBeforeQuery A i.castSucc)) +
        (dbRelProj R (compO m (compStateBeforeQuery A i.castSucc)) -
          compO m (dbRelProj R (compStateBeforeQuery A i.castSucc))) := by abel
    calc
      ‖dbRelProj R (compO m (compStateBeforeQuery A i.castSucc))‖
          ≤ ‖compO m (dbRelProj R (compStateBeforeQuery A i.castSucc))‖ +
            ‖dbRelProj R (compO m (compStateBeforeQuery A i.castSucc)) -
              compO m (dbRelProj R (compStateBeforeQuery A i.castSucc))‖ := by
            conv_lhs => rw [hsplit]
            exact norm_add_le _ _
      _ = ‖dbRelProj R (compStateBeforeQuery A i.castSucc)‖ +
            ‖dbRelProj R (compO m (compStateBeforeQuery A i.castSucc)) -
              compO m (dbRelProj R (compStateBeforeQuery A i.castSucc))‖ := by
            rw [(compO_isUnitary m).norm_eq]
      _ ≤ 2 * Real.sqrt 2 * (i.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) +
            2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) *
              ‖compStateBeforeQuery A i.castSucc‖ :=
            add_le_add ih (commutator_extract_error_bound R Γ_R hΓ _)
      _ = 2 * Real.sqrt 2 * ((i.succ.val : ℝ)) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
            rw [norm_compStateBeforeQuery, mul_one, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring

/-- **Compressed-oracle database-hit probability bound.** After `q` queries starting from
`emptyDB`, the probability that the compressed database contains an entry satisfying a relation
`R` of maximal fiber size `Γ_R` is at most `8 * q ^ 2 * (Γ_R / 2 ^ m)`. -/
theorem dbRel_hit_prob_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R) :
    measProb (dbRelProj R) (runCompAlg A) ≤
      8 * (q : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  unfold measProb
  have hle := norm_dbRelProj_compStateBeforeQuery_le A R Γ_R hΓ (Fin.last q)
  simp only [Fin.val_last] at hle
  have hsq : ‖dbRelProj R (runCompAlg A)‖ ^ 2 ≤
      (2 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc
    ‖dbRelProj R (runCompAlg A)‖ ^ 2
        ≤ (2 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) ^ 2 := hsq
    _ = 8 * (q : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        ring

/-- Amplitude bound for finding a collision in the compressed database after `k` queries:
`‖dbCollisionProj (compStateBeforeQuery A k)‖ ≤ 2 * √2 * k * √(k / 2 ^ m)`. -/
theorem norm_dbCollisionProj_compStateBeforeQuery_le {X Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] {m q : ℕ} (A : QAlg X (BitVec m) Z q) (k : Fin (q + 1)) :
    ‖dbCollisionProj (compStateBeforeQuery A k)‖ ≤
      2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((k.val : ℝ) / (2 ^ m : ℝ)) := by
  refine Fin.induction ?_ ?_ k
  · have hzero : dbCollisionProj (compStateBeforeQuery A 0) = 0 := by
      ext ⟨x, y, z, D⟩
      have hsup := compStateBeforeQuery_dbSupportLe A 0
      by_cases hD : dbHasCollision D
      · rcases hD with ⟨x₁, _, _, y', h1, _⟩
        have hpos : 0 < dbSize D := by
          unfold dbSize
          exact Finset.card_pos.mpr ⟨x₁, by simp [h1]⟩
        change (if dbHasCollision D then compStateBeforeQuery A 0 (x, y, z, D) else 0) = 0
        rw [hsup x y z D hpos]
        simp
      · change (if dbHasCollision D then compStateBeforeQuery A 0 (x, y, z, D) else 0) = 0
        simp [hD]
    rw [hzero, norm_zero]
    simp
  · intro i ih
    rw [compStateBeforeQuery, purifiedState_succ, liftAdvOp_comm_dbCollisionProj,
      (liftAdvOp_isUnitary (A.step_unitary i.succ)).norm_eq]
    have hsplit : dbCollisionProj (compO m (compStateBeforeQuery A i.castSucc)) =
        compO m (dbCollisionProj (compStateBeforeQuery A i.castSucc)) +
        (dbCollisionProj (compO m (compStateBeforeQuery A i.castSucc)) -
          compO m (dbCollisionProj (compStateBeforeQuery A i.castSucc))) := by abel
    have hsup : dbSupportLe i.val (compStateBeforeQuery A i.castSucc) :=
      compStateBeforeQuery_dbSupportLe A i.castSucc
    have hsqrt_le : Real.sqrt ((i.val : ℝ) / (2 ^ m : ℝ)) ≤
        Real.sqrt (((i.succ.val : ℝ)) / (2 ^ m : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have hle : (i.val : ℝ) ≤ (i.succ.val : ℝ) := by
        rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
      exact div_le_div_of_nonneg_right hle (by positivity)
    calc
      ‖dbCollisionProj (compO m (compStateBeforeQuery A i.castSucc))‖
          ≤ ‖compO m (dbCollisionProj (compStateBeforeQuery A i.castSucc))‖ +
            ‖dbCollisionProj (compO m (compStateBeforeQuery A i.castSucc)) -
              compO m (dbCollisionProj (compStateBeforeQuery A i.castSucc))‖ := by
            conv_lhs => rw [hsplit]
            exact norm_add_le _ _
      _ = ‖dbCollisionProj (compStateBeforeQuery A i.castSucc)‖ +
            ‖dbCollisionProj (compO m (compStateBeforeQuery A i.castSucc)) -
              compO m (dbCollisionProj (compStateBeforeQuery A i.castSucc))‖ := by
            rw [(compO_isUnitary m).norm_eq]
      _ ≤ 2 * Real.sqrt 2 * (i.val : ℝ) * Real.sqrt ((i.val : ℝ) / (2 ^ m : ℝ)) +
            2 * Real.sqrt 2 * Real.sqrt ((i.val : ℝ) / (2 ^ m : ℝ)) *
              ‖compStateBeforeQuery A i.castSucc‖ :=
            add_le_add ih (commutator_collision_bound hsup)
      _ = 2 * Real.sqrt 2 * ((i.succ.val : ℝ)) * Real.sqrt ((i.val : ℝ) / (2 ^ m : ℝ)) := by
            rw [norm_compStateBeforeQuery, mul_one, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
      _ ≤ 2 * Real.sqrt 2 * ((i.succ.val : ℝ)) * Real.sqrt (((i.succ.val : ℝ)) / (2 ^ m : ℝ)) := by
            gcongr

/-- **Zhandry quantum collision bound.** After `q` quantum queries to the compressed random
oracle `compO m` starting from `emptyDB`, the probability that the database contains a collision
`x₁ ≠ x₂` with `D x₁ = D x₂ = some y` is at most `8 * q ^ 3 / 2 ^ m`. -/
theorem qrom_collision_prob_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q : ℕ}
    (A : QAlg X (BitVec m) Z q) :
    measProb dbCollisionProj (runCompAlg A) ≤ 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) := by
  unfold measProb
  have hle := norm_dbCollisionProj_compStateBeforeQuery_le A (Fin.last q)
  simp only [Fin.val_last] at hle
  have hsq : ‖dbCollisionProj (runCompAlg A)‖ ^ 2 ≤
      (2 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((q : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc
    ‖dbCollisionProj (runCompAlg A)‖ ^ 2
        ≤ (2 * Real.sqrt 2 * (q : ℝ) * Real.sqrt ((q : ℝ) / (2 ^ m : ℝ))) ^ 2 := hsq
    _ = 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        ring

/-! ## DFMS22 straight-line online extraction disturbance bound -/

/-- Auxiliary recursion building the linear evolution operator of a `q₂`-query suffix algorithm on
`QState (X × BitVec m × Z × DB X m)` interleaved with `compO m`. -/
noncomputable def compSuffixOpAux {X Z : Type*} [DecidableEq X] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    (n : ℕ) → n ≤ q₂ →
      QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m)
  | 0, _ => liftAdvOp (step ⟨0, Nat.zero_lt_succ q₂⟩)
  | n + 1, hn =>
      (liftAdvOp (step ⟨n + 1, Nat.lt_succ_of_le hn⟩)).comp
        ((compO m).comp (compSuffixOpAux step n (Nat.le_of_succ_le hn)))

/-- The linear evolution operator of a `q₂`-query suffix running with `compO m` through step `k`. -/
noncomputable def compSuffixOpAt {X Z : Type*} [DecidableEq X] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (k : Fin (q₂ + 1)) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  compSuffixOpAux step k.val (Nat.le_of_lt_succ k.isLt)

/-- The full `q₂`-query suffix evolution operator on `QState (X × BitVec m × Z × DB X m)`. -/
noncomputable def compSuffixOp {X Z : Type*} [DecidableEq X] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) :=
  compSuffixOpAt step (Fin.last q₂)

/-- Every prefix `compSuffixOpAt step k` is unitary whenever each transition `step i` is unitary. -/
theorem compSuffixOpAt_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k)) (k : Fin (q₂ + 1)) :
    IsUnitary (compSuffixOpAt step k) := by
  refine Fin.induction ?_ ?_ k
  · exact liftAdvOp_isUnitary (hstep 0)
  · intro i ih
    exact (liftAdvOp_isUnitary (hstep i.succ)).comp ((compO_isUnitary m).comp ih)

/-- The full suffix evolution operator `compSuffixOp step` is unitary. -/
theorem compSuffixOp_isUnitary {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k)) :
    IsUnitary (compSuffixOp step) :=
  compSuffixOpAt_isUnitary step hstep (Fin.last q₂)

/-- Multi-step commutator telescope across `k` queries of a suffix evolution:
`‖[dbRelProj R, compSuffixOpAt step k] ψ‖ ≤ 2 * √2 * k * √(Γ_R / 2 ^ m) * ‖ψ‖`. -/
theorem norm_comm_dbRelProj_compSuffixOpAt_le {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k))
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) (k : Fin (q₂ + 1)) :
    ‖dbRelProj R (compSuffixOpAt step k ψ) - compSuffixOpAt step k (dbRelProj R ψ)‖ ≤
      2 * Real.sqrt 2 * (k.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  refine Fin.induction ?_ ?_ k
  · change ‖dbRelProj R (liftAdvOp (step 0) ψ) - liftAdvOp (step 0) (dbRelProj R ψ)‖ ≤ _
    rw [liftAdvOp_comm_dbRelProj, sub_self, norm_zero]
    simp
  · intro i ih
    set U_i := compSuffixOpAt step i.castSucc
    have hU_i : IsUnitary U_i := compSuffixOpAt_isUnitary step hstep i.castSucc
    change ‖dbRelProj R (liftAdvOp (step i.succ) (compO m (U_i ψ))) -
        liftAdvOp (step i.succ) (compO m (U_i (dbRelProj R ψ)))‖ ≤ _
    rw [liftAdvOp_comm_dbRelProj, ← map_sub,
      (liftAdvOp_isUnitary (hstep i.succ)).norm_eq]
    have hsplit : dbRelProj R (compO m (U_i ψ)) - compO m (U_i (dbRelProj R ψ)) =
        (dbRelProj R (compO m (U_i ψ)) - compO m (dbRelProj R (U_i ψ))) +
        compO m (dbRelProj R (U_i ψ) - U_i (dbRelProj R ψ)) := by
      rw [map_sub]; abel
    calc
      ‖dbRelProj R (compO m (U_i ψ)) - compO m (U_i (dbRelProj R ψ))‖
          ≤ ‖dbRelProj R (compO m (U_i ψ)) - compO m (dbRelProj R (U_i ψ))‖ +
            ‖compO m (dbRelProj R (U_i ψ) - U_i (dbRelProj R ψ))‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ = ‖dbRelProj R (compO m (U_i ψ)) - compO m (dbRelProj R (U_i ψ))‖ +
            ‖dbRelProj R (U_i ψ) - U_i (dbRelProj R ψ)‖ := by
            rw [(compO_isUnitary m).norm_eq]
      _ ≤ 2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖U_i ψ‖ +
            2 * Real.sqrt 2 * (i.val : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ :=
            add_le_add (commutator_extract_error_bound R Γ_R hΓ (U_i ψ)) ih
      _ = 2 * Real.sqrt 2 * ((i.succ.val : ℝ)) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
            rw [hU_i.norm_eq, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring

/-- **DFMS22 multi-query commutator bound.** Across a `q₂`-query suffix evolution
`compSuffixOp step`, the commutator `[dbRelProj R, compSuffixOp step]` has operator norm at most
`2 * √2 * q₂ * √(Γ_R / 2 ^ m)`. -/
theorem commutator_compSuffix_error_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k))
    (R : X → BitVec m → Prop) [DecidableRel R] (Γ_R : ℕ)
    (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbRelProj R (compSuffixOp step ψ) - compSuffixOp step (dbRelProj R ψ)‖ ≤
      2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  simpa [compSuffixOp] using
    norm_comm_dbRelProj_compSuffixOpAt_le step hstep R Γ_R hΓ ψ (Fin.last q₂)

/-- **DFMS22 straight-line online-extraction disturbance bound.** Measuring the compressed-database
relation projector `dbRelProj R` (with maximal fiber size `Γ_R`) on any sub-normalized state `ψ`
(`‖ψ‖ ≤ 1`) immediately before running a `q₂`-query suffix `compSuffixOp step` changes the
probability of any final adversary measurement `P` (`IsProj P`) by at most
`8 * q₂ * √(Γ_R / 2 ^ m)`. -/
theorem online_extract_error_bound {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {m q₂ : ℕ}
    (step : Fin (q₂ + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k))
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
  have hU : IsUnitary U := compSuffixOp_isUnitary step hstep
  have hQR : IsProj Q_R := dbRelProj_isProj R
  have hPl : IsProj Pl := liftAdvOp_isProj hP
  -- Decompose `Pl (U ψ)` orthogonally via `Q_R` (which commutes with `Pl`).
  set u₁ := Pl (Q_R (U ψ))
  set u₂ := Pl (U ψ - Q_R (U ψ))
  set v₁ := Pl (U (Q_R ψ))
  set v₂ := Pl (U (ψ - Q_R ψ))
  have hcomm_Pl_QR : ∀ φ, Q_R (Pl φ) = Pl (Q_R φ) := fun φ => liftAdvOp_comm_dbRelProj R P φ
  have hu_pyth : ‖Pl (U ψ)‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    have hpy := hQR.pythagoras (Pl (U ψ))
    have h1 : Q_R (Pl (U ψ)) = u₁ := hcomm_Pl_QR (U ψ)
    have h2 : Pl (U ψ) - u₁ = u₂ := by
      change Pl (U ψ) - Pl (Q_R (U ψ)) = Pl (U ψ - Q_R (U ψ))
      rw [map_sub]
    rw [h1, h2] at hpy
    exact hpy
  -- Bound both branch differences `‖u₁ - v₁‖` and `‖u₂ - v₂‖` by `Δ := ‖[Q_R, U] ψ‖`.
  set Δ := ‖Q_R (U ψ) - U (Q_R ψ)‖
  have hΔ_le : Δ ≤ 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
    have h1 := commutator_compSuffix_error_bound step hstep R Γ_R hΓ ψ
    have hnn : 0 ≤ 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
      positivity
    calc
      Δ ≤ 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := h1
      _ ≤ 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hψ hnn
      _ = 2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := mul_one _
  have hd1 : ‖u₁ - v₁‖ ≤ Δ := by
    change ‖Pl (Q_R (U ψ)) - Pl (U (Q_R ψ))‖ ≤ Δ
    rw [← map_sub]
    exact hPl.norm_le _
  have hd2 : ‖u₂ - v₂‖ ≤ Δ := by
    have hneg : (U ψ - Q_R (U ψ)) - U (ψ - Q_R ψ) = -(Q_R (U ψ) - U (Q_R ψ)) := by
      rw [map_sub]
      abel
    change ‖Pl (U ψ - Q_R (U ψ)) - Pl (U (ψ - Q_R ψ))‖ ≤ Δ
    rw [← map_sub, hneg, map_neg, norm_neg]
    exact hPl.norm_le _
  -- Bound `‖u₁‖ + ‖u₂‖ ≤ √2` and `‖v₁‖ + ‖v₂‖ ≤ √2` via Pythagoras and `(a + b)^2 ≤ 2(a^2 + b^2)`.
  have hu_sq : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ≤ 1 := by
    rw [← hu_pyth]
    have hle : ‖Pl (U ψ)‖ ≤ 1 := (hPl.norm_le (U ψ)).trans (by rw [hU.norm_eq]; exact hψ)
    have hnn : 0 ≤ ‖Pl (U ψ)‖ := norm_nonneg _
    nlinarith
  have hv_sq : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ≤ 1 := by
    have h1 : ‖v₁‖ ^ 2 ≤ ‖Q_R ψ‖ ^ 2 := by
      calc
        ‖v₁‖ ^ 2 ≤ ‖U (Q_R ψ)‖ ^ 2 := hPl.norm_sq_le _
        _ = ‖Q_R ψ‖ ^ 2 := hU.norm_sq_eq _
    have h2 : ‖v₂‖ ^ 2 ≤ ‖ψ - Q_R ψ‖ ^ 2 := by
      calc
        ‖v₂‖ ^ 2 ≤ ‖U (ψ - Q_R ψ)‖ ^ 2 := hPl.norm_sq_le _
        _ = ‖ψ - Q_R ψ‖ ^ 2 := hU.norm_sq_eq _
    have hpy := hQR.pythagoras ψ
    have hψ_sq : ‖ψ‖ ^ 2 ≤ 1 := by
      have hnn : 0 ≤ ‖ψ‖ := norm_nonneg _
      nlinarith
    linarith
  have hsum_u : ‖u₁‖ + ‖u₂‖ ≤ Real.sqrt 2 := by
    have hnn : 0 ≤ ‖u₁‖ + ‖u₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖)]
  have hsum_v : ‖v₁‖ + ‖v₂‖ ≤ Real.sqrt 2 := by
    have hnn : 0 ≤ ‖v₁‖ + ‖v₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖)]
  -- Combine both branches: `|‖u₁‖^2 - ‖v₁‖^2| + |‖u₂‖^2 - ‖v₂‖^2| ≤ 2 * √2 * Δ`.
  have hb1 : |‖u₁‖ ^ 2 - ‖v₁‖ ^ 2| ≤ (‖u₁‖ + ‖v₁‖) * Δ := by
    have hfac : ‖u₁‖ ^ 2 - ‖v₁‖ ^ 2 = (‖u₁‖ + ‖v₁‖) * (‖u₁‖ - ‖v₁‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le u₁ v₁).trans hd1)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hb2 : |‖u₂‖ ^ 2 - ‖v₂‖ ^ 2| ≤ (‖u₂‖ + ‖v₂‖) * Δ := by
    have hfac : ‖u₂‖ ^ 2 - ‖v₂‖ ^ 2 = (‖u₂‖ + ‖v₂‖) * (‖u₂‖ - ‖v₂‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le u₂ v₂).trans hd2)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  unfold measProb
  calc
    |‖Pl (U ψ)‖ ^ 2 - (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)|
        = |(‖u₁‖ ^ 2 - ‖v₁‖ ^ 2) + (‖u₂‖ ^ 2 - ‖v₂‖ ^ 2)| := by rw [hu_pyth]; ring_nf
    _ ≤ |‖u₁‖ ^ 2 - ‖v₁‖ ^ 2| + |‖u₂‖ ^ 2 - ‖v₂‖ ^ 2| := abs_add_le _ _
    _ ≤ (‖u₁‖ + ‖v₁‖) * Δ + (‖u₂‖ + ‖v₂‖) * Δ := add_le_add hb1 hb2
    _ = ((‖u₁‖ + ‖u₂‖) + (‖v₁‖ + ‖v₂‖)) * Δ := by ring
    _ ≤ (Real.sqrt 2 + Real.sqrt 2) * Δ :=
        mul_le_mul_of_nonneg_right (add_le_add hsum_u hsum_v) (norm_nonneg _)
    _ ≤ (Real.sqrt 2 + Real.sqrt 2) *
          (2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) :=
        mul_le_mul_of_nonneg_left hΔ_le (by positivity)
    _ = 8 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc
          (Real.sqrt 2 + Real.sqrt 2) *
              (2 * Real.sqrt 2 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)))
              = 4 * (Real.sqrt 2 * Real.sqrt 2) * (q₂ : ℝ) *
                  Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by ring
          _ = 8 * (q₂ : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by rw [hsq2]; ring

end Xiphos.QROM
