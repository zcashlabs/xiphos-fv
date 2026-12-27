module

public import Xiphos.QROM.Hilbert
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Walsh–Hadamard transform on bitvector quantum states

This module defines the `m`-qubit Walsh–Hadamard transform `wht m` on `QState (BitVec m)` over `ℂ`
and proves its character-orthogonality, unitarity, involutivity, self-adjointness, and Fourier
shift identities.

## What is here

* `bitVecEquivFin` and `instFintypeBitVec` equip `BitVec m` with a canonical `Fintype` instance of
  cardinality `2 ^ m`.
* `bitInner` and `walshSign` define the binary inner-product parity `⟨a, b⟩₂` and character sign
  `(-1) ^ ⟨a, b⟩₂`, with homomorphism law `walshSign_add_left` and orthogonality
  `sum_walshSign_eq`.
* `wht` defines the normalized Walsh–Hadamard linear map with matrix entries
  `walshSign a b / √(2 ^ m)`, proving `wht_selfAdjoint`, `wht_involutive`, and `wht_isUnitary`.
* `xorShift` and `phaseShift` establish the Fourier shift identity `wht_xor_shift`: XOR by `c` in
  the computational basis conjugates under `wht m` to phase multiplication by `walshSign c` in the
  Fourier basis.
* `uniformState` defines the uniform superposition `|0̂⟩`, with `wht_zero_eq_uniform` and
  `wht_uniform_eq_zero`.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Canonical finiteness of `BitVec m` -/

/-- Equivalence between `m`-bit vectors and `Fin (2 ^ m)` via `BitVec.toFin` and
`BitVec.ofFin`. -/
def bitVecEquivFin (m : ℕ) : BitVec m ≃ Fin (2 ^ m) where
  toFun a := a.toFin
  invFun i := BitVec.ofFin i
  left_inv a := by simp
  right_inv i := by simp

/-- Canonical `Fintype` instance on `BitVec m` transported from `Fin (2 ^ m)`. -/
instance instFintypeBitVec (m : ℕ) : Fintype (BitVec m) :=
  Fintype.ofEquiv (Fin (2 ^ m)) (bitVecEquivFin m).symm

/-- The cardinality of `BitVec m` is `2 ^ m`. -/
theorem card_bitVec (m : ℕ) : Fintype.card (BitVec m) = 2 ^ m := by
  rw [Fintype.card_congr (bitVecEquivFin m), Fintype.card_fin]

/-- XOR with a fixed bitvector `c` is a self-inverse bijection on `BitVec m`. -/
def bitVecXorEquiv {m : ℕ} (c : BitVec m) : BitVec m ≃ BitVec m where
  toFun x := x ^^^ c
  invFun x := x ^^^ c
  left_inv x := by simp [BitVec.xor_assoc]
  right_inv x := by simp [BitVec.xor_assoc]

/-! ## Binary inner-product parity and Walsh characters -/

/-- Number of bit positions where both `a` and `b` have bit `1`. Its parity is the binary inner
product `⟨a, b⟩₂` on `(BitVec m, ^^^)`. -/
def bitInner {m : ℕ} (a b : BitVec m) : ℕ :=
  ∑ i : Fin m, if (a.getLsbD i.val && b.getLsbD i.val) then 1 else 0

/-- The binary inner-product count is symmetric: `bitInner a b = bitInner b a`. -/
theorem bitInner_comm {m : ℕ} (a b : BitVec m) : bitInner a b = bitInner b a := by
  unfold bitInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

/-- The binary inner product with `0` vanishes on the left. -/
@[simp] theorem bitInner_zero_left {m : ℕ} (b : BitVec m) : bitInner (0#m) b = 0 := by
  simp [bitInner]

/-- The binary inner product with `0` vanishes on the right. -/
@[simp] theorem bitInner_zero_right {m : ℕ} (a : BitVec m) : bitInner a (0#m) = 0 := by
  simp [bitInner]

/-- The Walsh character sign `(-1) ^ ⟨a, b⟩₂ ∈ {1, -1}` on `BitVec m`. -/
noncomputable def walshSign {m : ℕ} (a b : BitVec m) : ℝ :=
  (-1 : ℝ) ^ bitInner a b

/-- Expand `walshSign a b` as a product of per-bit signs over `Fin m`. -/
theorem walshSign_eq_prod {m : ℕ} (a b : BitVec m) :
    walshSign a b =
      ∏ i : Fin m, (-1 : ℝ) ^ (if (a.getLsbD i.val && b.getLsbD i.val) then 1 else 0) := by
  unfold walshSign bitInner
  rw [Finset.prod_pow_eq_pow_sum]

/-- Walsh character signs are symmetric: `walshSign a b = walshSign b a`. -/
theorem walshSign_symm {m : ℕ} (a b : BitVec m) : walshSign a b = walshSign b a := by
  rw [walshSign, walshSign, bitInner_comm]

/-- The trivial character at `0` evaluates to `1` everywhere. -/
@[simp] theorem walshSign_zero_left {m : ℕ} (b : BitVec m) : walshSign (0#m) b = 1 := by
  rw [walshSign, bitInner_zero_left, pow_zero]

/-- Every Walsh character evaluates to `1` at `0`. -/
@[simp] theorem walshSign_zero_right {m : ℕ} (a : BitVec m) : walshSign a (0#m) = 1 := by
  rw [walshSign, bitInner_zero_right, pow_zero]

/-- Character homomorphism on the left: `walshSign (a ^^^ b) c = walshSign a c * walshSign b c`. -/
theorem walshSign_add_left {m : ℕ} (a b c : BitVec m) :
    walshSign (a ^^^ b) c = walshSign a c * walshSign b c := by
  rw [walshSign_eq_prod, walshSign_eq_prod, walshSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> cases c.getLsbD i.val <;> norm_num

/-- Character homomorphism on the right: `walshSign a (b ^^^ c) = walshSign a b * walshSign a c`. -/
theorem walshSign_add_right {m : ℕ} (a b c : BitVec m) :
    walshSign a (b ^^^ c) = walshSign a b * walshSign a c := by
  rw [walshSign_symm, walshSign_add_left, walshSign_symm b a, walshSign_symm c a]

/-- Every Walsh character sign squares to `1`. -/
@[simp] theorem walshSign_mul_self {m : ℕ} (a b : BitVec m) :
    walshSign a b * walshSign a b = 1 := by
  rw [← walshSign_add_left, BitVec.xor_self, walshSign_zero_left]

/-- Every Walsh character sign has absolute value `1`. -/
@[simp] theorem abs_walshSign {m : ℕ} (a b : BitVec m) : |walshSign a b| = 1 := by
  unfold walshSign
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Viewed in `ℂ`, every Walsh character sign has norm `1`. -/
@[simp] theorem norm_walshSign_complex {m : ℕ} (a b : BitVec m) :
    ‖(walshSign a b : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_walshSign]

/-- Pairing `a` with the `i`-th single-bit mask `BitVec.twoPow m i` flips the sign when bit `i`
of `a` is `true`. -/
private theorem walshSign_twoPow {m : ℕ} (a : BitVec m) (i : Fin m)
    (hi : a.getLsbD i.val = true) :
    walshSign a (BitVec.twoPow m i.val) = -1 := by
  -- Only bit position `i` contributes `1` to `bitInner a (twoPow m i)`.
  have hinner : bitInner a (BitVec.twoPow m i.val) = 1 := by
    unfold bitInner
    rw [Finset.sum_eq_single i]
    · simp [i.isLt, hi]
    · intro j _ hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [walshSign, hinner, pow_one]

/-- **Walsh character orthogonality.** Summing `walshSign a x` over all `x : BitVec m` yields
`2 ^ m` when `a = 0` and `0` otherwise. -/
theorem sum_walshSign_eq {m : ℕ} (a : BitVec m) :
    ∑ x : BitVec m, walshSign a x = if a = 0 then (2 ^ m : ℝ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    have h0 : (0 : BitVec m) = 0#m := rfl
    simp only [h0, walshSign_zero_left, Finset.sum_const, Finset.card_univ, card_bitVec,
      nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [ha, ↓reduceIte]
    -- Find a set bit `i` of `a`; shifting the sum by `twoPow m i` negates the sum.
    have hex : ∃ i : Fin m, a.getLsbD i.val = true := by
      by_contra hnone
      push Not at hnone
      apply ha
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hk' := hnone ⟨k, hk⟩
      simp [hk']
    rcases hex with ⟨i, hi⟩
    set e : BitVec m := BitVec.twoPow m i.val
    have he : walshSign a e = -1 := walshSign_twoPow a i hi
    have hshift :
        ∑ x : BitVec m, walshSign a x = ∑ x : BitVec m, walshSign a (x ^^^ e) :=
      (Fintype.sum_equiv (bitVecXorEquiv e) _ _ fun _ => rfl).symm
    have hneg : ∑ x : BitVec m, walshSign a (x ^^^ e) = -(∑ x : BitVec m, walshSign a x) := by
      calc
        ∑ x : BitVec m, walshSign a (x ^^^ e)
            = ∑ x : BitVec m, walshSign a x * walshSign a e := by
                refine Finset.sum_congr rfl fun x _ => walshSign_add_right a x e
        _ = ∑ x : BitVec m, -(walshSign a x) := by
                refine Finset.sum_congr rfl fun x _ => by rw [he]; ring
        _ = -(∑ x : BitVec m, walshSign a x) := by rw [Finset.sum_neg_distrib]
    linarith

/-- Complex-valued Walsh character orthogonality: `∑ x, (walshSign a x : ℂ)` equals `2 ^ m` when
`a = 0` and `0` otherwise. -/
theorem sum_walshSign_complex_eq {m : ℕ} (a : BitVec m) :
    ∑ x : BitVec m, (walshSign a x : ℂ) = if a = 0 then ((2 ^ m : ℝ) : ℂ) else 0 := by
  rw [← Complex.ofReal_sum, sum_walshSign_eq]
  split_ifs <;> simp

/-- Product character orthogonality: `∑ b, walshSign a b * walshSign b c` equals `2 ^ m` when
`a = c` and `0` otherwise. -/
theorem sum_walshSign_mul_eq {m : ℕ} (a c : BitVec m) :
    ∑ b : BitVec m, walshSign a b * walshSign b c = if a = c then (2 ^ m : ℝ) else 0 := by
  have hrew :
      ∑ b : BitVec m, walshSign a b * walshSign b c =
        ∑ b : BitVec m, walshSign (a ^^^ c) b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [walshSign_add_left, walshSign_symm b c]
  rw [hrew, sum_walshSign_eq]
  have hiff : (a ^^^ c = 0) ↔ (a = c) := by
    constructor
    · intro h
      have h1 : (a ^^^ c) ^^^ c = 0 ^^^ c := congrArg (· ^^^ c) h
      simpa [BitVec.xor_assoc] using h1
    · rintro rfl
      exact BitVec.xor_self
  rw [if_congr hiff rfl rfl]

/-! ## Walsh–Hadamard operator -/

/-- Positivity of the normalization factor `√(2 ^ m)` for every `m : ℕ`. -/
theorem sqrt_two_pow_pos (m : ℕ) : 0 < Real.sqrt (2 ^ m : ℝ) :=
  Real.sqrt_pos.mpr (by positivity)

/-- The `m`-qubit Walsh–Hadamard linear operator on `QState (BitVec m)` with matrix entries
`walshSign a b / √(2 ^ m)`. -/
noncomputable def wht (m : ℕ) : QState (BitVec m) →ₗ[ℂ] QState (BitVec m) where
  toFun ψ := WithLp.toLp 2 fun a =>
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b
  map_add' ψ φ := by
    ext a
    change ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) * (ψ b + φ b) =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b +
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) * φ b
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  map_smul' c ψ := by
    ext a
    have hsum :
        ∑ b : BitVec m, (walshSign a b : ℂ) * (c * ψ b) =
          c * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    change ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) * (c * ψ b) =
      c * (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b)
    rw [hsum]
    ring

/-- Coordinate formula for the Walsh–Hadamard transform `wht m ψ` at basis vector `a`. -/
theorem wht_apply (m : ℕ) (ψ : QState (BitVec m)) (a : BitVec m) :
    wht m ψ a =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b :=
  rfl

/-- `wht m` is self-adjoint: `⟪wht m ψ, φ⟫_ℂ = ⟪ψ, wht m φ⟫_ℂ`. -/
theorem wht_selfAdjoint (m : ℕ) (ψ φ : QState (BitVec m)) :
    ⟪wht m ψ, φ⟫_ℂ = ⟪ψ, wht m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum, wht_apply, map_mul, map_sum, Complex.conj_ofReal]
  calc
    ∑ a : BitVec m,
        ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
          (∑ b : BitVec m, (walshSign a b : ℂ) * starRingEnd ℂ (ψ b)) * φ a
        = ∑ a : BitVec m, ∑ b : BitVec m,
            ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * (walshSign a b : ℂ) *
              starRingEnd ℂ (ψ b) * φ a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b : BitVec m, ∑ a : BitVec m,
            ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * (walshSign b a : ℂ) *
              starRingEnd ℂ (ψ b) * φ a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [walshSign_symm]
    _ = ∑ b : BitVec m,
          starRingEnd ℂ (ψ b) *
            (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
              ∑ a : BitVec m, (walshSign b a : ℂ) * φ a) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring

/-- Applying `wht m` twice recovers the original state: `wht m (wht m ψ) = ψ`. -/
theorem wht_wht (m : ℕ) (ψ : QState (BitVec m)) : wht m (wht m ψ) = ψ := by
  ext a
  simp only [wht_apply]
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : (1 / Real.sqrt (2 ^ m : ℝ)) * (1 / Real.sqrt (2 ^ m : ℝ)) = 1 / (2 ^ m : ℝ) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]
  calc
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) *
          (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
            ∑ c : BitVec m, (walshSign b c : ℂ) * ψ c)
        = (((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
            ∑ b : BitVec m, ∑ c : BitVec m,
              ((walshSign a b * walshSign b c : ℝ) : ℂ) * ψ c := by
            rw [← hsq, Complex.ofReal_mul, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by
              rw [Complex.ofReal_mul]
              ring
    _ = (((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) *
          ∑ c : BitVec m,
            (((∑ b : BitVec m, walshSign a b * walshSign b c : ℝ) : ℂ)) * ψ c := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Complex.ofReal_sum, Finset.sum_mul]
    _ = (((1 / (2 ^ m : ℝ) : ℝ) : ℂ)) * (((2 ^ m : ℝ) : ℂ) * ψ a) := by
            congr 1
            rw [Finset.sum_eq_single a]
            · simp [sum_walshSign_mul_eq]
            · intro c _ hca
              have hne : a ≠ c := hca.symm
              simp [sum_walshSign_mul_eq, hne]
            · intro hmem
              exact absurd (Finset.mem_univ a) hmem
    _ = ψ a := by
            rw [← mul_assoc, ← Complex.ofReal_mul]
            have hinv : (1 / (2 ^ m : ℝ)) * (2 ^ m : ℝ) = 1 := by
              field_simp [ne_of_gt hpos]
            rw [hinv, Complex.ofReal_one, one_mul]

/-- **Involutivity of the Walsh–Hadamard transform:** `(wht m).comp (wht m) = LinearMap.id`. -/
theorem wht_involutive (m : ℕ) : (wht m).comp (wht m) = LinearMap.id := by
  ext ψ a
  exact congrArg (fun v : QState (BitVec m) => v a) (wht_wht m ψ)

/-- **Unitarity of the Walsh–Hadamard transform:** `wht m` preserves inner products on
`QState (BitVec m)`. -/
theorem wht_isUnitary (m : ℕ) : IsUnitary (wht m) := by
  intro ψ φ
  rw [wht_selfAdjoint, wht_wht]

/-! ## Fourier shift property and uniform superposition -/

/-- Computational-basis XOR shift operator mapping `|y⟩ ↦ |y ^^^ c⟩` (equivalently sending
amplitude `ψ y` to `ψ (y ^^^ c)`). -/
def xorShift {m : ℕ} (c : BitVec m) : QState (BitVec m) →ₗ[ℂ] QState (BitVec m) where
  toFun ψ := WithLp.toLp 2 fun y => ψ (y ^^^ c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate formula for `xorShift c ψ`. -/
@[simp] theorem xorShift_apply {m : ℕ} (c : BitVec m) (ψ : QState (BitVec m)) (y : BitVec m) :
    xorShift c ψ y = ψ (y ^^^ c) := rfl

/-- `xorShift c` is involutive because `^^^ c` is self-inverse. -/
theorem xorShift_involutive {m : ℕ} (c : BitVec m) :
    (xorShift c).comp (xorShift c) = LinearMap.id := by
  ext ψ y
  simp [LinearMap.comp_apply, BitVec.xor_assoc]

/-- `xorShift c` is unitary as a coordinate permutation. -/
theorem xorShift_isUnitary {m : ℕ} (c : BitVec m) : IsUnitary (xorShift c) := by
  intro ψ φ
  simp only [QState.inner_eq_sum, xorShift_apply]
  exact Fintype.sum_equiv (bitVecXorEquiv c) _ _ fun _ => rfl

/-- Fourier-basis diagonal phase operator multiplying coordinate `y` by `walshSign c y`. -/
noncomputable def phaseShift {m : ℕ} (c : BitVec m) :
    QState (BitVec m) →ₗ[ℂ] QState (BitVec m) where
  toFun ψ := WithLp.toLp 2 fun y => (walshSign c y : ℂ) * ψ y
  map_add' ψ φ := by
    ext y
    change (walshSign c y : ℂ) * (ψ y + φ y) =
      (walshSign c y : ℂ) * ψ y + (walshSign c y : ℂ) * φ y
    ring
  map_smul' a ψ := by
    ext y
    change (walshSign c y : ℂ) * (a * ψ y) = a * ((walshSign c y : ℂ) * ψ y)
    ring

/-- Coordinate formula for `phaseShift c ψ`. -/
@[simp] theorem phaseShift_apply {m : ℕ} (c : BitVec m) (ψ : QState (BitVec m)) (y : BitVec m) :
    phaseShift c ψ y = (walshSign c y : ℂ) * ψ y := rfl

/-- `phaseShift c` is involutive because `walshSign c y ^ 2 = 1`. -/
theorem phaseShift_involutive {m : ℕ} (c : BitVec m) :
    (phaseShift c).comp (phaseShift c) = LinearMap.id := by
  ext ψ y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, phaseShift_apply]
  rw [← mul_assoc, ← Complex.ofReal_mul, walshSign_mul_self, Complex.ofReal_one, one_mul]

/-- `phaseShift c` is unitary because every diagonal phase has modulus `1`. -/
theorem phaseShift_isUnitary {m : ℕ} (c : BitVec m) : IsUnitary (phaseShift c) := by
  intro ψ φ
  simp only [QState.inner_eq_sum, phaseShift_apply, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc
    (walshSign c y : ℂ) * starRingEnd ℂ (ψ y) * ((walshSign c y : ℂ) * φ y)
        = ((walshSign c y * walshSign c y : ℝ) : ℂ) * (starRingEnd ℂ (ψ y) * φ y) := by
            rw [Complex.ofReal_mul]; ring
    _ = starRingEnd ℂ (ψ y) * φ y := by
            rw [walshSign_mul_self, Complex.ofReal_one, one_mul]

/-- Applying `wht m` after `xorShift c` equals applying `phaseShift c` after `wht m`. -/
theorem wht_xorShift {m : ℕ} (c : BitVec m) (ψ : QState (BitVec m)) :
    wht m (xorShift c ψ) = phaseShift c (wht m ψ) := by
  ext a
  simp only [wht_apply, xorShift_apply, phaseShift_apply]
  have hsum :
      ∑ b : BitVec m, (walshSign a b : ℂ) * ψ (b ^^^ c) =
        (walshSign c a : ℂ) * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b := by
    have hreidx :
        ∑ b : BitVec m, (walshSign a b : ℂ) * ψ (b ^^^ c) =
          ∑ b : BitVec m, (walshSign a (b ^^^ c) : ℂ) * ψ b := by
      refine Fintype.sum_equiv (bitVecXorEquiv c) _ _ fun b => ?_
      change (walshSign a b : ℂ) * ψ (b ^^^ c) = (walshSign a ((b ^^^ c) ^^^ c) : ℂ) * ψ (b ^^^ c)
      simp [BitVec.xor_assoc]
    rw [hreidx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [walshSign_add_right, walshSign_symm a c, Complex.ofReal_mul]
    ring
  rw [hsum]
  ring

/-- **Fourier shift property.** Conjugating computational-basis XOR by `c` with `wht m` produces
diagonal phase multiplication by `walshSign c`. -/
theorem wht_xor_shift {m : ℕ} (c : BitVec m) :
    (wht m).comp ((xorShift c).comp (wht m)) = phaseShift c := by
  ext ψ y
  change wht m (xorShift c (wht m ψ)) y = phaseShift c ψ y
  rw [wht_xorShift, wht_wht]

/-- The uniform superposition `|0̂⟩` over `BitVec m`, with amplitude `1 / √(2 ^ m)` on every
bitvector. -/
noncomputable def uniformState (m : ℕ) : QState (BitVec m) :=
  WithLp.toLp 2 fun _ => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)

/-- Every coordinate of `uniformState m` equals `1 / √(2 ^ m)`. -/
@[simp] theorem uniformState_apply (m : ℕ) (y : BitVec m) :
    uniformState m y = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := rfl

/-- The uniform superposition `uniformState m` has unit norm. -/
theorem norm_uniformState (m : ℕ) : ‖uniformState m‖ = 1 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖uniformState m‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq]
    simp only [uniformState_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)), Finset.sum_const, Finset.card_univ,
      card_bitVec, nsmul_eq_mul]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos), Nat.cast_pow, Nat.cast_ofNat]
    field_simp [ne_of_gt hpos]
  have hnn : 0 ≤ ‖uniformState m‖ := norm_nonneg _
  nlinarith

/-- `wht m` maps the zero basis state `|0⟩` to the uniform superposition `|0̂⟩`. -/
theorem wht_zero_eq_uniform (m : ℕ) :
    wht m (QState.basis (0 : BitVec m)) = uniformState m := by
  ext a
  rw [wht_apply, uniformState_apply]
  rw [Finset.sum_eq_single (0 : BitVec m)]
  · have h0 : (0 : BitVec m) = 0#m := rfl
    simp [QState.basis, h0]
  · intro b _ hb
    have hne : b ≠ 0#m := hb
    simp [QState.basis, hne]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : BitVec m)) hmem

/-- `wht m` maps the uniform superposition `|0̂⟩` back to the zero basis state `|0⟩`. -/
theorem wht_uniform_eq_zero (m : ℕ) :
    wht m (uniformState m) = QState.basis (0 : BitVec m) := by
  rw [← wht_zero_eq_uniform, wht_wht]

end Xiphos.QROM
