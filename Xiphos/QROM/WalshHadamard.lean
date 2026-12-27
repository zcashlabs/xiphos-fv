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

Defines the `m`-qubit Walsh–Hadamard transform `wht m` on `QState (BitVec m)` and proves character
orthogonality, self-adjointness, involutivity, unitarity, and the Fourier shift identity.

## What is here

* `bitVecEquivFin`, `instFintypeBitVec`, `card_bitVec`, and `bitVecXorEquiv`.
* `bitInner` and `walshSign` with homomorphism laws and orthogonality (`sum_walshSign_eq`).
* `wht` with `wht_selfAdjoint`, `wht_involutive`, and `wht_isUnitary`.
* `xorShift`, `phaseShift`, `wht_xor_shift`, and `uniformState` (`wht_zero_eq_uniform`).
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Canonical finiteness of `BitVec m` -/

/-- Equivalence between `BitVec m` and `Fin (2 ^ m)`. -/
def bitVecEquivFin (m : ℕ) : BitVec m ≃ Fin (2 ^ m) :=
  ⟨BitVec.toFin, BitVec.ofFin, fun a => by simp, fun i => by simp⟩

/-- Canonical `Fintype` instance on `BitVec m`. -/
instance instFintypeBitVec (m : ℕ) : Fintype (BitVec m) :=
  Fintype.ofEquiv (Fin (2 ^ m)) (bitVecEquivFin m).symm

/-- `Fintype.card (BitVec m) = 2 ^ m`. -/
theorem card_bitVec (m : ℕ) : Fintype.card (BitVec m) = 2 ^ m := by
  rw [Fintype.card_congr (bitVecEquivFin m), Fintype.card_fin]

/-- XOR with `c` is a self-inverse bijection on `BitVec m`. -/
def bitVecXorEquiv {m : ℕ} (c : BitVec m) : BitVec m ≃ BitVec m :=
  ⟨(· ^^^ c), (· ^^^ c), fun x => by simp [BitVec.xor_assoc], fun x => by simp [BitVec.xor_assoc]⟩

/-! ## Binary inner-product parity and Walsh characters -/

/-- Number of bit positions where both `a` and `b` are `1`. -/
def bitInner {m : ℕ} (a b : BitVec m) : ℕ :=
  ∑ i : Fin m, if (a.getLsbD i.val && b.getLsbD i.val) then 1 else 0

/-- `bitInner` is symmetric. -/
theorem bitInner_comm {m : ℕ} (a b : BitVec m) : bitInner a b = bitInner b a := by
  exact Finset.sum_congr rfl fun i _ => by rw [Bool.and_comm]

/-- `bitInner 0 b = 0`. -/
@[simp] theorem bitInner_zero_left {m : ℕ} (b : BitVec m) : bitInner (0#m) b = 0 := by
  simp [bitInner]

/-- `bitInner a 0 = 0`. -/
@[simp] theorem bitInner_zero_right {m : ℕ} (a : BitVec m) : bitInner a (0#m) = 0 := by
  simp [bitInner]

/-- Walsh character sign `(-1) ^ ⟨a, b⟩₂ ∈ {1, -1}` on `BitVec m`. -/
noncomputable def walshSign {m : ℕ} (a b : BitVec m) : ℝ :=
  (-1 : ℝ) ^ bitInner a b

/-- Product expansion of `walshSign a b` over bit positions. -/
theorem walshSign_eq_prod {m : ℕ} (a b : BitVec m) :
    walshSign a b =
      ∏ i : Fin m, (-1 : ℝ) ^ (if (a.getLsbD i.val && b.getLsbD i.val) then 1 else 0) := by
  rw [walshSign, bitInner, Finset.prod_pow_eq_pow_sum]

/-- `walshSign` is symmetric. -/
theorem walshSign_symm {m : ℕ} (a b : BitVec m) : walshSign a b = walshSign b a := by
  rw [walshSign, walshSign, bitInner_comm]

/-- `walshSign 0 b = 1`. -/
@[simp] theorem walshSign_zero_left {m : ℕ} (b : BitVec m) : walshSign (0#m) b = 1 := by
  rw [walshSign, bitInner_zero_left, pow_zero]

/-- `walshSign a 0 = 1`. -/
@[simp] theorem walshSign_zero_right {m : ℕ} (a : BitVec m) : walshSign a (0#m) = 1 := by
  rw [walshSign, bitInner_zero_right, pow_zero]

/-- Character homomorphism on the left: `walshSign (a ^^^ b) c = walshSign a c * walshSign b c`. -/
theorem walshSign_add_left {m : ℕ} (a b c : BitVec m) :
    walshSign (a ^^^ b) c = walshSign a c * walshSign b c := by
  simp_rw [walshSign_eq_prod, ← Finset.prod_mul_distrib]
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
  simp [walshSign]

/-- Every Walsh character sign has complex norm `1`. -/
@[simp] theorem norm_walshSign_complex {m : ℕ} (a b : BitVec m) : ‖(walshSign a b : ℂ)‖ = 1 := by
  simp [Complex.norm_real]

/-- **Walsh character orthogonality.** `∑ x, walshSign a x` equals `2 ^ m` at `a = 0` and `0`
otherwise. -/
theorem sum_walshSign_eq {m : ℕ} (a : BitVec m) :
    ∑ x : BitVec m, walshSign a x = if a = 0 then (2 ^ m : ℝ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [show (0 : BitVec m) = 0#m from rfl, card_bitVec]
  · simp only [ha, ↓reduceIte]
    -- Pick a set bit `i` of `a`; shifting by `twoPow m i` negates the character sum.
    have hex : ∃ i : Fin m, a.getLsbD i.val = true := by
      by_contra hnone; push Not at hnone
      apply ha; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hnone ⟨k, hk⟩]
    rcases hex with ⟨i, hi⟩
    set e : BitVec m := BitVec.twoPow m i.val
    have he : walshSign a e = -1 := by
      have hinner : bitInner a e = 1 := by
        rw [bitInner, Finset.sum_eq_single i]
        · simp [e, i.isLt, hi]
        · intro j _ hji; simp [e, show j.val ≠ i.val from fun h => hji (Fin.ext h)]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [walshSign, hinner, pow_one]
    have hshift : ∑ x : BitVec m, walshSign a x = ∑ x : BitVec m, walshSign a (x ^^^ e) :=
      (Fintype.sum_equiv (bitVecXorEquiv e) _ _ fun _ => rfl).symm
    have hneg : ∑ x : BitVec m, walshSign a (x ^^^ e) = -(∑ x : BitVec m, walshSign a x) := by
      simp_rw [walshSign_add_right a _ e, he, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Complex-valued Walsh character orthogonality. -/
theorem sum_walshSign_complex_eq {m : ℕ} (a : BitVec m) :
    ∑ x : BitVec m, (walshSign a x : ℂ) = if a = 0 then ((2 ^ m : ℝ) : ℂ) else 0 := by
  rw [← Complex.ofReal_sum, sum_walshSign_eq]; split_ifs <;> simp

/-- Product character orthogonality: `∑ b, walshSign a b * walshSign b c = 2^m · δ_{a,c}`. -/
theorem sum_walshSign_mul_eq {m : ℕ} (a c : BitVec m) :
    ∑ b : BitVec m, walshSign a b * walshSign b c = if a = c then (2 ^ m : ℝ) else 0 := by
  have hrew : ∑ b : BitVec m, walshSign a b * walshSign b c =
      ∑ b : BitVec m, walshSign (a ^^^ c) b :=
    Finset.sum_congr rfl fun b _ => by rw [walshSign_add_left, walshSign_symm b c]
  have hiff : (a ^^^ c = 0) ↔ (a = c) := by
    refine ⟨fun h => ?_, fun h => h ▸ BitVec.xor_self⟩
    simpa [BitVec.xor_assoc] using congrArg (· ^^^ c) h
  rw [hrew, sum_walshSign_eq, if_congr hiff rfl rfl]

/-! ## Walsh–Hadamard operator -/

/-- Positivity of `√(2 ^ m)`. -/
theorem sqrt_two_pow_pos (m : ℕ) : 0 < Real.sqrt (2 ^ m : ℝ) :=
  Real.sqrt_pos.mpr (by positivity)

/-- The `m`-qubit Walsh–Hadamard operator with entries `walshSign a b / √(2 ^ m)`. -/
noncomputable def wht (m : ℕ) : QState (BitVec m) →ₗ[ℂ] QState (BitVec m) where
  toFun ψ := WithLp.toLp 2 fun a =>
    ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b
  map_add' ψ φ := by
    ext a
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext a
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- Coordinate formula for `wht m ψ`. -/
theorem wht_apply (m : ℕ) (ψ : QState (BitVec m)) (a : BitVec m) :
    wht m ψ a =
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b := rfl

/-- `wht m` is self-adjoint. -/
theorem wht_selfAdjoint (m : ℕ) (ψ φ : QState (BitVec m)) :
    ⟪wht m ψ, φ⟫_ℂ = ⟪ψ, wht m φ⟫_ℂ := by
  simp only [QState.inner_eq_sum, wht_apply, map_mul, map_sum, Complex.conj_ofReal]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [walshSign_symm]; ring

/-- Applying `wht m` twice recovers `ψ`. -/
theorem wht_wht (m : ℕ) (ψ : QState (BitVec m)) : wht m (wht m ψ) = ψ := by
  ext a
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) =
      ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hpos)]
  simp only [wht_apply]
  have hcalc :
      ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
        ∑ b : BitVec m, (walshSign a b : ℂ) *
          (((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) *
            ∑ c : BitVec m, (walshSign b c : ℂ) * ψ c)
        = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) *
            ∑ c : BitVec m,
              ((∑ b : BitVec m, walshSign a b * walshSign b c : ℝ) : ℂ) * ψ c := by
    rw [← hsq, mul_assoc]; congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hcalc]
  simp_rw [sum_walshSign_mul_eq]
  rw [Finset.sum_eq_single a (fun c _ hca => by simp [hca.symm]) (by simp)]
  simp only [↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul]
  rw [one_div_mul_cancel (ne_of_gt hpos), Complex.ofReal_one, one_mul]

/-- **Involutivity:** `(wht m).comp (wht m) = LinearMap.id`. -/
theorem wht_involutive (m : ℕ) : (wht m).comp (wht m) = LinearMap.id := by
  ext ψ a; exact congrArg (· a) (wht_wht m ψ)

/-- **Unitarity:** `wht m` preserves inner products. -/
theorem wht_isUnitary (m : ℕ) : IsUnitary (wht m) := fun ψ φ => by
  rw [wht_selfAdjoint, wht_wht]

/-! ## Fourier shift property and uniform superposition -/

/-- Computational-basis XOR shift `|y⟩ ↦ |y ^^^ c⟩`. -/
def xorShift {m : ℕ} (c : BitVec m) : QState (BitVec m) →ₗ[ℂ] QState (BitVec m) where
  toFun ψ := WithLp.toLp 2 fun y => ψ (y ^^^ c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate formula for `xorShift c ψ`. -/
@[simp] theorem xorShift_apply {m : ℕ} (c : BitVec m) (ψ : QState (BitVec m)) (y : BitVec m) :
    xorShift c ψ y = ψ (y ^^^ c) := rfl

/-- `xorShift c` is involutive. -/
theorem xorShift_involutive {m : ℕ} (c : BitVec m) :
    (xorShift c).comp (xorShift c) = LinearMap.id := by
  ext ψ y; simp [LinearMap.comp_apply, BitVec.xor_assoc]

/-- `xorShift c` is unitary. -/
theorem xorShift_isUnitary {m : ℕ} (c : BitVec m) : IsUnitary (xorShift c) := fun ψ φ => by
  simp only [QState.inner_eq_sum, xorShift_apply]
  exact Fintype.sum_equiv (bitVecXorEquiv c) _ _ fun _ => rfl

/-- Fourier-basis diagonal phase operator multiplying coordinate `y` by `walshSign c y`. -/
noncomputable def phaseShift {m : ℕ} (c : BitVec m) : QState (BitVec m) →ₗ[ℂ] QState (BitVec m) where
  toFun ψ := WithLp.toLp 2 fun y => (walshSign c y : ℂ) * ψ y
  map_add' ψ φ := by ext y; simp [mul_add]
  map_smul' a ψ := by ext y; simp [mul_left_comm]

/-- Coordinate formula for `phaseShift c ψ`. -/
@[simp] theorem phaseShift_apply {m : ℕ} (c : BitVec m) (ψ : QState (BitVec m)) (y : BitVec m) :
    phaseShift c ψ y = (walshSign c y : ℂ) * ψ y := rfl

/-- `phaseShift c` is involutive. -/
theorem phaseShift_involutive {m : ℕ} (c : BitVec m) :
    (phaseShift c).comp (phaseShift c) = LinearMap.id := by
  ext ψ y
  simp only [LinearMap.comp_apply, LinearMap.id_apply, phaseShift_apply, ← mul_assoc,
    ← Complex.ofReal_mul, walshSign_mul_self, Complex.ofReal_one, one_mul]

/-- `phaseShift c` is unitary. -/
theorem phaseShift_isUnitary {m : ℕ} (c : BitVec m) : IsUnitary (phaseShift c) := fun ψ φ => by
  simp only [QState.inner_eq_sum, phaseShift_apply, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc (walshSign c y : ℂ) * starRingEnd ℂ (ψ y) * ((walshSign c y : ℂ) * φ y)
      = ((walshSign c y * walshSign c y : ℝ) : ℂ) * (starRingEnd ℂ (ψ y) * φ y) := by
          rw [Complex.ofReal_mul]; ring
    _ = starRingEnd ℂ (ψ y) * φ y := by rw [walshSign_mul_self, Complex.ofReal_one, one_mul]

/-- Intertwining identity: `wht m (xorShift c ψ) = phaseShift c (wht m ψ)`. -/
theorem wht_xorShift {m : ℕ} (c : BitVec m) (ψ : QState (BitVec m)) :
    wht m (xorShift c ψ) = phaseShift c (wht m ψ) := by
  ext a
  simp only [wht_apply, xorShift_apply, phaseShift_apply]
  have hreidx : ∑ b : BitVec m, (walshSign a b : ℂ) * ψ (b ^^^ c) =
      ∑ b : BitVec m, (walshSign a (b ^^^ c) : ℂ) * ψ b :=
    Fintype.sum_equiv (bitVecXorEquiv c) _ _ fun b => by
      change (walshSign a b : ℂ) * ψ (b ^^^ c) = (walshSign a ((b ^^^ c) ^^^ c) : ℂ) * ψ (b ^^^ c)
      simp [BitVec.xor_assoc]
  rw [hreidx]
  have hfac : ∑ b : BitVec m, (walshSign a (b ^^^ c) : ℂ) * ψ b =
      (walshSign c a : ℂ) * ∑ b : BitVec m, (walshSign a b : ℂ) * ψ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [walshSign_add_right, walshSign_symm a c, Complex.ofReal_mul]; ring
  rw [hfac]; ring

/-- **Fourier shift property.** Conjugating `xorShift c` by `wht m` yields `phaseShift c`. -/
theorem wht_xor_shift {m : ℕ} (c : BitVec m) :
    (wht m).comp ((xorShift c).comp (wht m)) = phaseShift c := by
  ext ψ y
  change wht m (xorShift c (wht m ψ)) y = phaseShift c ψ y
  rw [wht_xorShift, wht_wht]

/-- The uniform superposition `|0̂⟩` over `BitVec m`. -/
noncomputable def uniformState (m : ℕ) : QState (BitVec m) :=
  WithLp.toLp 2 fun _ => ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ)

/-- Coordinate formula for `uniformState m`. -/
@[simp] theorem uniformState_apply (m : ℕ) (y : BitVec m) :
    uniformState m y = ((1 / Real.sqrt (2 ^ m : ℝ) : ℝ) : ℂ) := rfl

/-- `uniformState m` has unit norm. -/
theorem norm_uniformState (m : ℕ) : ‖uniformState m‖ = 1 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsq : ‖uniformState m‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq]
    simp only [uniformState_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)), Finset.sum_const, Finset.card_univ,
      card_bitVec, nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos),
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp [ne_of_gt hpos]
  nlinarith [norm_nonneg (uniformState m)]

/-- `wht m |0⟩ = |0̂⟩`. -/
theorem wht_zero_eq_uniform (m : ℕ) : wht m (QState.basis (0 : BitVec m)) = uniformState m := by
  ext a
  rw [wht_apply, uniformState_apply,
    Finset.sum_eq_single (0 : BitVec m)
      (fun b _ hb => by have hne : b ≠ 0#m := hb; simp [QState.basis, hne]) (by simp)]
  simp [QState.basis, show (0 : BitVec m) = 0#m from rfl]

/-- `wht m |0̂⟩ = |0⟩`. -/
theorem wht_uniform_eq_zero (m : ℕ) : wht m (uniformState m) = QState.basis (0 : BitVec m) := by
  rw [← wht_zero_eq_uniform, wht_wht]

end Xiphos.QROM
