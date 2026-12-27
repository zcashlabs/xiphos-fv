module

public import Xiphos.Params
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Kopis polynomial rings, module arithmetic, and rounding maps

This module formalizes the power-of-two negacyclic polynomial rings `R_m = (ℤ/mℤ)[X] / (X^n + 1)`
used by Kopis and Xiphos, module vectors and matrices over `Poly R n`, and the exact rounding,
compression, bit-shift, and message-decoding maps from `vendor/kopis/src/pke.rs`.

## What is here

* `Poly R n`: computable representation of `R[X] / (X^n + 1)` as `Fin n → R` with negacyclic
  convolution multiplication and a computable `CommRing` instance when `[NeZero n]`.
* `Poly.map`: ring homomorphism induced by coefficient-wise maps `R →+* S`.
* `VecR`, `MatR`, `matTranspose`, `vecDot`, `matVecMul`: module vectors and matrices over
  `Poly R n`, with linearity lemmas and the transpose inner-product identity
  `vecDot_matTranspose_mul`: `(Aᵀ * s) ⋅ s' = s ⋅ (A * s')`.
* `scaleUpCoeff` / `scaleUpPoly` / `scaleUpVec`: exact `2 ^ (logQ - logP)` lift from `R_p` into
  `R_q`, with injectivity and compatibility with `ZMod.castHom` reduction.
* Centered integer representatives `centeredVal` and the Kopis compression/decoding maps
  `compressToRpCoeff` (`CompressToR10`), `compressToRTCoeff` (`CompressToRt`), `shiftLeftFromT`,
  `encodeMsgCoeff`, and `decodeMsgCoeff` (`DecodeMsg`), together with exact rounding-error
  identities and `∞`-norm error bounds.
-/

namespace Xiphos.Kopis

open scoped BigOperators

/-! ## Negacyclic polynomial ring `R[X] / (X^n + 1)` -/

/-- An element of the negacyclic polynomial ring `R[X] / (X^n + 1)`, stored in ascending
coefficient order (`coeff 0` is the constant term), matching `RingElem` in
`vendor/kopis/src/arithmetic/plain_arith.rs`. -/
@[ext]
structure Poly (R : Type*) (n : ℕ) where
  /-- Coefficient of `X^i` for `i : Fin n`. -/
  coeff : Fin n → R

namespace Poly

section Additive

variable {R : Type*} {n : ℕ}

/-- Coefficient-wise zero polynomial. -/
def zero [Zero R] : Poly R n := ⟨fun _ => 0⟩

/-- Coefficient-wise polynomial addition. -/
def add [Add R] (f g : Poly R n) : Poly R n := ⟨fun i => f.coeff i + g.coeff i⟩

/-- Coefficient-wise polynomial negation. -/
def neg [Neg R] (f : Poly R n) : Poly R n := ⟨fun i => -f.coeff i⟩

/-- Coefficient-wise polynomial subtraction. -/
def sub [Sub R] (f g : Poly R n) : Poly R n := ⟨fun i => f.coeff i - g.coeff i⟩

/-- `Zero` instance for `Poly R n`. -/
instance [Zero R] : Zero (Poly R n) := ⟨zero⟩
/-- `Add` instance for `Poly R n`. -/
instance [Add R] : Add (Poly R n) := ⟨add⟩
/-- `Neg` instance for `Poly R n`. -/
instance [Neg R] : Neg (Poly R n) := ⟨neg⟩
/-- `Sub` instance for `Poly R n`. -/
instance [Sub R] : Sub (Poly R n) := ⟨sub⟩

/-- Coefficients of the zero polynomial are `0`. -/
@[simp] theorem zero_coeff [Zero R] (i : Fin n) : (0 : Poly R n).coeff i = 0 := rfl

/-- Addition acts coefficient-wise. -/
@[simp] theorem add_coeff [Add R] (f g : Poly R n) (i : Fin n) :
    (f + g).coeff i = f.coeff i + g.coeff i := rfl

/-- Negation acts coefficient-wise. -/
@[simp] theorem neg_coeff [Neg R] (f : Poly R n) (i : Fin n) :
    (-f).coeff i = -f.coeff i := rfl

/-- Subtraction acts coefficient-wise. -/
@[simp] theorem sub_coeff [Sub R] (f g : Poly R n) (i : Fin n) :
    (f - g).coeff i = f.coeff i - g.coeff i := rfl

/-- Apply a function to every coefficient of a polynomial. -/
def map {S : Type*} (φ : R → S) (f : Poly R n) : Poly S n :=
  ⟨fun i => φ (f.coeff i)⟩

/-- Coefficient extraction after `Poly.map`. -/
@[simp] theorem map_coeff {S : Type*} (φ : R → S) (f : Poly R n) (i : Fin n) :
    (f.map φ).coeff i = φ (f.coeff i) := rfl

/-- `Poly.map` preserves equality on the identity function. -/
theorem map_id (f : Poly R n) : f.map id = f := rfl

/-- `Poly.map` composes functorially. -/
theorem map_comp {S T : Type*} (ψ : S → T) (φ : R → S) (f : Poly R n) :
    (f.map φ).map ψ = f.map (ψ ∘ φ) := rfl

/-- `Poly R n` forms an `AddCommGroup` when `R` does. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (Poly R n) where
  add_assoc f g h := by ext i; exact add_assoc _ _ _
  zero_add f := by ext i; exact zero_add _
  add_zero f := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext i; exact neg_add_cancel _
  sub_eq_add_neg f g := by ext i; exact sub_eq_add_neg _ _
  add_comm f g := by ext i; exact add_comm _ _

/-- Finite sums of polynomials evaluate coefficient-wise. -/
@[simp] theorem sum_coeff [AddCommGroup R] {ι : Type*} (s : Finset ι) (f : ι → Poly R n)
    (k : Fin n) : (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Additive

section Multiplicative

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Negacyclic unit polynomial `1` (constant term `1`, all higher terms `0`), defined whenever
`n ≠ 0`. -/
def one [NeZero n] : Poly R n :=
  ⟨fun i => if i.val = 0 then 1 else 0⟩

/-- `One` instance for `Poly R n`. -/
instance [NeZero n] : One (Poly R n) := ⟨one⟩

/-- Coefficient extraction for the unit polynomial `1`. -/
@[simp] theorem one_coeff [NeZero n] (i : Fin n) :
    (1 : Poly R n).coeff i = if i.val = 0 then 1 else 0 := rfl

/-- Negacyclic sign `(-1) ^ (m / n)` from reducing `X^m` modulo `X^n + 1`. -/
def negacyclicSign (R : Type*) [Ring R] (n m : ℕ) : R :=
  (-1 : R) ^ (m / n)

/-- Negacyclic convolution product in `R[X] / (X^n + 1)`.

For each output degree `k`, terms with `i ≤ k` wrap without sign flip (`j = k - i`), while terms
with `i > k` wrap modulo `X^n = -1` (`j = n + k - i`) with a sign flip. -/
def mul (f g : Poly R n) : Poly R n :=
  ⟨fun k =>
    ∑ i : Fin n,
      if h : i.val ≤ k.val then
        f.coeff i * g.coeff ⟨k.val - i.val, by omega⟩
      else
        -(f.coeff i * g.coeff ⟨n + k.val - i.val, by omega⟩)⟩

/-- `Mul` instance for `Poly R n` via negacyclic convolution. -/
instance : Mul (Poly R n) := ⟨mul⟩

/-- Coefficient formula for negacyclic multiplication. -/
theorem mul_coeff (f g : Poly R n) (k : Fin n) :
    (f * g).coeff k =
      ∑ i : Fin n,
        if h : i.val ≤ k.val then
          f.coeff i * g.coeff ⟨k.val - i.val, by omega⟩
        else
          -(f.coeff i * g.coeff ⟨n + k.val - i.val, by omega⟩) := rfl

/-- Equivalent double-sum form of negacyclic multiplication, summing over all pairs `(i, j)` with
`(i + j) % n = k` weighted by `(-1) ^ ((i + j) / n)`.

Used to prove associativity and commutativity cleanly without quotient-ring boilerplate. -/
theorem mul_coeff_eq_double_sum (f g : Poly R n) (k : Fin n) :
    (f * g).coeff k =
      ∑ i : Fin n, ∑ j : Fin n,
        if (i.val + j.val) % n = k.val then
          negacyclicSign R n (i.val + j.val) * (f.coeff i * g.coeff j)
        else 0 := by
  rw [mul_coeff]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val ≤ k.val
  · -- Only `j = k - i` satisfies `(i + j) % n = k`, with `i + j = k < n`.
    let j0 : Fin n := ⟨k.val - i.val, by omega⟩
    have hj0_mod : (i.val + j0.val) % n = k.val := by
      have : i.val + j0.val = k.val := by dsimp [j0]; omega
      rw [this, Nat.mod_eq_of_lt k.isLt]
    have hj0_div : (i.val + j0.val) / n = 0 := by
      have : i.val + j0.val < n := by dsimp [j0]; omega
      exact Nat.div_eq_of_lt this
    have huniq : ∀ j : Fin n, j ≠ j0 → (i.val + j.val) % n ≠ k.val := by
      intro j hj hmod
      apply hj
      ext
      dsimp [j0]
      have hi := i.isLt
      have hjlt := j.isLt
      have hk := k.isLt
      by_cases hsum : i.val + j.val < n
      · rw [Nat.mod_eq_of_lt hsum] at hmod
        omega
      · have hmod' : (i.val + j.val) % n = i.val + j.val - n := by
          have h1 : i.val + j.val = (i.val + j.val - n) + n := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod'] at hmod
        omega
    rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single j0]
    · simp [negacyclicSign, hj0_mod, hj0_div, j0]
    · intro j _ hj
      simp [huniq j hj]
    · intro hmem
      exact absurd (Finset.mem_univ j0) hmem
  · -- Only `j = n + k - i` satisfies `(i + j) % n = k`, with `n ≤ i + j = n + k < 2 * n`.
    let j0 : Fin n := ⟨n + k.val - i.val, by omega⟩
    have hj0_sum : i.val + j0.val = k.val + n := by dsimp [j0]; omega
    have hj0_mod : (i.val + j0.val) % n = k.val := by
      rw [hj0_sum, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hj0_div : (i.val + j0.val) / n = 1 := by
      have hn : 0 < n := k.pos
      rw [hj0_sum, Nat.add_div_right _ hn, Nat.div_eq_of_lt k.isLt]
    have huniq : ∀ j : Fin n, j ≠ j0 → (i.val + j.val) % n ≠ k.val := by
      intro j hj hmod
      apply hj
      ext
      dsimp [j0]
      have hi := i.isLt
      have hjlt := j.isLt
      have hk := k.isLt
      by_cases hsum : i.val + j.val < n
      · rw [Nat.mod_eq_of_lt hsum] at hmod
        omega
      · have hmod' : (i.val + j.val) % n = i.val + j.val - n := by
          have h1 : i.val + j.val = (i.val + j.val - n) + n := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod'] at hmod
        omega
    rw [dite_eq_right_of_eq_false (eq_false h), Finset.sum_eq_single j0]
    · simp [negacyclicSign, hj0_mod, hj0_div, j0]
    · intro j _ hj
      simp [huniq j hj]
    · intro hmem
      exact absurd (Finset.mem_univ j0) hmem

/-- Negacyclic multiplication is commutative. -/
theorem mul_comm (f g : Poly R n) : f * g = g * f := by
  ext k
  rw [mul_coeff_eq_double_sum, mul_coeff_eq_double_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm i.val j.val, _root_.mul_comm (f.coeff i) (g.coeff j)]

/-- Triple-product expansion `(f * g) * h` into a symmetric triple sum weighted by
`(-1) ^ ((a + b + c) / n)`. -/
private theorem mul_assoc_lhs (f g h : Poly R n) (k : Fin n) :
    ((f * g) * h).coeff k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (if (a.val + b.val + c.val) % n = k.val then
          negacyclicSign R n (a.val + b.val + c.val) * (f.coeff a * g.coeff b * h.coeff c)
        else 0) := by
  have hn : 0 < n := k.pos
  let F : Fin n → Fin n → Fin n → Fin n → R := fun m c a b =>
    if (m.val + c.val) % n = k.val then
      if (a.val + b.val) % n = m.val then
        negacyclicSign R n (m.val + c.val) *
          (negacyclicSign R n (a.val + b.val) * (f.coeff a * g.coeff b * h.coeff c))
      else 0
    else 0
  have h1 : ((f * g) * h).coeff k =
      ∑ m : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, F m c a b := by
    rw [mul_coeff_eq_double_sum]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro c _
    rw [mul_coeff_eq_double_sum]
    by_cases hmc : (m.val + c.val) % n = k.val
    · simp only [hmc, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      dsimp only [F]
      simp only [hmc, ↓reduceIte]
      by_cases hab : (a.val + b.val) % n = m.val
      · simp only [hab, ↓reduceIte, _root_.mul_assoc]
      · simp [hab]
    · simp [F, hmc]
  have h2 : (∑ m : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, F m c a b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ m : Fin n, F m c a b := by
    -- Move `m` across `c`, `a`, `b` in three `Finset.sum_comm` steps.
    calc
      ∑ m : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, F m c a b
          = ∑ c : Fin n, ∑ m : Fin n, ∑ a : Fin n, ∑ b : Fin n, F m c a b := Finset.sum_comm
      _ = ∑ c : Fin n, ∑ a : Fin n, ∑ m : Fin n, ∑ b : Fin n, F m c a b := by
            apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm
      _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ m : Fin n, F m c a b := by
            apply Finset.sum_congr rfl; intro c _
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
      _ = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, ∑ m : Fin n, F m c a b := Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ m : Fin n, F m c a b := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
  rw [h1, h2]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  let m0 : Fin n := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single m0]
  · dsimp only [F]
    have hmod : (m0.val + c.val) % n = (a.val + b.val + c.val) % n := by
      dsimp [m0]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv : (a.val + b.val + c.val) / n = (a.val + b.val) / n + (m0.val + c.val) / n := by
      dsimp [m0]
      have hdecomp : a.val + b.val = n * ((a.val + b.val) / n) + (a.val + b.val) % n :=
        (Nat.div_add_mod (a.val + b.val) n).symm
      calc
        (a.val + b.val + c.val) / n
            = (n * ((a.val + b.val) / n) + ((a.val + b.val) % n + c.val)) / n := by
              conv_lhs => rw [hdecomp, Nat.add_assoc]
        _ = (a.val + b.val) / n + ((a.val + b.val) % n + c.val) / n :=
              Nat.mul_add_div hn _ _
    have hsign : negacyclicSign R n (m0.val + c.val) * negacyclicSign R n (a.val + b.val) =
        negacyclicSign R n (a.val + b.val + c.val) := by
      unfold negacyclicSign
      rw [← pow_add, Nat.add_comm, ← hdiv]
    rw [hmod]
    have hm0eq : (a.val + b.val) % n = m0.val := rfl
    simp only [hm0eq, ↓reduceIte]
    by_cases hk : (a.val + b.val + c.val) % n = k.val
    · simp only [hk, ↓reduceIte, ← _root_.mul_assoc, hsign]
    · simp [hk]
  · intro m _ hm
    dsimp only [F]
    have hne : (a.val + b.val) % n ≠ m.val := fun heq => hm (Fin.ext heq.symm)
    split_ifs <;> simp
  · intro hmem
    exact absurd (Finset.mem_univ m0) hmem

/-- Negacyclic multiplication is associative. -/
theorem mul_assoc (f g h : Poly R n) : (f * g) * h = f * (g * h) := by
  ext k
  rw [mul_assoc_lhs]
  have hrhs : (f * (g * h)).coeff k = ((g * h) * f).coeff k := by
    rw [mul_comm f (g * h)]
  rw [hrhs, mul_assoc_lhs]
  -- Permute `(a, b, c)` to `(b, c, a)`.
  let G : Fin n → Fin n → Fin n → R := fun a b c =>
    if (a.val + b.val + c.val) % n = k.val then
      negacyclicSign R n (a.val + b.val + c.val) * (f.coeff a * g.coeff b * h.coeff c)
    else 0
  change (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, G a b c) = _
  calc
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, G a b c
        = ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, G a b c := Finset.sum_comm
    _ = ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n, G a b c := by
          apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
    _ = ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n,
          (if (b.val + c.val + a.val) % n = k.val then
            negacyclicSign R n (b.val + c.val + a.val) * (g.coeff b * h.coeff c * f.coeff a)
          else 0) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro a _
          dsimp only [G]
          have hsum : a.val + b.val + c.val = b.val + c.val + a.val := by omega
          rw [hsum]
          split_ifs
          · congr 1
            rw [_root_.mul_comm (f.coeff a) (g.coeff b), _root_.mul_assoc,
              _root_.mul_comm (f.coeff a) (h.coeff c), ← _root_.mul_assoc]
          · rfl

/-- Left distributivity of negacyclic multiplication over addition. -/
theorem left_distrib (f g h : Poly R n) : f * (g + h) = f * g + f * h := by
  ext k
  simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [mul_add]
  · rw [mul_add, neg_add]

/-- Right distributivity of negacyclic multiplication over addition. -/
theorem right_distrib (f g h : Poly R n) : (f + g) * h = f * h + g * h := by
  rw [mul_comm, left_distrib, mul_comm h f, mul_comm h g]

/-- Multiplication by `0` on the left yields `0`. -/
theorem zero_mul (f : Poly R n) : (0 : Poly R n) * f = 0 := by
  ext k
  simp [mul_coeff]

/-- Multiplication by `0` on the right yields `0`. -/
theorem mul_zero (f : Poly R n) : f * (0 : Poly R n) = 0 := by
  rw [mul_comm, zero_mul]

/-- Multiplication by `1` on the left is the identity. -/
theorem one_mul [NeZero n] (f : Poly R n) : (1 : Poly R n) * f = f := by
  ext k
  rw [mul_coeff]
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rw [Finset.sum_eq_single z]
  · have hle : z.val ≤ k.val := Nat.zero_le _
    rw [dite_eq_left_of_eq_true (eq_true hle)]
    simp [z]
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    split_ifs <;> simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ z) hmem

/-- Multiplication by `1` on the right is the identity. -/
theorem mul_one [NeZero n] (f : Poly R n) : f * (1 : Poly R n) = f := by
  rw [mul_comm, one_mul]

/-- Computable `CommRing` structure on `Poly R n = R[X] / (X^n + 1)` when `n ≠ 0`. -/
instance instCommRing [NeZero n] : CommRing (Poly R n) where
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_comm := mul_comm

/-- Lifting a ring homomorphism `φ : R →+* S` coefficient-wise yields a ring homomorphism
`Poly R n →+* Poly S n`. -/
def mapRingHom {S : Type*} [CommRing S] [NeZero n] (φ : R →+* S) :
    Poly R n →+* Poly S n where
  toFun := Poly.map φ
  map_one' := by
    ext i
    simp only [map_coeff, one_coeff]
    split_ifs <;> simp
  map_mul' f g := by
    ext k
    simp only [map_coeff, mul_coeff, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  map_zero' := by ext i; simp
  map_add' f g := by ext i; simp

/-- Coefficient-wise evaluation of `mapRingHom`. -/
@[simp] theorem mapRingHom_apply {S : Type*} [CommRing S] [NeZero n] (φ : R →+* S)
    (f : Poly R n) : mapRingHom φ f = f.map φ := rfl

end Multiplicative

end Poly

/-! ## Parameter-indexed ring aliases -/

/-- Full Kopis polynomial ring `R_q = (ℤ / 2^logQ ℤ)[X] / (X^n + 1)` (`R13` in Kopis). -/
abbrev PolyQ (P : XiphosParams) := Poly (ZMod P.q) P.n

/-- Compressed polynomial ring `R_p = (ℤ / 2^logP ℤ)[X] / (X^n + 1)` (`R10` in Kopis). -/
abbrev PolyP (P : XiphosParams) := Poly (ZMod P.p) P.n

/-- Ciphertext message-component ring `R_T = (ℤ / 2^logT ℤ)[X] / (X^n + 1)` (`Rt` in Kopis). -/
abbrev PolyT (P : XiphosParams) := Poly (ZMod P.T) P.n

/-- Message polynomial ring `R_2 = (ℤ / 2ℤ)[X] / (X^n + 1)` (`R1` in Kopis). -/
abbrev Poly2 (P : XiphosParams) := Poly (ZMod 2) P.n

/-- Exact integer negacyclic polynomial ring `ℤ[X] / (X^n + 1)`. -/
abbrev PolyZ (n : ℕ) := Poly ℤ n

/-! ## Module vectors, matrices, transpose, and inner products -/

/-- Length-`ℓ` vector of polynomials in `Poly R n` (`VecR13`, `VecR10` in Kopis). -/
abbrev VecR (R : Type*) (n ℓ : ℕ) := Fin ℓ → Poly R n

/-- Square `ℓ × ℓ` matrix of polynomials in `Poly R n`. -/
abbrev MatR (R : Type*) (n ℓ : ℕ) := Fin ℓ → Fin ℓ → Poly R n

/-- Matrix transpose `(Aᵀ)_{i,j} = A_{j,i}`. -/
def matTranspose {R : Type*} {n ℓ : ℕ} (A : MatR R n ℓ) : MatR R n ℓ :=
  fun i j => A j i

/-- Coefficient-wise vector addition. -/
def vecAdd {R : Type*} [Add R] {n ℓ : ℕ} (u v : VecR R n ℓ) : VecR R n ℓ :=
  fun i => u i + v i

/-- Coefficient-wise vector subtraction. -/
def vecSub {R : Type*} [Sub R] {n ℓ : ℕ} (u v : VecR R n ℓ) : VecR R n ℓ :=
  fun i => u i - v i

/-- Entry-wise map on polynomial vectors. -/
def vecMap {R S : Type*} {n ℓ : ℕ} (φ : R → S) (u : VecR R n ℓ) : VecR S n ℓ :=
  fun i => (u i).map φ

/-- Entry-wise map on polynomial matrices. -/
def matMap {R S : Type*} {n ℓ : ℕ} (φ : R → S) (A : MatR R n ℓ) : MatR S n ℓ :=
  fun i j => (A i j).map φ

/-- Module inner product `u ⋅ v = ∑_{i=0}^{ℓ-1} u_i * v_i` in `Poly R n`. -/
def vecDot {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v : VecR R n ℓ) : Poly R n :=
  ∑ i : Fin ℓ, u i * v i

/-- Matrix-vector product `(A * s)_i = ∑_{j=0}^{ℓ-1} A_{i,j} * s_j` in `VecR R n ℓ`. -/
def matVecMul {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (A : MatR R n ℓ) (s : VecR R n ℓ) :
    VecR R n ℓ :=
  fun i => ∑ j : Fin ℓ, A i j * s j

/-- Transposing a matrix twice returns the original matrix. -/
@[simp] theorem matTranspose_transpose {R : Type*} {n ℓ : ℕ} (A : MatR R n ℓ) :
    matTranspose (matTranspose A) = A := rfl

/-- Inner product is symmetric over a commutative ring. -/
theorem vecDot_comm {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v : VecR R n ℓ) :
    vecDot u v = vecDot v u := by
  unfold vecDot
  apply Finset.sum_congr rfl
  intro i _
  exact Poly.mul_comm (u i) (v i)

/-- Inner product distributes over vector addition on the left. -/
theorem vecDot_add_left {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot (vecAdd u v) w = vecDot u w + vecDot v w := by
  unfold vecDot vecAdd
  simp_rw [Poly.right_distrib, Finset.sum_add_distrib]

/-- Inner product distributes over vector addition on the right. -/
theorem vecDot_add_right {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot u (vecAdd v w) = vecDot u v + vecDot u w := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm v u, vecDot_comm w u]

/-- Inner product distributes over vector subtraction on the left. -/
theorem vecDot_sub_left {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot (vecSub u v) w = vecDot u w - vecDot v w := by
  unfold vecDot vecSub
  simp_rw [sub_mul, Finset.sum_sub_distrib]

/-- Inner product distributes over vector subtraction on the right. -/
theorem vecDot_sub_right {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot u (vecSub v w) = vecDot u v - vecDot u w := by
  rw [vecDot_comm, vecDot_sub_left, vecDot_comm v u, vecDot_comm w u]

/-- Matrix-vector multiplication distributes over vector addition. -/
theorem matVecMul_add {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (A : MatR R n ℓ) (u v : VecR R n ℓ) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i
  unfold matVecMul vecAdd
  simp_rw [Poly.left_distrib, Finset.sum_add_distrib]

/-- **Transpose inner-product identity.** For every matrix `A` and vectors `s`, `s'`,
`(Aᵀ * s) ⋅ s' = s ⋅ (A * s')`.

This is the core algebraic cancellation behind Kopis and Saber PKE decryption: both `b ⋅ s'` and
`b' ⋅ s` approximate the same shared ring element `sᵀ * A * s'`. -/
theorem vecDot_matTranspose_mul {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (A : MatR R n ℓ) (s s' : VecR R n ℓ) :
    vecDot (matVecMul (matTranspose A) s) s' = vecDot s (matVecMul A s') := by
  unfold vecDot matVecMul matTranspose
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Poly.mul_comm (A i j) (s i), Poly.mul_assoc]

/-- Symmetric form of `vecDot_matTranspose_mul`: `(A * s') ⋅ s = (Aᵀ * s) ⋅ s'`. -/
theorem vecDot_matVecMul_comm {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (A : MatR R n ℓ) (s s' : VecR R n ℓ) :
    vecDot (matVecMul A s') s = vecDot (matVecMul (matTranspose A) s) s' := by
  rw [vecDot_comm, vecDot_matTranspose_mul]

/-- A ring homomorphism commutes with module inner products. -/
theorem vecDot_map {R S : Type*} [CommRing R] [CommRing S] {n ℓ : ℕ} [NeZero n]
    (φ : R →+* S) (u v : VecR R n ℓ) :
    (vecDot u v).map φ = vecDot (vecMap φ u) (vecMap φ v) := by
  change Poly.mapRingHom φ (vecDot u v) = vecDot (vecMap φ u) (vecMap φ v)
  unfold vecDot vecMap
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_mul (Poly.mapRingHom φ) (u i) (v i)

/-- A ring homomorphism commutes with matrix-vector multiplication. -/
theorem matVecMul_map {R S : Type*} [CommRing R] [CommRing S] {n ℓ : ℕ} [NeZero n]
    (φ : R →+* S) (A : MatR R n ℓ) (s : VecR R n ℓ) :
    vecMap φ (matVecMul A s) = matVecMul (matMap φ A) (vecMap φ s) := by
  funext i
  change Poly.mapRingHom φ (matVecMul A s i) = matVecMul (matMap φ A) (vecMap φ s) i
  unfold matVecMul matMap vecMap
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact map_mul (Poly.mapRingHom φ) (A i j) (s j)

/-! ## Modulus reduction and `2^(logQ - logP)` scaling between `R_p` and `R_q` -/

/-- Canonical ring reduction `ZMod P.q →+* ZMod P.p`, using `p ∣ q`. -/
def castQP (P : XiphosParams) : ZMod P.q →+* ZMod P.p :=
  ZMod.castHom ⟨2 ^ P.shiftQP, by rw [P.q_eq_shift_mul_p, Nat.mul_comm]⟩ (ZMod P.p)

/-- Lift a coefficient in `ZMod P.p` into `ZMod P.q` by multiplying by `2 ^ (logQ - logP)`. -/
def scaleUpCoeff (P : XiphosParams) (x : ZMod P.p) : ZMod P.q :=
  ((2 ^ P.shiftQP * x.val : ℕ) : ZMod P.q)

/-- Lift a polynomial in `R_p` into `R_q` coefficient-wise by multiplying by `2 ^ (logQ - logP)`. -/
def scaleUpPoly (P : XiphosParams) (f : PolyP P) : PolyQ P :=
  f.map (scaleUpCoeff P)

/-- Lift a vector in `VecR_p` into `VecR_q` entry-wise by multiplying by `2 ^ (logQ - logP)`. -/
def scaleUpVec (P : XiphosParams) (u : VecR (ZMod P.p) P.n P.ℓ) : VecR (ZMod P.q) P.n P.ℓ :=
  vecMap (scaleUpCoeff P) u

/-- `scaleUpCoeff` sends `0` to `0`. -/
@[simp] theorem scaleUpCoeff_zero (P : XiphosParams) : scaleUpCoeff P 0 = 0 := by
  simp [scaleUpCoeff]

/-- `scaleUpCoeff` preserves addition. -/
theorem scaleUpCoeff_add (P : XiphosParams) (x y : ZMod P.p) :
    scaleUpCoeff P (x + y) = scaleUpCoeff P x + scaleUpCoeff P y := by
  unfold scaleUpCoeff
  have hval : (x + y).val = (x.val + y.val) % P.p := ZMod.val_add x y
  rw [hval]
  have hmod : 2 ^ P.shiftQP * ((x.val + y.val) % P.p) =
      (2 ^ P.shiftQP * (x.val + y.val)) % P.q := by
    rw [P.q_eq_shift_mul_p, Nat.mul_mod_mul_left]
  rw [hmod, ZMod.natCast_mod, Nat.mul_add, Nat.cast_add]

/-- `scaleUpCoeff` preserves negation. -/
theorem scaleUpCoeff_neg (P : XiphosParams) (x : ZMod P.p) :
    scaleUpCoeff P (-x) = -scaleUpCoeff P x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← scaleUpCoeff_add, neg_add_cancel, scaleUpCoeff_zero]

/-- `scaleUpCoeff` preserves subtraction. -/
theorem scaleUpCoeff_sub (P : XiphosParams) (x y : ZMod P.p) :
    scaleUpCoeff P (x - y) = scaleUpCoeff P x - scaleUpCoeff P y := by
  rw [sub_eq_add_neg, scaleUpCoeff_add, scaleUpCoeff_neg, ← sub_eq_add_neg]

/-- `scaleUpCoeff` preserves integer casts:
`scaleUpCoeff (z : ZMod p) = 2^shiftQP * (z : ZMod q)`. -/
theorem scaleUpCoeff_intCast (P : XiphosParams) (z : ℤ) :
    scaleUpCoeff P (z : ZMod P.p) = ((2 ^ P.shiftQP : ℕ) : ZMod P.q) * (z : ZMod P.q) := by
  have h1 : scaleUpCoeff P (1 : ZMod P.p) = ((2 ^ P.shiftQP : ℕ) : ZMod P.q) := by
    unfold scaleUpCoeff
    have hp1 : 1 < P.p := by
      have := P.two_le_logP
      unfold XiphosParams.p
      calc 1 < 2 ^ 2 := by omega
        _ ≤ 2 ^ P.logP := Nat.pow_le_pow_right (by omega) this
    have hv : (1 : ZMod P.p).val = 1 :=
      ZMod.val_one_eq_one_mod P.p ▸ Nat.mod_eq_of_lt hp1
    simp [hv]
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, scaleUpCoeff_add, ih, h1, Int.cast_add, Int.cast_one,
      mul_add, mul_one]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, scaleUpCoeff_sub, ih, h1, Int.cast_sub, Int.cast_one,
      mul_sub, mul_one]

/-- Multiplication in `ZMod P.q` with a `scaleUpCoeff`-lifted factor depends on the other factor
only modulo `P.p`: `scaleUpCoeff (x * castQP y) = scaleUpCoeff x * y`. -/
theorem scaleUpCoeff_mul_castQP (P : XiphosParams) (x : ZMod P.p) (y : ZMod P.q) :
    scaleUpCoeff P (x * castQP P y) = scaleUpCoeff P x * y := by
  have hy : castQP P y = ((y.val : ℕ) : ZMod P.p) := by
    have : y = ((y.val : ℕ) : ZMod P.q) := (ZMod.natCast_zmod_val y).symm
    conv_lhs => rw [this]
    simp [castQP]
  rw [hy]
  unfold scaleUpCoeff
  have hval : (x * (y.val : ZMod P.p)).val = (x.val * y.val) % P.p := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  rw [hval]
  have hmod : 2 ^ P.shiftQP * ((x.val * y.val) % P.p) =
      (2 ^ P.shiftQP * (x.val * y.val)) % P.q := by
    generalize x.val * y.val = m
    rw [P.q_eq_shift_mul_p, Nat.mul_mod_mul_left]
  rw [hmod, ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]

/-- `scaleUpCoeff` is injective: `2^shiftQP * x ≡ 2^shiftQP * y (mod q)` implies `x = y` in
`ZMod p`. -/
theorem scaleUpCoeff_injective (P : XiphosParams) : Function.Injective (scaleUpCoeff P) := by
  intro x y heq
  unfold scaleUpCoeff at heq
  have hxlt : 2 ^ P.shiftQP * x.val < P.q := by
    rw [P.q_eq_shift_mul_p]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt (Nat.two_pow_pos _)
  have hylt : 2 ^ P.shiftQP * y.val < P.q := by
    rw [P.q_eq_shift_mul_p]
    exact Nat.mul_lt_mul_of_pos_left y.val_lt (Nat.two_pow_pos _)
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hval
  exact ZMod.val_injective P.p (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hval)

/-- `scaleUpPoly` preserves subtraction. -/
theorem scaleUpPoly_sub (P : XiphosParams) (f g : PolyP P) :
    scaleUpPoly P (f - g) = scaleUpPoly P f - scaleUpPoly P g := by
  ext i
  exact scaleUpCoeff_sub P (f.coeff i) (g.coeff i)

/-- `scaleUpPoly` preserves finite sums. -/
theorem scaleUpPoly_sum (P : XiphosParams) {ι : Type*} (s : Finset ι) (f : ι → PolyP P) :
    scaleUpPoly P (∑ x ∈ s, f x) = ∑ x ∈ s, scaleUpPoly P (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [scaleUpPoly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext i
    exact scaleUpCoeff_add P _ _

/-- `scaleUpPoly` commutes with polynomial multiplication against a `castQP`-reduced factor. -/
theorem scaleUpPoly_mul_castQP (P : XiphosParams) (f : PolyP P) (g : PolyQ P) :
    scaleUpPoly P (f * g.map (castQP P)) = scaleUpPoly P f * g := by
  ext k
  simp only [scaleUpPoly, Poly.map_coeff, Poly.mul_coeff]
  have hsum : ∀ (s : Finset (Fin P.n)) (F : Fin P.n → ZMod P.p),
      scaleUpCoeff P (∑ i ∈ s, F i) = ∑ i ∈ s, scaleUpCoeff P (F i) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, scaleUpCoeff_add, ih]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · exact scaleUpCoeff_mul_castQP P _ _
  · rw [scaleUpCoeff_neg, scaleUpCoeff_mul_castQP]

/-- `scaleUpPoly` lifts an inner product `u ⋅ (castQP v)` in `R_p` to `(scaleUpVec u) ⋅ v` in
`R_q`. -/
theorem scaleUpPoly_vecDot_castQP (P : XiphosParams)
    (u : VecR (ZMod P.p) P.n P.ℓ) (v : VecR (ZMod P.q) P.n P.ℓ) :
    scaleUpPoly P (vecDot u (vecMap (castQP P) v)) = vecDot (scaleUpVec P u) v := by
  unfold vecDot scaleUpVec vecMap
  rw [scaleUpPoly_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact scaleUpPoly_mul_castQP P (u i) (v i)

/-! ## Centered integer representatives -/

/-- Centered integer representative of `x : ZMod m` in `[-(m/2), m/2)` (for even `m`). -/
def centeredVal {m : ℕ} [NeZero m] (x : ZMod m) : ℤ :=
  if 2 * x.val < m then (x.val : ℤ) else (x.val : ℤ) - (m : ℤ)

/-- Reducing `centeredVal x` modulo `m` recovers `x`. -/
theorem intCast_centeredVal {m : ℕ} [NeZero m] (x : ZMod m) :
    (centeredVal x : ZMod m) = x := by
  unfold centeredVal
  split_ifs
  · rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
      ZMod.natCast_zmod_val]

/-- For an even modulus `2 * k`, `centeredVal x` lies in `[-k, k)`. -/
theorem centeredVal_bounds {k : ℕ} [NeZero (2 * k)] (x : ZMod (2 * k)) :
    -(k : ℤ) ≤ centeredVal x ∧ centeredVal x < (k : ℤ) := by
  unfold centeredVal
  have hx := x.val_lt
  split_ifs with h <;> omega

/-- For an even modulus `2 * k`, `|centeredVal x| ≤ k`. -/
theorem abs_centeredVal_le {k : ℕ} [NeZero (2 * k)] (x : ZMod (2 * k)) :
    |centeredVal x| ≤ (k : ℤ) := by
  have ⟨hlo, hhi⟩ := centeredVal_bounds x
  exact abs_le.mpr ⟨hlo, by omega⟩

/-! ## Kopis rounding, compression, and message decoding -/

/-- `CompressToR10` on a single coefficient: `((x + h₁) mod q) >> (logQ - logP)` as an element of
`ZMod P.p`, matching `compress_to_r10` in `vendor/kopis/src/pke.rs`. -/
def compressToRpCoeff (P : XiphosParams) (x : ZMod P.q) : ZMod P.p :=
  (((x + (P.h1 : ZMod P.q)).val / 2 ^ P.shiftQP : ℕ) : ZMod P.p)

/-- Exact signed rounding error `h₁ - ((x + h₁) mod q) % 2^shiftQP` of `compressToRpCoeff`. -/
def compressToRpErr (P : XiphosParams) (x : ZMod P.q) : ℤ :=
  (P.h1 : ℤ) - (((x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP : ℕ) : ℤ)

/-- `CompressToR10` on a polynomial in `R_q`. -/
def compressToRpPoly (P : XiphosParams) (f : PolyQ P) : PolyP P :=
  f.map (compressToRpCoeff P)

/-- `CompressToR10` on a vector in `VecR_q` (`CompressToR10` in `docs/draft-str4d-xiphos.md`). -/
def compressToR10 (P : XiphosParams) (v : VecR (ZMod P.q) P.n P.ℓ) : VecR (ZMod P.p) P.n P.ℓ :=
  vecMap (compressToRpCoeff P) v

/-- Exact signed rounding error polynomial of `compressToRpPoly`. -/
def compressToRpErrPoly (P : XiphosParams) (f : PolyQ P) : PolyZ P.n :=
  f.map (compressToRpErr P)

/-- Exact signed rounding error vector of `compressToR10`. -/
def compressToR10ErrVec (P : XiphosParams) (v : VecR (ZMod P.q) P.n P.ℓ) : VecR ℤ P.n P.ℓ :=
  vecMap (compressToRpErr P) v

/-- **Exact `CompressToR10` rounding identity.** Scaling `compressToRpCoeff P x` back to `ZMod q`
equals `x + compressToRpErr P x`. -/
theorem scaleUpCoeff_compressToRpCoeff (P : XiphosParams) (x : ZMod P.q) :
    scaleUpCoeff P (compressToRpCoeff P x) = x + (compressToRpErr P x : ZMod P.q) := by
  unfold scaleUpCoeff compressToRpCoeff compressToRpErr
  set z := (x + (P.h1 : ZMod P.q)).val with hz
  have hzlt : z < P.q := ZMod.val_lt _
  have hdivlt : z / 2 ^ P.shiftQP < P.p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rw [Nat.mul_comm, ← P.q_eq_shift_mul_p]
    exact hzlt
  rw [ZMod.val_natCast_of_lt hdivlt]
  have hdecomp : 2 ^ P.shiftQP * (z / 2 ^ P.shiftQP) + z % 2 ^ P.shiftQP = z :=
    Nat.div_add_mod z (2 ^ P.shiftQP)
  have hcast : ((2 ^ P.shiftQP * (z / 2 ^ P.shiftQP) : ℕ) : ZMod P.q) +
      ((z % 2 ^ P.shiftQP : ℕ) : ZMod P.q) = x + (P.h1 : ZMod P.q) := by
    rw [← Nat.cast_add, hdecomp, hz, ZMod.natCast_zmod_val]
  have h1 := congrArg (fun t => t - ((z % 2 ^ P.shiftQP : ℕ) : ZMod P.q)) hcast
  simp only [add_sub_cancel_right] at h1
  rw [h1, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_sub_assoc]

/-- Vector form of `scaleUpCoeff_compressToRpCoeff`: `scaleUpVec (compressToR10 v) = v + e`. -/
theorem scaleUpVec_compressToR10 (P : XiphosParams) (v : VecR (ZMod P.q) P.n P.ℓ) :
    scaleUpVec P (compressToR10 P v) =
      vecAdd v (vecMap (Int.cast : ℤ → ZMod P.q) (compressToR10ErrVec P v)) := by
  funext i
  ext k
  exact scaleUpCoeff_compressToRpCoeff P ((v i).coeff k)

/-- **Exact `CompressToR10` error range.** Every coefficient error lies in `(-h₁, h₁]`
(`[-3, 4]` for Kopis). -/
theorem compressToRpErr_bounds (P : XiphosParams) (x : ZMod P.q) :
    -(P.h1 : ℤ) < compressToRpErr P x ∧ compressToRpErr P x ≤ (P.h1 : ℤ) := by
  unfold compressToRpErr
  have hmod : (x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP < 2 * P.h1 :=
    P.two_pow_shiftQP_eq_two_mul_h1 ▸ Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)
  omega

/-- **`CompressToR10` `∞`-norm rounding error bound:** `|compressToRpErr P x| ≤ h₁`
(`≤ 4` for Kopis). -/
theorem abs_compressToRpErr_le (P : XiphosParams) (x : ZMod P.q) :
    |compressToRpErr P x| ≤ (P.h1 : ℤ) := by
  have ⟨hlo, hhi⟩ := compressToRpErr_bounds P x
  exact abs_le.mpr ⟨by omega, hhi⟩

/-- `CompressToRt` on a single coefficient: `((r + h₁) mod p) >> (logP - logT)` as an element of
`ZMod P.T`, matching `compress_to_rt` in `vendor/kopis/src/pke.rs`. -/
def compressToRTCoeff (P : XiphosParams) (r : ZMod P.p) : ZMod P.T :=
  (((r + (P.h1 : ZMod P.p)).val / 2 ^ P.shiftPT : ℕ) : ZMod P.T)

/-- `CompressToRt` on a polynomial in `R_p`. -/
def compressToRT (P : XiphosParams) (r : PolyP P) : PolyT P :=
  r.map (compressToRTCoeff P)

/-- Ciphertext decompression shift `(cm as R_p) << (logP - logT)` on a single coefficient,
matching `cm.shift_left(10 - T)` in `vendor/kopis/src/pke.rs`. -/
def shiftLeftFromT (P : XiphosParams) (cm : ZMod P.T) : ZMod P.p :=
  ((cm.val * 2 ^ P.shiftPT : ℕ) : ZMod P.p)

/-- Ciphertext decompression shift `(cm as R_p) << (logP - logT)` on a polynomial in `R_T`. -/
def shiftLeftFromTPoly (P : XiphosParams) (cm : PolyT P) : PolyP P :=
  cm.map (shiftLeftFromT P)

/-- Centered rounding error `((r + h₁) mod p) % 2^shiftPT - 2^(shiftPT - 1)` of `CompressToRt`
after decompression and `DecodeMsg`'s centering shift. -/
def compressToRTErr (P : XiphosParams) (r : ZMod P.p) : ℤ :=
  (((r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT : ℕ) : ℤ) - (2 ^ (P.shiftPT - 1) : ℤ)

/-- Centered rounding error polynomial of `compressToRT`. -/
def compressToRTErrPoly (P : XiphosParams) (r : PolyP P) : PolyZ P.n :=
  r.map (compressToRTErr P)

/-- **Exact `CompressToRt` decompression identity.** Shifting `compressToRTCoeff P r` back left by
`shiftPT` recovers `r + h₁ - 2^(shiftPT - 1) - compressToRTErr P r` in `ZMod P.p`. -/
theorem shiftLeftFromT_compressToRTCoeff (P : XiphosParams) (r : ZMod P.p) :
    shiftLeftFromT P (compressToRTCoeff P r) =
      r + (P.h1 : ZMod P.p) - (2 ^ (P.shiftPT - 1) : ZMod P.p) -
        (compressToRTErr P r : ZMod P.p) := by
  unfold shiftLeftFromT compressToRTCoeff compressToRTErr
  set z := (r + (P.h1 : ZMod P.p)).val with hz
  have hzlt : z < P.p := ZMod.val_lt _
  have hdivlt : z / 2 ^ P.shiftPT < P.T := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rw [Nat.mul_comm, ← P.p_eq_shift_mul_T]
    exact hzlt
  rw [ZMod.val_natCast_of_lt hdivlt]
  have hdecomp : (z / 2 ^ P.shiftPT) * 2 ^ P.shiftPT + z % 2 ^ P.shiftPT = z := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod z (2 ^ P.shiftPT)
  have hcast : (((z / 2 ^ P.shiftPT) * 2 ^ P.shiftPT : ℕ) : ZMod P.p) +
      ((z % 2 ^ P.shiftPT : ℕ) : ZMod P.p) = r + (P.h1 : ZMod P.p) := by
    rw [← Nat.cast_add, hdecomp, hz, ZMod.natCast_zmod_val]
  have h1 := congrArg (fun t => t - ((z % 2 ^ P.shiftPT : ℕ) : ZMod P.p)) hcast
  simp only [add_sub_cancel_right] at h1
  rw [h1, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, sub_sub_sub_cancel_right]

/-- **Exact `CompressToRt` error range.** Every centered ciphertext-compression error lies in
`[-2^(shiftPT - 1), 2^(shiftPT - 1))` (`[-32, 31]` for Xiphos-768, `[-8, 7]` for Xiphos-1024). -/
theorem compressToRTErr_bounds (P : XiphosParams) (r : ZMod P.p) :
    -(2 ^ (P.shiftPT - 1) : ℤ) ≤ compressToRTErr P r ∧
      compressToRTErr P r < (2 ^ (P.shiftPT - 1) : ℤ) := by
  unfold compressToRTErr
  have hpow : 2 ^ P.shiftPT = 2 * 2 ^ (P.shiftPT - 1) := by
    have hpos : 0 < P.shiftPT := P.shiftPT_pos
    have h : P.shiftPT = (P.shiftPT - 1) + 1 := by omega
    conv_lhs => rw [h]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmod : (r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT < 2 * 2 ^ (P.shiftPT - 1) :=
    hpow ▸ Nat.mod_lt _ (Nat.two_pow_pos P.shiftPT)
  have hmodZ : (((r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT : ℕ) : ℤ) <
      2 * (2 ^ (P.shiftPT - 1) : ℤ) := by
    exact_mod_cast hmod
  omega

/-- **`CompressToRt` `∞`-norm rounding error bound:** `|compressToRTErr P r| ≤ 2^(shiftPT - 1)`. -/
theorem abs_compressToRTErr_le (P : XiphosParams) (r : ZMod P.p) :
    |compressToRTErr P r| ≤ (2 ^ (P.shiftPT - 1) : ℤ) := by
  have ⟨hlo, hhi⟩ := compressToRTErr_bounds P r
  exact abs_le.mpr ⟨hlo, by omega⟩

/-- Message encoding `(m as R_p) << (logP - 1)` on a single bit, matching `m.shift_left(9)` in
`vendor/kopis/src/pke.rs`. -/
def encodeMsgCoeff (P : XiphosParams) (m : ZMod 2) : ZMod P.p :=
  ((m.val * 2 ^ (P.logP - 1) : ℕ) : ZMod P.p)

/-- Message encoding `(m as R_p) << (logP - 1)` on a message polynomial in `R_2`. -/
def encodeMsgPoly (P : XiphosParams) (m : Poly2 P) : PolyP P :=
  m.map (encodeMsgCoeff P)

/-- `DecodeMsg` on a single coefficient: `((x + h₂) mod p) >> (logP - 1)` as a bit in `ZMod 2`,
matching `decode_msg` in `vendor/kopis/src/pke.rs`. -/
def decodeMsgCoeff (P : XiphosParams) (x : ZMod P.p) : ZMod 2 :=
  (((x + (P.h2 : ZMod P.p)).val / 2 ^ (P.logP - 1) : ℕ) : ZMod 2)

/-- `DecodeMsg` on a polynomial in `R_p`. -/
def decodeMsgPoly (P : XiphosParams) (x : PolyP P) : Poly2 P :=
  x.map (decodeMsgCoeff P)

/-- Algebraic expansion of `h2` inside `ZMod P.p`:
`(P.h2 : ZMod P.p) = 2^(logP - 2) - 2^(shiftPT - 1) + h1`. -/
theorem h2_cast_eq (P : XiphosParams) :
    (P.h2 : ZMod P.p) =
      ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p) -
        ((2 ^ (P.shiftPT - 1) : ℕ) : ZMod P.p) +
        (P.h1 : ZMod P.p) := by
  unfold XiphosParams.h2 XiphosParams.shiftPT
  rw [Nat.cast_add, Nat.cast_sub P.half_shiftPT_le_quarter_p]

/-- **Exact `DecodeMsg` threshold theorem.** If `x + h₂ = encodeMsgCoeff m + p/4 + e` in `ZMod p`
with signed integer error `e ∈ [-p/4, p/4)`, then `decodeMsgCoeff P x = m`. -/
theorem decodeMsgCoeff_eq_of_bounds (P : XiphosParams) (x : ZMod P.p) (m : ZMod 2) (e : ℤ)
    (hx : x + (P.h2 : ZMod P.p) =
      encodeMsgCoeff P m + ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p) + (e : ZMod P.p))
    (hlo : -((2 ^ (P.logP - 2) : ℕ) : ℤ) ≤ e)
    (hhi : e < ((2 ^ (P.logP - 2) : ℕ) : ℤ)) :
    decodeMsgCoeff P x = m := by
  unfold decodeMsgCoeff
  rw [hx]
  set Q := 2 ^ (P.logP - 2) with hQ
  have hhalf : 2 ^ (P.logP - 1) = 2 * Q := by
    rw [hQ]
    have h : P.logP - 1 = (P.logP - 2) + 1 := by
      have := P.two_le_logP
      omega
    conv_lhs => rw [h]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hp : P.p = 4 * Q := P.p_eq_four_mul_quarter
  have hQpos : 0 < Q := Nat.two_pow_pos _
  -- Split on the two values of `m : ZMod 2` (`m.val = 0` or `m.val = 1`).
  have hm : m.val = 0 ∨ m.val = 1 := by
    have := m.val_lt
    omega
  rcases hm with hm0 | hm1
  · -- `m = 0`: the sum lies in `[0, 2Q)`, so division by `2Q` gives `0`.
    have hm_eq : m = 0 := ZMod.val_injective 2 hm0
    subst hm_eq
    have hsum : encodeMsgCoeff P 0 + (Q : ZMod P.p) + (e : ZMod P.p) =
        ((((Q : ℤ) + e).toNat : ℕ) : ZMod P.p) := by
      unfold encodeMsgCoeff
      simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, zero_add]
      have hnn : 0 ≤ (Q : ℤ) + e := by omega
      have hcast : ((((Q : ℤ) + e).toNat : ℕ) : ℤ) = (Q : ℤ) + e := Int.toNat_of_nonneg hnn
      conv_rhs => rw [← Int.cast_natCast (R := ZMod P.p), hcast, Int.cast_add, Int.cast_natCast]
    rw [hsum]
    have hlt : ((Q : ℤ) + e).toNat < 2 * Q := by omega
    have hltp : ((Q : ℤ) + e).toNat < P.p := by omega
    rw [ZMod.val_natCast_of_lt hltp, hhalf, Nat.div_eq_of_lt hlt]
    rfl
  · -- `m = 1`: the sum lies in `[2Q, 4Q)`, so division by `2Q` gives `1`.
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hm_eq : m = 1 := ZMod.val_injective 2 (hm1.trans hv1.symm)
    subst hm_eq
    have hsum : encodeMsgCoeff P 1 + (Q : ZMod P.p) + (e : ZMod P.p) =
        ((((3 * (Q : ℤ) + e).toNat : ℕ) : ZMod P.p)) := by
      unfold encodeMsgCoeff
      simp only [hv1, one_mul]
      rw [hhalf]
      have hnn : 0 ≤ 3 * (Q : ℤ) + e := by omega
      have hcast : ((((3 * (Q : ℤ) + e).toNat : ℕ) : ℤ)) = 3 * (Q : ℤ) + e :=
        Int.toNat_of_nonneg hnn
      have h3Q : 3 * (Q : ℤ) + e = ((2 * Q + Q : ℕ) : ℤ) + e := by omega
      conv_rhs =>
        rw [← Int.cast_natCast (R := ZMod P.p), hcast, h3Q, Int.cast_add, Int.cast_natCast,
          Nat.cast_add]
    rw [hsum]
    have hlo' : 2 * Q ≤ (3 * (Q : ℤ) + e).toNat := by omega
    have hhi' : (3 * (Q : ℤ) + e).toNat < 4 * Q := by omega
    have hltp : (3 * (Q : ℤ) + e).toNat < P.p := by omega
    rw [ZMod.val_natCast_of_lt hltp, hhalf]
    have hdiv : (3 * (Q : ℤ) + e).toNat / (2 * Q) = 1 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    rw [hdiv]
    rfl

end Xiphos.Kopis
