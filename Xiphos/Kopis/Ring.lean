module

public import Xiphos.Params
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Kopis polynomial rings, module arithmetic, and rounding maps

Formalizes the power-of-two negacyclic rings `R_m = (ℤ/mℤ)[X] / (X^n + 1)`, module vectors and
matrices over `Poly R n`, and the exact rounding, compression, bit-shift, and message-decoding
maps from `vendor/kopis/src/pke.rs`:

* `Poly R n`: computable representation as `Fin n → R` with negacyclic convolution and `CommRing`
  instance when `[NeZero n]`, plus `Poly.map` and `Poly.mapRingHom`.
* `VecR`, `MatR`, `matTranspose`, `vecDot`, `matVecMul`: module operations with linearity and the
  transpose cancellation identity `vecDot_matTranspose_mul`: `(Aᵀ * s) ⋅ s' = s ⋅ (A * s')`.
* `castQP`, `scaleUpCoeff`, `scaleUpPoly`, `scaleUpVec`: `2 ^ (logQ - logP)` lift `R_p → R_q`.
* `centeredVal`, `compressToRpCoeff` (`CompressToR10`), `compressToRTCoeff` (`CompressToRt`),
  `shiftLeftFromT`, `encodeMsgCoeff`, and `decodeMsgCoeff` (`DecodeMsg`), with exact error
  identities and `∞`-norm bounds.
-/

namespace Xiphos.Kopis

open scoped BigOperators

/-! ## Negacyclic polynomial ring `R[X] / (X^n + 1)` -/

/-- Element of `R[X] / (X^n + 1)` in ascending coefficient order (`RingElem` in
`vendor/kopis/src/arithmetic/plain_arith.rs`). -/
@[ext]
structure Poly (R : Type*) (n : ℕ) where
  /-- Coefficient of `X^i` for `i : Fin n`. -/
  coeff : Fin n → R

namespace Poly

section Additive

variable {R : Type*} {n : ℕ}

/-- Coefficient-wise zero polynomial. -/
def zero [Zero R] : Poly R n := ⟨fun _ => 0⟩
/-- Coefficient-wise addition. -/
def add [Add R] (f g : Poly R n) : Poly R n := ⟨fun i => f.coeff i + g.coeff i⟩
/-- Coefficient-wise negation. -/
def neg [Neg R] (f : Poly R n) : Poly R n := ⟨fun i => -f.coeff i⟩
/-- Coefficient-wise subtraction. -/
def sub [Sub R] (f g : Poly R n) : Poly R n := ⟨fun i => f.coeff i - g.coeff i⟩

/-- `Zero` instance for `Poly R n`. -/
instance [Zero R] : Zero (Poly R n) := ⟨zero⟩
/-- `Add` instance for `Poly R n`. -/
instance [Add R] : Add (Poly R n) := ⟨add⟩
/-- `Neg` instance for `Poly R n`. -/
instance [Neg R] : Neg (Poly R n) := ⟨neg⟩
/-- `Sub` instance for `Poly R n`. -/
instance [Sub R] : Sub (Poly R n) := ⟨sub⟩

/-- Coefficients of `0 : Poly R n` are `0`. -/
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
def map {S : Type*} (φ : R → S) (f : Poly R n) : Poly S n := ⟨fun i => φ (f.coeff i)⟩

/-- Coefficient extraction after `Poly.map`. -/
@[simp] theorem map_coeff {S : Type*} (φ : R → S) (f : Poly R n) (i : Fin n) :
    (f.map φ).coeff i = φ (f.coeff i) := rfl

/-- `Poly.map` preserves identity. -/
theorem map_id (f : Poly R n) : f.map id = f := rfl

/-- `Poly.map` composes functorially. -/
theorem map_comp {S T : Type*} (ψ : S → T) (φ : R → S) (f : Poly R n) :
    (f.map φ).map ψ = f.map (ψ ∘ φ) := rfl

/-- `Poly R n` forms an `AddCommGroup` when `R` does. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (Poly R n) where
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext i; exact add_comm _ _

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

/-- Negacyclic unit polynomial `1` (constant term `1`, all higher terms `0`) for `n ≠ 0`. -/
def one [NeZero n] : Poly R n := ⟨fun i => if i.val = 0 then 1 else 0⟩

/-- `One` instance for `Poly R n`. -/
instance [NeZero n] : One (Poly R n) := ⟨one⟩

/-- Coefficient extraction for the unit polynomial `1`. -/
@[simp] theorem one_coeff [NeZero n] (i : Fin n) :
    (1 : Poly R n).coeff i = if i.val = 0 then 1 else 0 := rfl

/-- Negacyclic sign `(-1) ^ (m / n)` from reducing `X^m` modulo `X^n + 1`. -/
def negacyclicSign (R : Type*) [Ring R] (n m : ℕ) : R := (-1 : R) ^ (m / n)

/-- Negacyclic convolution product in `R[X] / (X^n + 1)`. -/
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

/-- Uniqueness of `j : Fin n` satisfying `(i + j) % n = k`. -/
private theorem fin_add_mod_unique {i j j0 k : Fin n}
    (hj0 : (i.val + j0.val) % n = k.val) (hj : (i.val + j.val) % n = k.val) : j = j0 := by
  have hi := i.isLt; have hjlt := j.isLt; have hj0lt := j0.isLt; have hk := k.isLt
  have hmod : ∀ a b : ℕ, a < n → b < n →
      (a + b) % n = if a + b < n then a + b else a + b - n := by
    intro a b ha hb
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : a + b = (a + b - n) + n := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod i.val j0.val hi hj0lt] at hj0
  rw [hmod i.val j.val hi hjlt] at hj
  exact Fin.ext (by split_ifs at hj0 hj <;> omega)

/-- Double-sum form of negacyclic multiplication over pairs with `(i + j) % n = k`, weighted by
`(-1) ^ ((i + j) / n)`. -/
theorem mul_coeff_eq_double_sum (f g : Poly R n) (k : Fin n) :
    (f * g).coeff k =
      ∑ i : Fin n, ∑ j : Fin n,
        if (i.val + j.val) % n = k.val then
          negacyclicSign R n (i.val + j.val) * (f.coeff i * g.coeff j)
        else 0 := by
  rw [mul_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val ≤ k.val
  · let j0 : Fin n := ⟨k.val - i.val, by omega⟩
    have hm : (i.val + j0.val) % n = k.val := by
      rw [show i.val + j0.val = k.val by dsimp [j0]; omega, Nat.mod_eq_of_lt k.isLt]
    have hd : (i.val + j0.val) / n = 0 := Nat.div_eq_of_lt (by dsimp [j0]; omega)
    rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single j0]
    · simp [negacyclicSign, hm, hd, j0]
    · intro j _ hj; rw [ite_eq_right_iff.mpr fun h' => absurd (fin_add_mod_unique hm h') hj]
    · intro h'; exact absurd (Finset.mem_univ j0) h'
  · let j0 : Fin n := ⟨n + k.val - i.val, by omega⟩
    have hsum : i.val + j0.val = k.val + n := by dsimp [j0]; omega
    have hm : (i.val + j0.val) % n = k.val := by
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hd : (i.val + j0.val) / n = 1 := by
      rw [hsum, Nat.add_div_right _ k.pos, Nat.div_eq_of_lt k.isLt]
    rw [dite_eq_right_of_eq_false (eq_false h), Finset.sum_eq_single j0]
    · simp [negacyclicSign, hm, hd, j0]
    · intro j _ hj; rw [ite_eq_right_iff.mpr fun h' => absurd (fin_add_mod_unique hm h') hj]
    · intro h'; exact absurd (Finset.mem_univ j0) h'

/-- Negacyclic multiplication is commutative. -/
theorem mul_comm (f g : Poly R n) : f * g = g * f := by
  ext k
  rw [mul_coeff_eq_double_sum, mul_coeff_eq_double_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm i.val j.val, _root_.mul_comm (f.coeff i) (g.coeff j)]

/-- Triple-sum expansion of `(f * g) * h` weighted by `(-1) ^ ((a + b + c) / n)`. -/
private theorem mul_assoc_lhs (f g h : Poly R n) (k : Fin n) :
    ((f * g) * h).coeff k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if (a.val + b.val + c.val) % n = k.val then
          negacyclicSign R n (a.val + b.val + c.val) * (f.coeff a * g.coeff b * h.coeff c)
        else 0 := by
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
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => ?_
    rw [mul_coeff_eq_double_sum]
    by_cases hmc : (m.val + c.val) % n = k.val
    · simp only [hmc, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [F]; simp only [hmc, ↓reduceIte]
      split_ifs <;> simp [_root_.mul_assoc]
    · simp [F, hmc]
  have h2 : (∑ m : Fin n, ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, F m c a b) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ m : Fin n, F m c a b := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  let m0 : Fin n := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single m0]
  · dsimp only [F]
    have hmod : (m0.val + c.val) % n = (a.val + b.val + c.val) % n := by
      dsimp [m0]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv : (a.val + b.val + c.val) / n = (a.val + b.val) / n + (m0.val + c.val) / n := by
      dsimp [m0]
      have hd := (Nat.div_add_mod (a.val + b.val) n).symm
      calc (a.val + b.val + c.val) / n
          = (n * ((a.val + b.val) / n) + ((a.val + b.val) % n + c.val)) / n := by
            conv_lhs => rw [hd, Nat.add_assoc]
        _ = (a.val + b.val) / n + ((a.val + b.val) % n + c.val) / n := Nat.mul_add_div hn _ _
    have hsign : negacyclicSign R n (m0.val + c.val) * negacyclicSign R n (a.val + b.val) =
        negacyclicSign R n (a.val + b.val + c.val) := by
      unfold negacyclicSign; rw [← pow_add, Nat.add_comm, ← hdiv]
    rw [hmod, ite_eq_left_iff.mpr fun h' => absurd (rfl : (a.val + b.val) % n = m0.val) h']
    split_ifs with hk
    · rw [← _root_.mul_assoc, hsign]
    · rfl
  · intro m _ hm
    dsimp only [F]; split_ifs with _ heq
    · exact absurd (Fin.ext heq.symm) hm
    · rfl
    · rfl
  · intro h'; exact absurd (Finset.mem_univ m0) h'

/-- Negacyclic multiplication is associative. -/
theorem mul_assoc (f g h : Poly R n) : (f * g) * h = f * (g * h) := by
  ext k
  rw [mul_assoc_lhs, mul_comm f (g * h), mul_assoc_lhs, Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun a _ => ?_
  rw [show a.val + b.val + c.val = b.val + c.val + a.val by omega]
  split_ifs
  · congr 1
    rw [_root_.mul_comm (f.coeff a) (g.coeff b), _root_.mul_assoc,
      _root_.mul_comm (f.coeff a) (h.coeff c), ← _root_.mul_assoc]
  · rfl

/-- Left distributivity of negacyclic multiplication over addition. -/
theorem left_distrib (f g h : Poly R n) : f * (g + h) = f * g + f * h := by
  ext k
  simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [mul_add]
  · rw [mul_add, neg_add]

/-- Right distributivity of negacyclic multiplication over addition. -/
theorem right_distrib (f g h : Poly R n) : (f + g) * h = f * h + g * h := by
  rw [mul_comm, left_distrib, mul_comm h f, mul_comm h g]

/-- Multiplication by `0` on the left yields `0`. -/
theorem zero_mul (f : Poly R n) : (0 : Poly R n) * f = 0 := by ext k; simp [mul_coeff]

/-- Multiplication by `0` on the right yields `0`. -/
theorem mul_zero (f : Poly R n) : f * (0 : Poly R n) = 0 := by rw [mul_comm, zero_mul]

/-- Multiplication by `1` on the left is the identity. -/
theorem one_mul [NeZero n] (f : Poly R n) : (1 : Poly R n) * f = f := by
  ext k
  rw [mul_coeff]
  let z : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rw [Finset.sum_eq_single z]
  · simp [z]
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    split_ifs <;> simp [hne]
  · intro h'; exact absurd (Finset.mem_univ z) h'

/-- Multiplication by `1` on the right is the identity. -/
theorem mul_one [NeZero n] (f : Poly R n) : f * (1 : Poly R n) = f := by rw [mul_comm, one_mul]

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

/-- Lifting `φ : R →+* S` coefficient-wise yields a ring homomorphism `Poly R n →+* Poly S n`. -/
def mapRingHom {S : Type*} [CommRing S] [NeZero n] (φ : R →+* S) : Poly R n →+* Poly S n where
  toFun := Poly.map φ
  map_one' := by ext i; simp only [map_coeff, one_coeff]; split_ifs <;> simp
  map_mul' f g := by
    ext k; simp only [map_coeff, mul_coeff, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_zero' := by ext i; simp
  map_add' f g := by ext i; simp

/-- Coefficient-wise evaluation of `mapRingHom`. -/
@[simp] theorem mapRingHom_apply {S : Type*} [CommRing S] [NeZero n] (φ : R →+* S)
    (f : Poly R n) : mapRingHom φ f = f.map φ := rfl

end Multiplicative

end Poly

/-! ## Parameter-indexed ring aliases -/

/-- Full Kopis ring `R_q = (ℤ / 2^logQ ℤ)[X] / (X^n + 1)`. -/
abbrev PolyQ (P : XiphosParams) := Poly (ZMod P.q) P.n
/-- Compressed Kopis ring `R_p = (ℤ / 2^logP ℤ)[X] / (X^n + 1)`. -/
abbrev PolyP (P : XiphosParams) := Poly (ZMod P.p) P.n
/-- Ciphertext message-component ring `R_T = (ℤ / 2^logT ℤ)[X] / (X^n + 1)`. -/
abbrev PolyT (P : XiphosParams) := Poly (ZMod P.T) P.n
/-- Message ring `R_2 = (ℤ / 2ℤ)[X] / (X^n + 1)`. -/
abbrev Poly2 (P : XiphosParams) := Poly (ZMod 2) P.n
/-- Integer negacyclic ring `ℤ[X] / (X^n + 1)`. -/
abbrev PolyZ (n : ℕ) := Poly ℤ n

/-! ## Module vectors, matrices, transpose, and inner products -/

/-- Length-`ℓ` vector in `(Poly R n)^ℓ`. -/
abbrev VecR (R : Type*) (n ℓ : ℕ) := Fin ℓ → Poly R n
/-- Square `ℓ × ℓ` matrix over `Poly R n`. -/
abbrev MatR (R : Type*) (n ℓ : ℕ) := Fin ℓ → Fin ℓ → Poly R n

/-- Matrix transpose `(Aᵀ)_{i,j} = A_{j,i}`. -/
def matTranspose {R : Type*} {n ℓ : ℕ} (A : MatR R n ℓ) : MatR R n ℓ := fun i j => A j i
/-- Coefficient-wise vector addition. -/
def vecAdd {R : Type*} [Add R] {n ℓ : ℕ} (u v : VecR R n ℓ) : VecR R n ℓ := fun i => u i + v i
/-- Coefficient-wise vector subtraction. -/
def vecSub {R : Type*} [Sub R] {n ℓ : ℕ} (u v : VecR R n ℓ) : VecR R n ℓ := fun i => u i - v i
/-- Entry-wise map on polynomial vectors. -/
def vecMap {R S : Type*} {n ℓ : ℕ} (φ : R → S) (u : VecR R n ℓ) : VecR S n ℓ :=
  fun i => (u i).map φ
/-- Entry-wise map on polynomial matrices. -/
def matMap {R S : Type*} {n ℓ : ℕ} (φ : R → S) (A : MatR R n ℓ) : MatR S n ℓ :=
  fun i j => (A i j).map φ
/-- Module inner product `u ⋅ v = ∑ i, u_i * v_i`. -/
def vecDot {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v : VecR R n ℓ) : Poly R n :=
  ∑ i : Fin ℓ, u i * v i
/-- Matrix-vector product `(A * s)_i = ∑ j, A_{i,j} * s_j`. -/
def matVecMul {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (A : MatR R n ℓ)
    (s : VecR R n ℓ) : VecR R n ℓ := fun i => ∑ j : Fin ℓ, A i j * s j

/-- Transposing a matrix twice returns the original matrix. -/
@[simp] theorem matTranspose_transpose {R : Type*} {n ℓ : ℕ} (A : MatR R n ℓ) :
    matTranspose (matTranspose A) = A := rfl

/-- Inner product is symmetric over a commutative ring. -/
theorem vecDot_comm {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v : VecR R n ℓ) :
    vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun i _ => Poly.mul_comm (u i) (v i)

/-- Inner product distributes over vector addition on the left. -/
theorem vecDot_add_left {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot (vecAdd u v) w = vecDot u w + vecDot v w := by
  simp only [vecDot, vecAdd, Poly.right_distrib, Finset.sum_add_distrib]

/-- Inner product distributes over vector addition on the right. -/
theorem vecDot_add_right {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot u (vecAdd v w) = vecDot u v + vecDot u w := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm v u, vecDot_comm w u]

/-- Inner product distributes over vector subtraction on the left. -/
theorem vecDot_sub_left {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot (vecSub u v) w = vecDot u w - vecDot v w := by
  simp only [vecDot, vecSub, sub_mul, Finset.sum_sub_distrib]

/-- Inner product distributes over vector subtraction on the right. -/
theorem vecDot_sub_right {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] (u v w : VecR R n ℓ) :
    vecDot u (vecSub v w) = vecDot u v - vecDot u w := by
  rw [vecDot_comm, vecDot_sub_left, vecDot_comm v u, vecDot_comm w u]

/-- Matrix-vector multiplication distributes over vector addition. -/
theorem matVecMul_add {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (A : MatR R n ℓ) (u v : VecR R n ℓ) :
    matVecMul A (vecAdd u v) = vecAdd (matVecMul A u) (matVecMul A v) := by
  funext i; simp only [matVecMul, vecAdd, Poly.left_distrib, Finset.sum_add_distrib]

/-- **Transpose inner-product identity.** `(Aᵀ * s) ⋅ s' = s ⋅ (A * s')`, the algebraic
cancellation underlying Kopis and Saber decryption. -/
theorem vecDot_matTranspose_mul {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (A : MatR R n ℓ) (s s' : VecR R n ℓ) :
    vecDot (matVecMul (matTranspose A) s) s' = vecDot s (matVecMul A s') := by
  simp only [vecDot, matVecMul, matTranspose, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Poly.mul_comm (A i j) (s i), Poly.mul_assoc]

/-- Symmetric form: `(A * s') ⋅ s = (Aᵀ * s) ⋅ s'`. -/
theorem vecDot_matVecMul_comm {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (A : MatR R n ℓ) (s s' : VecR R n ℓ) :
    vecDot (matVecMul A s') s = vecDot (matVecMul (matTranspose A) s) s' := by
  rw [vecDot_comm, vecDot_matTranspose_mul]

/-- A ring homomorphism commutes with module inner products. -/
theorem vecDot_map {R S : Type*} [CommRing R] [CommRing S] {n ℓ : ℕ} [NeZero n]
    (φ : R →+* S) (u v : VecR R n ℓ) :
    (vecDot u v).map φ = vecDot (vecMap φ u) (vecMap φ v) := by
  change Poly.mapRingHom φ (vecDot u v) = vecDot (vecMap φ u) (vecMap φ v)
  simp only [vecDot, vecMap, map_sum, map_mul, Poly.mapRingHom_apply]

/-- A ring homomorphism commutes with matrix-vector multiplication. -/
theorem matVecMul_map {R S : Type*} [CommRing R] [CommRing S] {n ℓ : ℕ} [NeZero n]
    (φ : R →+* S) (A : MatR R n ℓ) (s : VecR R n ℓ) :
    vecMap φ (matVecMul A s) = matVecMul (matMap φ A) (vecMap φ s) := by
  funext i
  change Poly.mapRingHom φ (matVecMul A s i) = matVecMul (matMap φ A) (vecMap φ s) i
  simp only [matVecMul, matMap, vecMap, map_sum, map_mul, Poly.mapRingHom_apply]

/-! ## Modulus reduction and `2^(logQ - logP)` scaling between `R_p` and `R_q` -/

/-- Canonical ring reduction `ZMod P.q →+* ZMod P.p`. -/
def castQP (P : XiphosParams) : ZMod P.q →+* ZMod P.p :=
  ZMod.castHom ⟨2 ^ P.shiftQP, by rw [P.q_eq_shift_mul_p, Nat.mul_comm]⟩ (ZMod P.p)

/-- Lift `x : ZMod P.p` into `ZMod P.q` by multiplying by `2 ^ (logQ - logP)`. -/
def scaleUpCoeff (P : XiphosParams) (x : ZMod P.p) : ZMod P.q :=
  ((2 ^ P.shiftQP * x.val : ℕ) : ZMod P.q)

/-- Lift a polynomial in `R_p` into `R_q` by multiplying coefficients by `2 ^ (logQ - logP)`. -/
def scaleUpPoly (P : XiphosParams) (f : PolyP P) : PolyQ P := f.map (scaleUpCoeff P)

/-- Lift a vector in `VecR_p` into `VecR_q` entry-wise. -/
def scaleUpVec (P : XiphosParams) (u : VecR (ZMod P.p) P.n P.ℓ) : VecR (ZMod P.q) P.n P.ℓ :=
  vecMap (scaleUpCoeff P) u

/-- `scaleUpCoeff` sends `0` to `0`. -/
@[simp] theorem scaleUpCoeff_zero (P : XiphosParams) : scaleUpCoeff P 0 = 0 := by
  simp [scaleUpCoeff]

/-- `scaleUpCoeff` preserves addition. -/
theorem scaleUpCoeff_add (P : XiphosParams) (x y : ZMod P.p) :
    scaleUpCoeff P (x + y) = scaleUpCoeff P x + scaleUpCoeff P y := by
  unfold scaleUpCoeff
  rw [ZMod.val_add, show 2 ^ P.shiftQP * ((x.val + y.val) % P.p) =
    (2 ^ P.shiftQP * (x.val + y.val)) % P.q by rw [P.q_eq_shift_mul_p, Nat.mul_mod_mul_left],
    ZMod.natCast_mod, Nat.mul_add, Nat.cast_add]

/-- `scaleUpCoeff` preserves negation. -/
theorem scaleUpCoeff_neg (P : XiphosParams) (x : ZMod P.p) :
    scaleUpCoeff P (-x) = -scaleUpCoeff P x :=
  eq_neg_of_add_eq_zero_left (by rw [← scaleUpCoeff_add, neg_add_cancel, scaleUpCoeff_zero])

/-- `scaleUpCoeff` preserves subtraction. -/
theorem scaleUpCoeff_sub (P : XiphosParams) (x y : ZMod P.p) :
    scaleUpCoeff P (x - y) = scaleUpCoeff P x - scaleUpCoeff P y := by
  rw [sub_eq_add_neg, scaleUpCoeff_add, scaleUpCoeff_neg, ← sub_eq_add_neg]

/-- `scaleUpCoeff` commutes with integer casts up to the factor `2 ^ shiftQP`. -/
theorem scaleUpCoeff_intCast (P : XiphosParams) (z : ℤ) :
    scaleUpCoeff P (z : ZMod P.p) = ((2 ^ P.shiftQP : ℕ) : ZMod P.q) * (z : ZMod P.q) := by
  have h1 : scaleUpCoeff P (1 : ZMod P.p) = ((2 ^ P.shiftQP : ℕ) : ZMod P.q) := by
    have hp1 : 1 < P.p := calc 1 < 2 ^ 2 := by omega
      _ ≤ 2 ^ P.logP := Nat.pow_le_pow_right (by omega) P.two_le_logP
    simp [scaleUpCoeff, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
  induction z using Int.induction_on with
  | zero => simp
  | succ _ ih =>
    rw [Int.cast_add, Int.cast_one, scaleUpCoeff_add, ih, h1, Int.cast_add, Int.cast_one,
      mul_add, mul_one]
  | pred _ ih =>
    rw [Int.cast_sub, Int.cast_one, scaleUpCoeff_sub, ih, h1, Int.cast_sub, Int.cast_one,
      mul_sub, mul_one]

/-- `scaleUpCoeff (x * castQP y) = scaleUpCoeff x * y`. -/
theorem scaleUpCoeff_mul_castQP (P : XiphosParams) (x : ZMod P.p) (y : ZMod P.q) :
    scaleUpCoeff P (x * castQP P y) = scaleUpCoeff P x * y := by
  have hy : castQP P y = ((y.val : ℕ) : ZMod P.p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    simp [castQP]
  rw [hy]
  unfold scaleUpCoeff
  have hval : (x * (y.val : ZMod P.p)).val = (x.val * y.val) % P.p := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  have hmod : 2 ^ P.shiftQP * ((x.val * y.val) % P.p) =
      (2 ^ P.shiftQP * (x.val * y.val)) % P.q := by
    generalize x.val * y.val = m
    rw [P.q_eq_shift_mul_p, Nat.mul_mod_mul_left]
  rw [hval, hmod, ZMod.natCast_mod]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]

/-- `scaleUpCoeff` is injective. -/
theorem scaleUpCoeff_injective (P : XiphosParams) : Function.Injective (scaleUpCoeff P) := by
  intro x y heq
  unfold scaleUpCoeff at heq
  have hx : 2 ^ P.shiftQP * x.val < P.q :=
    P.q_eq_shift_mul_p ▸ Nat.mul_lt_mul_of_pos_left x.val_lt (Nat.two_pow_pos _)
  have hy : 2 ^ P.shiftQP * y.val < P.q :=
    P.q_eq_shift_mul_p ▸ Nat.mul_lt_mul_of_pos_left y.val_lt (Nat.two_pow_pos _)
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
  exact ZMod.val_injective P.p (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hval)

/-- `scaleUpPoly` preserves subtraction. -/
theorem scaleUpPoly_sub (P : XiphosParams) (f g : PolyP P) :
    scaleUpPoly P (f - g) = scaleUpPoly P f - scaleUpPoly P g := by
  ext i; exact scaleUpCoeff_sub P _ _

/-- `scaleUpPoly` preserves finite sums. -/
theorem scaleUpPoly_sum (P : XiphosParams) {ι : Type*} (s : Finset ι) (f : ι → PolyP P) :
    scaleUpPoly P (∑ x ∈ s, f x) = ∑ x ∈ s, scaleUpPoly P (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; simp [scaleUpPoly]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext i; exact scaleUpCoeff_add P _ _

/-- `scaleUpPoly` commutes with multiplication against a `castQP`-reduced factor. -/
theorem scaleUpPoly_mul_castQP (P : XiphosParams) (f : PolyP P) (g : PolyQ P) :
    scaleUpPoly P (f * g.map (castQP P)) = scaleUpPoly P f * g := by
  ext k
  simp only [scaleUpPoly, Poly.map_coeff, Poly.mul_coeff]
  have hsum : ∀ (s : Finset (Fin P.n)) (F : Fin P.n → ZMod P.p),
      scaleUpCoeff P (∑ i ∈ s, F i) = ∑ i ∈ s, scaleUpCoeff P (F i) := by
    intro s F; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, scaleUpCoeff_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact scaleUpCoeff_mul_castQP P _ _
  · rw [scaleUpCoeff_neg, scaleUpCoeff_mul_castQP]

/-- `scaleUpPoly` lifts `u ⋅ (castQP v)` in `R_p` to `(scaleUpVec u) ⋅ v` in `R_q`. -/
theorem scaleUpPoly_vecDot_castQP (P : XiphosParams)
    (u : VecR (ZMod P.p) P.n P.ℓ) (v : VecR (ZMod P.q) P.n P.ℓ) :
    scaleUpPoly P (vecDot u (vecMap (castQP P) v)) = vecDot (scaleUpVec P u) v := by
  unfold vecDot scaleUpVec vecMap
  rw [scaleUpPoly_sum]
  exact Finset.sum_congr rfl fun i _ => scaleUpPoly_mul_castQP P (u i) (v i)

/-! ## Centered integer representatives -/

/-- Centered integer representative of `x : ZMod m` in `[-(m/2), m/2)` (for even `m`). -/
def centeredVal {m : ℕ} [NeZero m] (x : ZMod m) : ℤ :=
  if 2 * x.val < m then (x.val : ℤ) else (x.val : ℤ) - (m : ℤ)

/-- Reducing `centeredVal x` modulo `m` recovers `x`. -/
theorem intCast_centeredVal {m : ℕ} [NeZero m] (x : ZMod m) :
    (centeredVal x : ZMod m) = x := by
  unfold centeredVal; split_ifs <;> simp

/-- For an even modulus `2 * k`, `centeredVal x ∈ [-k, k)`. -/
theorem centeredVal_bounds {k : ℕ} [NeZero (2 * k)] (x : ZMod (2 * k)) :
    -(k : ℤ) ≤ centeredVal x ∧ centeredVal x < (k : ℤ) := by
  unfold centeredVal; have := x.val_lt; split_ifs <;> omega

/-- For an even modulus `2 * k`, `|centeredVal x| ≤ k`. -/
theorem abs_centeredVal_le {k : ℕ} [NeZero (2 * k)] (x : ZMod (2 * k)) :
    |centeredVal x| ≤ (k : ℤ) := by
  have ⟨hlo, hhi⟩ := centeredVal_bounds x; exact abs_le.mpr ⟨hlo, by omega⟩

/-! ## Kopis rounding, compression, and message decoding -/

/-- `CompressToR10` on a coefficient (`compress_to_r10` in `vendor/kopis/src/pke.rs`). -/
def compressToRpCoeff (P : XiphosParams) (x : ZMod P.q) : ZMod P.p :=
  (((x + (P.h1 : ZMod P.q)).val / 2 ^ P.shiftQP : ℕ) : ZMod P.p)

/-- Exact signed rounding error `h₁ - ((x + h₁) mod q) % 2^shiftQP` of `compressToRpCoeff`. -/
def compressToRpErr (P : XiphosParams) (x : ZMod P.q) : ℤ :=
  (P.h1 : ℤ) - (((x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP : ℕ) : ℤ)

/-- `CompressToR10` on a polynomial in `R_q`. -/
def compressToRpPoly (P : XiphosParams) (f : PolyQ P) : PolyP P := f.map (compressToRpCoeff P)
/-- `CompressToR10` on a vector in `VecR_q`. -/
def compressToR10 (P : XiphosParams) (v : VecR (ZMod P.q) P.n P.ℓ) : VecR (ZMod P.p) P.n P.ℓ :=
  vecMap (compressToRpCoeff P) v
/-- Exact signed rounding-error polynomial of `compressToRpPoly`. -/
def compressToRpErrPoly (P : XiphosParams) (f : PolyQ P) : PolyZ P.n := f.map (compressToRpErr P)
/-- Exact signed rounding-error vector of `compressToR10`. -/
def compressToR10ErrVec (P : XiphosParams) (v : VecR (ZMod P.q) P.n P.ℓ) : VecR ℤ P.n P.ℓ :=
  vecMap (compressToRpErr P) v

/-- **Exact `CompressToR10` rounding identity.** `scaleUpCoeff (compressToRpCoeff x) = x + err`. -/
theorem scaleUpCoeff_compressToRpCoeff (P : XiphosParams) (x : ZMod P.q) :
    scaleUpCoeff P (compressToRpCoeff P x) = x + (compressToRpErr P x : ZMod P.q) := by
  unfold scaleUpCoeff compressToRpCoeff compressToRpErr
  set z := (x + (P.h1 : ZMod P.q)).val with hz
  have hdivlt : z / 2 ^ P.shiftQP < P.p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← P.q_eq_shift_mul_p]
    exact ZMod.val_lt _
  rw [ZMod.val_natCast_of_lt hdivlt]
  have hcast : ((2 ^ P.shiftQP * (z / 2 ^ P.shiftQP) : ℕ) : ZMod P.q) +
      ((z % 2 ^ P.shiftQP : ℕ) : ZMod P.q) = x + (P.h1 : ZMod P.q) := by
    rw [← Nat.cast_add, Nat.div_add_mod, hz, ZMod.natCast_zmod_val]
  rw [eq_sub_of_add_eq hcast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, add_sub_assoc]

/-- Vector form: `scaleUpVec (compressToR10 v) = v + e`. -/
theorem scaleUpVec_compressToR10 (P : XiphosParams) (v : VecR (ZMod P.q) P.n P.ℓ) :
    scaleUpVec P (compressToR10 P v) =
      vecAdd v (vecMap (Int.cast : ℤ → ZMod P.q) (compressToR10ErrVec P v)) := by
  funext i; ext k; exact scaleUpCoeff_compressToRpCoeff P ((v i).coeff k)

/-- **Exact `CompressToR10` error range:** `compressToRpErr P x ∈ (-h₁, h₁]` (`[-3, 4]` in Kopis). -/
theorem compressToRpErr_bounds (P : XiphosParams) (x : ZMod P.q) :
    -(P.h1 : ℤ) < compressToRpErr P x ∧ compressToRpErr P x ≤ (P.h1 : ℤ) := by
  unfold compressToRpErr
  have hmod : (x + (P.h1 : ZMod P.q)).val % 2 ^ P.shiftQP < 2 * P.h1 :=
    P.two_pow_shiftQP_eq_two_mul_h1 ▸ Nat.mod_lt _ (Nat.two_pow_pos P.shiftQP)
  omega

/-- **`CompressToR10` `∞`-norm bound:** `|compressToRpErr P x| ≤ h₁`. -/
theorem abs_compressToRpErr_le (P : XiphosParams) (x : ZMod P.q) :
    |compressToRpErr P x| ≤ (P.h1 : ℤ) := by
  have ⟨hlo, hhi⟩ := compressToRpErr_bounds P x; exact abs_le.mpr ⟨by omega, hhi⟩

/-- `CompressToRt` on a coefficient (`compress_to_rt` in `vendor/kopis/src/pke.rs`). -/
def compressToRTCoeff (P : XiphosParams) (r : ZMod P.p) : ZMod P.T :=
  (((r + (P.h1 : ZMod P.p)).val / 2 ^ P.shiftPT : ℕ) : ZMod P.T)

/-- `CompressToRt` on a polynomial in `R_p`. -/
def compressToRT (P : XiphosParams) (r : PolyP P) : PolyT P := r.map (compressToRTCoeff P)

/-- Ciphertext decompression shift `(cm as R_p) << (logP - logT)` on a coefficient. -/
def shiftLeftFromT (P : XiphosParams) (cm : ZMod P.T) : ZMod P.p :=
  ((cm.val * 2 ^ P.shiftPT : ℕ) : ZMod P.p)

/-- Ciphertext decompression shift on a polynomial in `R_T`. -/
def shiftLeftFromTPoly (P : XiphosParams) (cm : PolyT P) : PolyP P := cm.map (shiftLeftFromT P)

/-- Centered rounding error `((r + h₁) mod p) % 2^shiftPT - 2^(shiftPT - 1)` of `CompressToRt`. -/
def compressToRTErr (P : XiphosParams) (r : ZMod P.p) : ℤ :=
  (((r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT : ℕ) : ℤ) - (2 ^ (P.shiftPT - 1) : ℤ)

/-- Centered rounding-error polynomial of `compressToRT`. -/
def compressToRTErrPoly (P : XiphosParams) (r : PolyP P) : PolyZ P.n := r.map (compressToRTErr P)

/-- **Exact `CompressToRt` decompression identity.** -/
theorem shiftLeftFromT_compressToRTCoeff (P : XiphosParams) (r : ZMod P.p) :
    shiftLeftFromT P (compressToRTCoeff P r) =
      r + (P.h1 : ZMod P.p) - (2 ^ (P.shiftPT - 1) : ZMod P.p) -
        (compressToRTErr P r : ZMod P.p) := by
  unfold shiftLeftFromT compressToRTCoeff compressToRTErr
  set z := (r + (P.h1 : ZMod P.p)).val with hz
  have hdivlt : z / 2 ^ P.shiftPT < P.T := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← P.p_eq_shift_mul_T]
    exact ZMod.val_lt _
  rw [ZMod.val_natCast_of_lt hdivlt]
  have hdecomp : (z / 2 ^ P.shiftPT) * 2 ^ P.shiftPT + z % 2 ^ P.shiftPT = z := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod z (2 ^ P.shiftPT)
  have hcast : (((z / 2 ^ P.shiftPT) * 2 ^ P.shiftPT : ℕ) : ZMod P.p) +
      ((z % 2 ^ P.shiftPT : ℕ) : ZMod P.p) = r + (P.h1 : ZMod P.p) := by
    rw [← Nat.cast_add, hdecomp, hz, ZMod.natCast_zmod_val]
  rw [eq_sub_of_add_eq hcast, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    sub_sub_sub_cancel_right]

/-- **Exact `CompressToRt` error range:** `[-2^(shiftPT - 1), 2^(shiftPT - 1))`. -/
theorem compressToRTErr_bounds (P : XiphosParams) (r : ZMod P.p) :
    -(2 ^ (P.shiftPT - 1) : ℤ) ≤ compressToRTErr P r ∧
      compressToRTErr P r < (2 ^ (P.shiftPT - 1) : ℤ) := by
  unfold compressToRTErr
  have hpow : 2 ^ P.shiftPT = 2 * 2 ^ (P.shiftPT - 1) := by
    have h : P.shiftPT = (P.shiftPT - 1) + 1 := by have := P.shiftPT_pos; omega
    conv_lhs => rw [h]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmodZ : (((r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT : ℕ) : ℤ) <
      2 * (2 ^ (P.shiftPT - 1) : ℤ) := by
    exact_mod_cast (hpow ▸ Nat.mod_lt _ (Nat.two_pow_pos P.shiftPT) :
      (r + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT < 2 * 2 ^ (P.shiftPT - 1))
  omega

/-- **`CompressToRt` `∞`-norm bound:** `|compressToRTErr P r| ≤ 2^(shiftPT - 1)`. -/
theorem abs_compressToRTErr_le (P : XiphosParams) (r : ZMod P.p) :
    |compressToRTErr P r| ≤ (2 ^ (P.shiftPT - 1) : ℤ) := by
  have ⟨hlo, hhi⟩ := compressToRTErr_bounds P r; exact abs_le.mpr ⟨hlo, by omega⟩

/-- Message encoding `(m as R_p) << (logP - 1)` on a bit (`m.shift_left(9)` in `pke.rs`). -/
def encodeMsgCoeff (P : XiphosParams) (m : ZMod 2) : ZMod P.p :=
  ((m.val * 2 ^ (P.logP - 1) : ℕ) : ZMod P.p)

/-- Message encoding on a polynomial in `R_2`. -/
def encodeMsgPoly (P : XiphosParams) (m : Poly2 P) : PolyP P := m.map (encodeMsgCoeff P)

/-- `DecodeMsg` on a coefficient (`decode_msg` in `vendor/kopis/src/pke.rs`). -/
def decodeMsgCoeff (P : XiphosParams) (x : ZMod P.p) : ZMod 2 :=
  (((x + (P.h2 : ZMod P.p)).val / 2 ^ (P.logP - 1) : ℕ) : ZMod 2)

/-- `DecodeMsg` on a polynomial in `R_p`. -/
def decodeMsgPoly (P : XiphosParams) (x : PolyP P) : Poly2 P := x.map (decodeMsgCoeff P)

/-- Expansion `(P.h2 : ZMod P.p) = 2^(logP - 2) - 2^(shiftPT - 1) + h1`. -/
theorem h2_cast_eq (P : XiphosParams) :
    (P.h2 : ZMod P.p) =
      ((2 ^ (P.logP - 2) : ℕ) : ZMod P.p) -
        ((2 ^ (P.shiftPT - 1) : ℕ) : ZMod P.p) +
        (P.h1 : ZMod P.p) := by
  unfold XiphosParams.h2 XiphosParams.shiftPT
  rw [Nat.cast_add, Nat.cast_sub P.half_shiftPT_le_quarter_p]

/-- **Exact `DecodeMsg` threshold theorem.** If `x + h₂ = encodeMsgCoeff m + p/4 + e` in `ZMod p`
with `e ∈ [-p/4, p/4)`, then `decodeMsgCoeff P x = m`. -/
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
    have := P.two_le_logP
    rw [hQ, show P.logP - 1 = (P.logP - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hp : P.p = 4 * Q := P.p_eq_four_mul_quarter
  have hQpos : 0 < Q := Nat.two_pow_pos _
  rcases (by have := m.val_lt; omega : m.val = 0 ∨ m.val = 1) with hm0 | hm1
  · have hm_eq : m = 0 := ZMod.val_injective 2 hm0
    subst hm_eq
    have hsum : encodeMsgCoeff P 0 + (Q : ZMod P.p) + (e : ZMod P.p) =
        ((((Q : ℤ) + e).toNat : ℕ) : ZMod P.p) := by
      have hc : ((((Q : ℤ) + e).toNat : ℕ) : ℤ) = (Q : ℤ) + e := Int.toNat_of_nonneg (by omega)
      conv_rhs => rw [← Int.cast_natCast (R := ZMod P.p), hc]
      simp [encodeMsgCoeff]
    rw [hsum, ZMod.val_natCast_of_lt (by omega), hhalf, Nat.div_eq_of_lt (by omega)]; rfl
  · have hm_eq : m = 1 := ZMod.val_injective 2 hm1
    subst hm_eq
    have hsum : encodeMsgCoeff P 1 + (Q : ZMod P.p) + (e : ZMod P.p) =
        ((((3 * (Q : ℤ) + e).toNat : ℕ) : ZMod P.p)) := by
      have hc : ((((3 * (Q : ℤ) + e).toNat : ℕ) : ℤ)) = 3 * (Q : ℤ) + e :=
        Int.toNat_of_nonneg (by omega)
      conv_rhs => rw [← Int.cast_natCast (R := ZMod P.p), hc]
      unfold encodeMsgCoeff
      simp only [show (1 : ZMod 2).val = 1 from rfl, one_mul, hhalf]
      have h3Q : 3 * (Q : ℤ) + e = ((2 * Q + Q : ℕ) : ℤ) + e := by omega
      rw [h3Q, Int.cast_add, Int.cast_natCast, Nat.cast_add]
    rw [hsum, ZMod.val_natCast_of_lt (by omega), hhalf]
    have hdiv : (3 * (Q : ℤ) + e).toNat / (2 * Q) = 1 := Nat.le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
    rw [hdiv]; rfl

end Xiphos.Kopis
