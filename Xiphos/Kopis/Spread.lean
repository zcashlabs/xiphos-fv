module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Params
public import Xiphos.Security.MLWR

@[expose] public section

/-!
# Kopis centered binomial min-entropy and ciphertext γ-spreadness

This module formalizes the probabilistic properties of Kopis ephemeral secrets and ciphertexts
needed by the QROM Fujisaki–Okamoto (FO) decryption-simulation reductions:

* **Centered Binomial Distribution (`CBD_μ`)**: `cbdWeight`, `cbdPMF`, `cbdVal`, `cbdCoeffQ`, and
  `cbdSecretPMF` model the Kopis secret-sampling distribution `a - b` where `a, b ~ Binomial(μ/2, 1/2)`
  (`vendor/kopis/src/sample.rs`: `μ = 8` for Kopis-768 and `μ = 6` for Kopis-1024).
* **Exact per-coordinate maximum probability (`cbd_max_prob_eq`, `cbd8_max_prob_eq`,
  `cbd6_max_prob_eq`)**: the peak probability is `Nat.choose μ (μ / 2) / 2 ^ μ`, evaluating to
  `70 / 256 = 35 / 128` for Kopis-768 and `20 / 64 = 5 / 16` for Kopis-1024.
* **Ephemeral secret min-entropy bounds (`kopis768_ephemeral_min_entropy_error_bound`,
  `kopis1024_ephemeral_min_entropy_error_bound`)**: across all `ℓ * n` independent coordinates,
  every fixed ephemeral secret vector occurs with probability at most `(1 / 2) ^ 1436` for
  Kopis-768 (`768` coordinates) and `(1 / 2) ^ 1718` for Kopis-1024 (`1024` coordinates).
* **Ciphertext `γ`-spreadness (`IsGammaSpread`, `IsPkeGammaSpread`) and LWR-to-spread reduction
  (`kopis_gamma_spread_of_mlwr_error_bound`, `kopis768_gamma_spread_of_mlwr_error_bound`,
  `kopis1024_gamma_spread_of_mlwr_error_bound`)**: when the compressed vector
  `b' = CompressToR10(A * s')` is indistinguishable from uniform `U(R_p^ℓ)` via single-secret
  (`1`-block) Decision-MLWR, the ciphertext collision probability is bounded by the uniform
  collision floor `2 ^ (-7680)` (Kopis-768) or `2 ^ (-10240)` (Kopis-1024) plus the `1`-block
  Decision-MLWR distinguishing advantage.

## Scope and modeling boundary

The min-entropy bounds hold unconditionally for exact i.i.d. `CBD_μ` sampling. The ciphertext
spread reduction bounds the collision probability averaged over a uniform public matrix `A`
(matching `GenMat(ρ_d)` in the random-oracle model) relative to single-secret Decision-MLWR;
worst-case fixed-matrix spreadness and concrete MLWR hardness remain external assumptions.
-/

namespace Xiphos.Kopis

open Finset Xiphos.Oracle Xiphos.Security
open scoped BigOperators ENNReal

/-! ## Finite-type instances for Kopis rings and ciphertexts -/

/-- Equivalence between a negacyclic polynomial `Poly R n` and its coefficient function `Fin n → R`. -/
def Poly.equivFun {R : Type*} {n : ℕ} : Poly R n ≃ (Fin n → R) where
  toFun f := f.coeff
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `Poly R n` transferred from `Fin n → R`. -/
instance Poly.instFintype {R : Type*} {n : ℕ} [Fintype R] : Fintype (Poly R n) :=
  Fintype.ofEquiv (Fin n → R) Poly.equivFun.symm

/-- `Nonempty` instance on `Poly R n` whenever `R` is nonempty. -/
instance Poly.instNonempty {R : Type*} {n : ℕ} [Nonempty R] : Nonempty (Poly R n) :=
  ⟨⟨fun _ => Classical.arbitrary R⟩⟩

/-- Computable `DecidableEq` instance on `Poly R n` when `R` has decidable equality. -/
instance Poly.instDecidableEq {R : Type*} {n : ℕ} [DecidableEq R] : DecidableEq (Poly R n) :=
  fun f g =>
    decidable_of_iff (∀ i : Fin n, f.coeff i = g.coeff i)
      ⟨fun h => Poly.ext (funext h), fun h i => congrArg (fun p => p.coeff i) h⟩

/-- Equivalence between `PkeCiphertext P` and the product `VecR (ZMod P.p) P.n P.ℓ × PolyT P`. -/
def PkeCiphertext.equivProd (P : XiphosParams) :
    PkeCiphertext P ≃ (VecR (ZMod P.p) P.n P.ℓ × PolyT P) where
  toFun ct := (ct.vecBPrime, ct.cm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `PkeCiphertext P`. -/
instance PkeCiphertext.instFintype (P : XiphosParams) : Fintype (PkeCiphertext P) :=
  Fintype.ofEquiv _ (PkeCiphertext.equivProd P).symm

/-- `Nonempty` instance on `PkeCiphertext P`. -/
instance PkeCiphertext.instNonempty (P : XiphosParams) : Nonempty (PkeCiphertext P) :=
  ⟨⟨fun _ => 0, 0⟩⟩

/-- Computable `DecidableEq` instance on `PkeCiphertext P`. -/
instance PkeCiphertext.instDecidableEq (P : XiphosParams) : DecidableEq (PkeCiphertext P) :=
  fun c₁ c₂ =>
    decidable_of_iff (c₁.vecBPrime = c₂.vecBPrime ∧ c₁.cm = c₂.cm)
      ⟨fun ⟨h₁, h₂⟩ => by cases c₁; cases c₂; simp_all,
       fun h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- Cardinality of `Poly R n` is `|R| ^ n`. -/
theorem card_poly {R : Type*} {n : ℕ} [Fintype R] :
    Fintype.card (Poly R n) = Fintype.card R ^ n := by
  rw [Fintype.card_congr Poly.equivFun, Fintype.card_fun, Fintype.card_fin]

/-- Cardinality of `PolyP P` is `2 ^ (logP * n)`. -/
theorem card_polyP (P : XiphosParams) :
    Fintype.card (PolyP P) = 2 ^ (P.logP * P.n) := by
  rw [card_poly, ZMod.card, XiphosParams.p, ← Nat.pow_mul]

/-- Cardinality of `PolyT P` is `2 ^ (logT * n)`. -/
theorem card_polyT (P : XiphosParams) :
    Fintype.card (PolyT P) = 2 ^ (P.logT * P.n) := by
  rw [card_poly, ZMod.card, XiphosParams.T, ← Nat.pow_mul]

/-- Cardinality of `Poly2 P` is `2 ^ n`. -/
theorem card_poly2 (P : XiphosParams) :
    Fintype.card (Poly2 P) = 2 ^ P.n := by
  rw [card_poly, ZMod.card]

/-- Cardinality of `VecR (ZMod P.p) P.n P.ℓ` is `2 ^ (logP * n * ℓ)`. -/
theorem card_vecRP (P : XiphosParams) :
    Fintype.card (VecR (ZMod P.p) P.n P.ℓ) = 2 ^ (P.logP * P.n * P.ℓ) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_polyP, ← Nat.pow_mul]

/-- Cardinality of `PkeCiphertext P` is `2 ^ (logP * n * ℓ + logT * n)`. -/
theorem card_pkeCiphertext (P : XiphosParams) :
    Fintype.card (PkeCiphertext P) = 2 ^ (P.logP * P.n * P.ℓ + P.logT * P.n) := by
  rw [Fintype.card_congr (PkeCiphertext.equivProd P), Fintype.card_prod, card_vecRP, card_polyT,
    ← Nat.pow_add]

/-- Bridge equation: the Kopis-768 compressed ciphertext vector space `R_p^3` has cardinality
`2 ^ 7680`. -/
theorem kopis768_card_vecRP :
    Fintype.card (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) =
      2 ^ 7680 := by
  rw [card_vecRP]
  congr 1

/-- Bridge equation: the Kopis-1024 compressed ciphertext vector space `R_p^4` has cardinality
`2 ^ 10240`. -/
theorem kopis1024_card_vecRP :
    Fintype.card (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) =
      2 ^ 10240 := by
  rw [card_vecRP]
  congr 1

/-- Bridge equation: the full Kopis-768 ciphertext space `PkeCiphertext xiphos768Params` has
cardinality `2 ^ 8704` (`1088` bytes). -/
theorem kopis768_card_pkeCiphertext :
    Fintype.card (PkeCiphertext xiphos768Params) = 2 ^ 8704 := by
  rw [card_pkeCiphertext]
  congr 1

/-- Bridge equation: the full Kopis-1024 ciphertext space `PkeCiphertext xiphos1024Params` has
cardinality `2 ^ 11776` (`1472` bytes). -/
theorem kopis1024_card_pkeCiphertext :
    Fintype.card (PkeCiphertext xiphos1024Params) = 2 ^ 11776 := by
  rw [card_pkeCiphertext]
  congr 1

/-! ## Centered Binomial Distribution (`CBD_μ`) -/

/-- Exact rational point probability `Nat.choose μ k / 2 ^ μ` of the `k`-th outcome of `CBD_μ`. -/
def cbdWeight (μ : ℕ) (k : Fin (μ + 1)) : ℚ :=
  (Nat.choose μ k.val : ℚ) / (2 ^ μ : ℚ)

/-- Centered integer value `k - μ / 2` corresponding to outcome `k : Fin (μ + 1)` of `CBD_μ`. -/
def cbdVal (μ : ℕ) (k : Fin (μ + 1)) : ℤ :=
  (k.val : ℤ) - ((μ / 2 : ℕ) : ℤ)

/-- `cbdVal μ` is injective on `Fin (μ + 1)`, so centered values inherit the exact binomial
probabilities without collisions. -/
theorem cbdVal_injective (μ : ℕ) : Function.Injective (cbdVal μ) := by
  intro a b h
  unfold cbdVal at h
  exact Fin.ext (by omega)

/-- Lift a `CBD` outcome `k : Fin (P.μ + 1)` into `ZMod P.q` via its centered integer value. -/
def cbdCoeffQ (P : XiphosParams) (k : Fin (P.μ + 1)) : ZMod P.q :=
  (cbdVal P.μ k : ZMod P.q)

/-- Whenever `P.μ < P.q`, the `ZMod P.q` embedding `cbdCoeffQ P` is injective on `Fin (P.μ + 1)`. -/
theorem cbdCoeffQ_injective (P : XiphosParams) (hμq : P.μ < P.q) :
    Function.Injective (cbdCoeffQ P) := by
  intro a b h
  unfold cbdCoeffQ cbdVal at h
  have hsub : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : ZMod P.q) = 0 := by
    have h1 : (((a.val : ℤ) - ((P.μ / 2 : ℕ) : ℤ)) -
        ((b.val : ℤ) - ((P.μ / 2 : ℕ) : ℤ)) : ℤ) = (a.val : ℤ) - (b.val : ℤ) := by omega
    rw [← h1, Int.cast_sub, h, sub_self]
  have hdvd : (P.q : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.q).mp hsub
  obtain ⟨t, ht⟩ := hdvd
  have ha := a.isLt
  have hb := b.isLt
  have ht0 : t = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (P.q : ℤ) * t ≤ -(P.q : ℤ) := by nlinarith
      omega
    · have : (P.q : ℤ) ≤ (P.q : ℤ) * t := by nlinarith
      omega
  rw [ht0, mul_zero] at ht
  exact Fin.ext (by omega)

/-- Sum of `Nat.choose μ k` over `k : Fin (μ + 1)` equals `2 ^ μ`. -/
theorem sum_fin_choose (μ : ℕ) :
    ∑ k : Fin (μ + 1), Nat.choose μ k.val = 2 ^ μ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose μ k) (μ + 1)]
  exact Nat.sum_range_choose μ

/-- Sum of `cbdWeight μ k` over `k : Fin (μ + 1)` equals `1`. -/
theorem sum_cbdWeight (μ : ℕ) : ∑ k : Fin (μ + 1), cbdWeight μ k = 1 := by
  unfold cbdWeight
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_fin_choose]
  push_cast
  have hne : (2 ^ μ : ℚ) ≠ 0 := by positivity
  exact div_self hne

/-- Probability mass function of `CBD_μ` over `Fin (μ + 1)` (with `k` representing centered value
`cbdVal μ k = k - μ / 2`). -/
noncomputable def cbdPMF (μ : ℕ) : PMF (Fin (μ + 1)) :=
  PMF.ofFintype (fun k : Fin (μ + 1) => (Nat.choose μ k.val : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) <| by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_fin_choose]
    push_cast
    have hne0 : (2 ^ μ : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.two_pow_pos μ).ne'
    have hnetop : (2 ^ μ : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    exact ENNReal.mul_inv_cancel hne0 hnetop

/-- Pointwise evaluation of `cbdPMF μ`. -/
theorem cbdPMF_apply (μ : ℕ) (k : Fin (μ + 1)) :
    cbdPMF μ k = (Nat.choose μ k.val : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞) := rfl

/-- Binomial coefficients are maximized at the central index `μ / 2`: for all `k`,
`Nat.choose μ k ≤ Nat.choose μ (μ / 2)`. -/
theorem choose_le_choose_half (μ k : ℕ) : Nat.choose μ k ≤ Nat.choose μ (μ / 2) :=
  Nat.choose_le_middle k μ

/-- **Exact maximum per-coordinate probability of `CBD_μ` (rational form).** Every outcome `k`
has probability at most `Nat.choose μ (μ / 2) / 2 ^ μ`, attained at `k = μ / 2` (centered `0`). -/
theorem cbd_max_prob_eq (μ : ℕ) :
    (∀ k : Fin (μ + 1), cbdWeight μ k ≤ (Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ)) ∧
      cbdWeight μ ⟨μ / 2, by omega⟩ = (Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ) := by
  refine ⟨fun k => ?_, rfl⟩
  unfold cbdWeight
  exact div_le_div_of_nonneg_right (by exact_mod_cast choose_le_choose_half μ k.val) (by positivity)

/-- **Exact maximum per-coordinate probability of `CBD_μ` (`ℝ≥0∞` PMF form).** Every outcome `k`
satisfies `cbdPMF μ k ≤ Nat.choose μ (μ / 2) / 2 ^ μ`, attained at `k = μ / 2`. -/
theorem cbdPMF_max_prob_eq (μ : ℕ) :
    (∀ k : Fin (μ + 1), cbdPMF μ k ≤ (Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) ∧
      cbdPMF μ ⟨μ / 2, by omega⟩ = (Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞) := by
  refine ⟨fun k => ?_, rfl⟩
  rw [cbdPMF_apply]
  exact ENNReal.div_le_div_right (by exact_mod_cast choose_le_choose_half μ k.val) _

/-- **Kopis-768 (`μ = 8`) per-coordinate `CBD_8` peak probability:** every coefficient probability
is at most `Nat.choose 8 4 / 2 ^ 8 = 70 / 256 = 35 / 128`, attained at centered value `0`. -/
theorem cbd8_max_prob_eq :
    (∀ k : Fin 9, cbdWeight 8 k ≤ (70 / 256 : ℚ)) ∧
      cbdWeight 8 ⟨4, by omega⟩ = (70 / 256 : ℚ) ∧
      (70 / 256 : ℚ) = (35 / 128 : ℚ) := by
  have ⟨hle, heq⟩ := cbd_max_prob_eq 8
  have hch : Nat.choose 8 (8 / 2) = 70 := rfl
  have hval : (Nat.choose 8 (8 / 2) : ℚ) / (2 ^ 8 : ℚ) = (70 / 256 : ℚ) := by
    rw [hch]; norm_num
  refine ⟨fun k => (hle k).trans_eq hval, heq.trans hval, by norm_num⟩

/-- **Kopis-1024 (`μ = 6`) per-coordinate `CBD_6` peak probability:** every coefficient probability
is at most `Nat.choose 6 3 / 2 ^ 6 = 20 / 64 = 5 / 16`, attained at centered value `0`. -/
theorem cbd6_max_prob_eq :
    (∀ k : Fin 7, cbdWeight 6 k ≤ (20 / 64 : ℚ)) ∧
      cbdWeight 6 ⟨3, by omega⟩ = (20 / 64 : ℚ) ∧
      (20 / 64 : ℚ) = (5 / 16 : ℚ) := by
  have ⟨hle, heq⟩ := cbd_max_prob_eq 6
  have hch : Nat.choose 6 (6 / 2) = 20 := rfl
  have hval : (Nat.choose 6 (6 / 2) : ℚ) / (2 ^ 6 : ℚ) = (20 / 64 : ℚ) := by
    rw [hch]; norm_num
  refine ⟨fun k => (hle k).trans_eq hval, heq.trans hval, by norm_num⟩

/-! ## Product `CBD_μ` distribution and ephemeral secret min-entropy bounds -/

/-- Exact rational joint probability of an `m`-coordinate i.i.d. `CBD_μ` vector. -/
def cbdVecWeight (μ m : ℕ) (v : Fin m → Fin (μ + 1)) : ℚ :=
  ∏ i : Fin m, cbdWeight μ (v i)

/-- Every `m`-coordinate i.i.d. `CBD_μ` vector has joint probability at most
`(Nat.choose μ (μ / 2) / 2 ^ μ) ^ m`. -/
theorem cbdVecWeight_le (μ m : ℕ) (v : Fin m → Fin (μ + 1)) :
    cbdVecWeight μ m v ≤ ((Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ)) ^ m := by
  unfold cbdVecWeight
  calc ∏ i : Fin m, cbdWeight μ (v i)
      ≤ ∏ _i : Fin m, ((Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ)) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => (cbd_max_prob_eq μ).1 (v i))
        unfold cbdWeight
        positivity
    _ = ((Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ)) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Product PMF on `Fin m → Fin (μ + 1)` with `m` independent `CBD_μ` coordinates. -/
noncomputable def cbdVecPMF (μ m : ℕ) : PMF (Fin m → Fin (μ + 1)) :=
  PMF.ofFintype (fun v => ∏ i : Fin m, cbdPMF μ (v i)) <| by
    have hsum :
        ∑ v : Fin m → Fin (μ + 1), ∏ i : Fin m, cbdPMF μ (v i) =
          ∏ _i : Fin m, ∑ k : Fin (μ + 1), cbdPMF μ k :=
      (Fintype.prod_sum (fun (_ : Fin m) k => cbdPMF μ k)).symm
    rw [hsum]
    have h1 : ∑ k : Fin (μ + 1), cbdPMF μ k = 1 := by
      simpa only [tsum_fintype] using (cbdPMF μ).tsum_coe
    simp [h1]

/-- Every `m`-coordinate vector in `cbdVecPMF μ m` has probability at most
`((Nat.choose μ (μ / 2) : ℝ≥0∞) / 2 ^ μ) ^ m`. -/
theorem cbdVecPMF_le (μ m : ℕ) (v : Fin m → Fin (μ + 1)) :
    cbdVecPMF μ m v ≤ ((Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) ^ m := by
  change (∏ i : Fin m, cbdPMF μ (v i)) ≤ _
  calc ∏ i : Fin m, cbdPMF μ (v i)
      ≤ ∏ _i : Fin m, ((Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) :=
        Finset.prod_le_prod fun i _ => (cbdPMF_max_prob_eq μ).1 (v i)
    _ = ((Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) ^ m := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Map a flat coordinate tuple `Fin (P.ℓ * P.n) → Fin (P.μ + 1)` into a Kopis secret vector in
`VecR (ZMod P.q) P.n P.ℓ`. -/
def cbdFlatToSecretVec (P : XiphosParams) (v : Fin (P.ℓ * P.n) → Fin (P.μ + 1)) :
    VecR (ZMod P.q) P.n P.ℓ :=
  fun i => ⟨fun j => cbdCoeffQ P (v ⟨i.val * P.n + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    calc i.val * P.n + j.val < i.val * P.n + P.n := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * P.n := by rw [Nat.succ_mul]
      _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hi⟩)⟩

/-- Whenever `P.μ < P.q`, `cbdFlatToSecretVec P` is injective, so the pushforward PMF on
`VecR (ZMod P.q) P.n P.ℓ` has the same point probabilities as `cbdVecPMF`. -/
theorem cbdFlatToSecretVec_injective (P : XiphosParams) (hμq : P.μ < P.q) :
    Function.Injective (cbdFlatToSecretVec P) := by
  intro v₁ v₂ h
  funext idx
  have hpos : 0 < P.n := P.hn
  let i : Fin P.ℓ := ⟨idx.val / P.n, (Nat.div_lt_iff_lt_mul hpos).mpr idx.isLt⟩
  let j : Fin P.n := ⟨idx.val % P.n, Nat.mod_lt _ hpos⟩
  have hcoeff := congrArg (fun u : VecR (ZMod P.q) P.n P.ℓ => (u i).coeff j) h
  dsimp only [cbdFlatToSecretVec] at hcoeff
  have hinj := cbdCoeffQ_injective P hμq hcoeff
  have hidx : (⟨i.val * P.n + j.val, by
      have hi := i.isLt; have hj := j.isLt
      calc i.val * P.n + j.val < i.val * P.n + P.n := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * P.n := by rw [Nat.succ_mul]
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hi⟩ : Fin (P.ℓ * P.n)) = idx := by
    apply Fin.ext
    dsimp [i, j]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val P.n
  simpa only [hidx] using hinj

/-- Exact i.i.d. `CBD_μ` secret-vector distribution over `VecR (ZMod P.q) P.n P.ℓ`. -/
noncomputable def cbdSecretPMF (P : XiphosParams) : PMF (VecR (ZMod P.q) P.n P.ℓ) :=
  (cbdVecPMF P.μ (P.ℓ * P.n)).map (cbdFlatToSecretVec P)

/-- Under `P.μ < P.q`, every Kopis secret vector `s` occurs in `cbdSecretPMF P` with probability
at most `(Nat.choose P.μ (P.μ / 2) / 2 ^ P.μ) ^ (P.ℓ * P.n)`. -/
theorem cbdSecretPMF_le (P : XiphosParams) (hμq : P.μ < P.q) (s : VecR (ZMod P.q) P.n P.ℓ) :
    cbdSecretPMF P s ≤ ((Nat.choose P.μ (P.μ / 2) : ℝ≥0∞) / (2 ^ P.μ : ℝ≥0∞)) ^ (P.ℓ * P.n) := by
  unfold cbdSecretPMF
  rw [PMF.map_apply]
  by_cases hmem : ∃ v, cbdFlatToSecretVec P v = s
  · obtain ⟨v, hv⟩ := hmem
    rw [tsum_eq_single v]
    · simp only [hv, ↓reduceIte]
      exact cbdVecPMF_le P.μ (P.ℓ * P.n) v
    · intro w hw
      have hne : s ≠ cbdFlatToSecretVec P w := by
        intro heq
        exact hw (cbdFlatToSecretVec_injective P hμq (heq.symm.trans hv.symm))
      simp [hne]
  · push Not at hmem
    refine (ENNReal.tsum_eq_zero.mpr fun a => ?_).trans_le zero_le
    simp [(hmem a).symm]

/-- Generic `ℝ≥0∞` lift of a natural-number power inequality `a ^ m * c ^ k ≤ b ^ m` to
`((a : ℝ≥0∞) / (b : ℝ≥0∞)) ^ m ≤ ((c ^ k : ℕ) : ℝ≥0∞)⁻¹`. Parameterizing over `a, b, c, m, k`
avoids kernel reduction of large exponents. -/
private theorem ennreal_div_pow_le_inv_pow (a b c m k : ℕ) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ m * c ^ k ≤ b ^ m) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) ^ m ≤ ((c ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  have hb0 : ((b : ℝ≥0∞) ^ m) ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr hb.ne')
  have hbtop : ((b : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top b)
  have hck0 : ((c ^ k : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pow_pos hc).ne'
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbtop),
    ← Nat.cast_pow, ← Nat.cast_pow, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hck0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr h

/-- Base rational step for Kopis-768 min-entropy: `(70 / 256) ^ 192 ≤ (1 / 2) ^ 359`.
Split into factors of degree `≤ 180` so `norm_num` evaluates without exceeding the exponent
threshold. -/
private theorem kopis768_min_entropy_quarter_step :
    (70 / 256 : ℚ) ^ 192 ≤ (1 / 2 : ℚ) ^ 359 := by
  have hl : (70 / 256 : ℚ) ^ 192 = (70 / 256 : ℚ) ^ 96 * (70 / 256 : ℚ) ^ 96 := by
    rw [← pow_add]
  have hr : (1 / 2 : ℚ) ^ 359 = (1 / 2 : ℚ) ^ 180 * (1 / 2 : ℚ) ^ 179 := by
    rw [← pow_add]
  rw [hl, hr]
  norm_num

/-- **Kopis-768 ephemeral secret min-entropy lower bound (`> 1436` bits).** Across all `768 = 3 * 256`
independent `CBD_8` coordinates, `(70 / 256) ^ 768 ≤ (1 / 2) ^ 1436`, and every secret vector `s`
occurs in `cbdSecretPMF xiphos768Params` with probability at most `(2 ^ 1436)⁻¹`. -/
theorem kopis768_ephemeral_min_entropy_error_bound :
    ((70 / 256 : ℚ) ^ 768 ≤ (1 / 2 : ℚ) ^ 1436) ∧
      (∀ v : Fin 768 → Fin 9, cbdVecWeight 8 768 v ≤ (1 / 2 : ℚ) ^ 1436) ∧
      (∀ s : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ,
        cbdSecretPMF xiphos768Params s ≤ ((2 ^ 1436 : ℕ) : ℝ≥0∞)⁻¹) := by
  -- Raise `(70 / 256)^192 ≤ (1 / 2)^359` to the 4th power (`192 * 4 = 768`, `359 * 4 = 1436`).
  have hq : (70 / 256 : ℚ) ^ 768 ≤ (1 / 2 : ℚ) ^ 1436 := by
    have h4 := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (70 / 256 : ℚ) ^ 192)
      kopis768_min_entropy_quarter_step 4
    simpa only [← pow_mul] using h4
  have hch_nat : Nat.choose 8 (8 / 2) = 70 := rfl
  have hvec : ∀ v : Fin 768 → Fin 9, cbdVecWeight 8 768 v ≤ (1 / 2 : ℚ) ^ 1436 := fun v => by
    have h1 := cbdVecWeight_le 8 768 v
    have hpeak : (Nat.choose 8 (8 / 2) : ℚ) / (2 ^ 8 : ℚ) = (70 / 256 : ℚ) := by
      rw [hch_nat]; norm_num
    rw [hpeak] at h1
    exact h1.trans hq
  -- Integer power inequality `70^768 * 2^1436 ≤ 256^768` lifts cleanly into `ℝ≥0∞`.
  have hnat : 70 ^ 768 * 2 ^ 1436 ≤ 256 ^ 768 := by
    have hq' : ((70 ^ 768 : ℕ) : ℚ) / ((256 ^ 768 : ℕ) : ℚ) ≤ 1 / ((2 ^ 1436 : ℕ) : ℚ) := by
      simpa only [div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using hq
    have hmul : ((70 ^ 768 : ℕ) : ℚ) * ((2 ^ 1436 : ℕ) : ℚ) ≤ ((256 ^ 768 : ℕ) : ℚ) := by
      have h1 := (div_le_div_iff₀ (by positivity : (0 : ℚ) < ((256 ^ 768 : ℕ) : ℚ))
        (by positivity : (0 : ℚ) < ((2 ^ 1436 : ℕ) : ℚ))).mp hq'
      simpa only [one_mul] using h1
    rw [← Nat.cast_mul] at hmul
    exact Nat.cast_le.mp hmul
  have henn : ((Nat.choose 8 (8 / 2) : ℝ≥0∞) / (2 ^ 8 : ℝ≥0∞)) ^ 768 ≤
      ((2 ^ 1436 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hch : (Nat.choose 8 (8 / 2) : ℝ≥0∞) = ((70 : ℕ) : ℝ≥0∞) := by rw [hch_nat]
    have h256 : (2 ^ 8 : ℝ≥0∞) = ((256 : ℕ) : ℝ≥0∞) := by norm_num
    rw [hch, h256]
    exact ennreal_div_pow_le_inv_pow 70 256 2 768 1436 (by omega) (by omega) hnat
  refine ⟨hq, hvec, fun s => ?_⟩
  have hμq : xiphos768Params.μ < xiphos768Params.q := by decide
  exact (cbdSecretPMF_le xiphos768Params hμq s).trans henn

/-- Base rational step for Kopis-1024 min-entropy: `(20 / 64) ^ 512 ≤ (1 / 2) ^ 859`.
Split into factors of degree `≤ 215` so `norm_num` evaluates without exceeding the exponent
threshold. -/
private theorem kopis1024_min_entropy_half_step :
    (20 / 64 : ℚ) ^ 512 ≤ (1 / 2 : ℚ) ^ 859 := by
  have hl : (20 / 64 : ℚ) ^ 512 =
      (20 / 64 : ℚ) ^ 128 * (20 / 64 : ℚ) ^ 128 *
      (20 / 64 : ℚ) ^ 128 * (20 / 64 : ℚ) ^ 128 := by
    simp only [← pow_add]
  have hr : (1 / 2 : ℚ) ^ 859 =
      (1 / 2 : ℚ) ^ 215 * (1 / 2 : ℚ) ^ 215 *
      (1 / 2 : ℚ) ^ 215 * (1 / 2 : ℚ) ^ 214 := by
    simp only [← pow_add]
  rw [hl, hr]
  norm_num

/-- **Kopis-1024 ephemeral secret min-entropy lower bound (`> 1718` bits).** Across all
`1024 = 4 * 256` independent `CBD_6` coordinates, `(20 / 64) ^ 1024 ≤ (1 / 2) ^ 1718`, and every
secret vector `s` occurs in `cbdSecretPMF xiphos1024Params` with probability at most
`(2 ^ 1718)⁻¹`. -/
theorem kopis1024_ephemeral_min_entropy_error_bound :
    ((20 / 64 : ℚ) ^ 1024 ≤ (1 / 2 : ℚ) ^ 1718) ∧
      (∀ v : Fin 1024 → Fin 7, cbdVecWeight 6 1024 v ≤ (1 / 2 : ℚ) ^ 1718) ∧
      (∀ s : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ,
        cbdSecretPMF xiphos1024Params s ≤ ((2 ^ 1718 : ℕ) : ℝ≥0∞)⁻¹) := by
  -- Square `(20 / 64)^512 ≤ (1 / 2)^859` (`512 * 2 = 1024`, `859 * 2 = 1718`).
  have hq : (20 / 64 : ℚ) ^ 1024 ≤ (1 / 2 : ℚ) ^ 1718 := by
    have h2 := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (20 / 64 : ℚ) ^ 512)
      kopis1024_min_entropy_half_step 2
    simpa only [← pow_mul] using h2
  have hch_nat : Nat.choose 6 (6 / 2) = 20 := rfl
  have hvec : ∀ v : Fin 1024 → Fin 7, cbdVecWeight 6 1024 v ≤ (1 / 2 : ℚ) ^ 1718 := fun v => by
    have h1 := cbdVecWeight_le 6 1024 v
    have hpeak : (Nat.choose 6 (6 / 2) : ℚ) / (2 ^ 6 : ℚ) = (20 / 64 : ℚ) := by
      rw [hch_nat]; norm_num
    rw [hpeak] at h1
    exact h1.trans hq
  have hnat : 20 ^ 1024 * 2 ^ 1718 ≤ 64 ^ 1024 := by
    have hq' : ((20 ^ 1024 : ℕ) : ℚ) / ((64 ^ 1024 : ℕ) : ℚ) ≤ 1 / ((2 ^ 1718 : ℕ) : ℚ) := by
      simpa only [div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using hq
    have hmul : ((20 ^ 1024 : ℕ) : ℚ) * ((2 ^ 1718 : ℕ) : ℚ) ≤ ((64 ^ 1024 : ℕ) : ℚ) := by
      have h1 := (div_le_div_iff₀ (by positivity : (0 : ℚ) < ((64 ^ 1024 : ℕ) : ℚ))
        (by positivity : (0 : ℚ) < ((2 ^ 1718 : ℕ) : ℚ))).mp hq'
      simpa only [one_mul] using h1
    rw [← Nat.cast_mul] at hmul
    exact Nat.cast_le.mp hmul
  have henn : ((Nat.choose 6 (6 / 2) : ℝ≥0∞) / (2 ^ 6 : ℝ≥0∞)) ^ 1024 ≤
      ((2 ^ 1718 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hch : (Nat.choose 6 (6 / 2) : ℝ≥0∞) = ((20 : ℕ) : ℝ≥0∞) := by rw [hch_nat]
    have h64 : (2 ^ 6 : ℝ≥0∞) = ((64 : ℕ) : ℝ≥0∞) := by norm_num
    rw [hch, h64]
    exact ennreal_div_pow_le_inv_pow 20 64 2 1024 1718 (by omega) (by omega) hnat
  refine ⟨hq, hvec, fun s => ?_⟩
  have hμq : xiphos1024Params.μ < xiphos1024Params.q := by decide
  exact (cbdSecretPMF_le xiphos1024Params hμq s).trans henn

/-! ## Ciphertext `γ`-spreadness and LWR-to-spread reduction -/

/-- A ciphertext distribution `ctDist : PMF Ct` is `γ`-spread if every target ciphertext occurs
with probability at most `2 ^ (-γ)` (over `ℝ≥0∞`). -/
def IsGammaSpread {Ct : Type*} (ctDist : PMF Ct) (γ : ℕ) : Prop :=
  ∀ c : Ct, ctDist c ≤ ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹

/-- A PKE encryption algorithm `enc : Pk → Msg → Rand → Ct` under randomness distribution
`randDist : PMF Rand` is `γ`-spread if for every `(pk, m)` the induced ciphertext distribution is
`γ`-spread. -/
def IsPkeGammaSpread {Pk Msg Rand Ct : Type*}
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) (γ : ℕ) : Prop :=
  ∀ pk m, IsGammaSpread (randDist.map (enc pk m)) γ

/-- Monotonicity of `IsGammaSpread`: a `γ₂`-spread distribution is also `γ₁`-spread for every
`γ₁ ≤ γ₂`. -/
theorem IsGammaSpread.mono {Ct : Type*} {ctDist : PMF Ct} {γ₁ γ₂ : ℕ}
    (h : IsGammaSpread ctDist γ₂) (hle : γ₁ ≤ γ₂) : IsGammaSpread ctDist γ₁ := by
  intro c
  refine (h c).trans ?_
  rw [ENNReal.inv_le_inv]
  exact_mod_cast Nat.pow_le_pow_right (by omega) hle

/-- Real-valued consequence of `IsGammaSpread`: every point probability `ENNReal.toReal (ctDist c)`
is at most `(2 ^ γ : ℝ)⁻¹`. -/
theorem IsGammaSpread.toReal_le {Ct : Type*} {ctDist : PMF Ct} {γ : ℕ}
    (h : IsGammaSpread ctDist γ) (c : Ct) :
    (ctDist c).toReal ≤ (2 ^ γ : ℝ)⁻¹ := by
  have hne : ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.two_pow_pos γ).ne')
  have h1 := ENNReal.toReal_mono hne (h c)
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat] at h1
  exact h1

/-- Uniform distribution on any finite nonempty type of cardinality `≥ 2 ^ γ` is `γ`-spread. -/
theorem uniform_isGammaSpread_of_card_ge {Ct : Type*} [Fintype Ct] [Nonempty Ct] {γ : ℕ}
    (hcard : 2 ^ γ ≤ Fintype.card Ct) : IsGammaSpread (uniform Ct) γ := by
  intro c
  rw [uniform_apply, ENNReal.inv_le_inv]
  exact_mod_cast hcard

/-- Uniform Kopis compressed ciphertext vectors `U(R_p^ℓ)` are `(logP * n * ℓ)`-spread. -/
theorem kopis_uniform_vec_isGammaSpread (P : XiphosParams) :
    IsGammaSpread (uniform (VecR (ZMod P.p) P.n P.ℓ)) (P.logP * P.n * P.ℓ) :=
  uniform_isGammaSpread_of_card_ge (le_of_eq (card_vecRP P).symm)

/-- Uniform full Kopis ciphertexts `U(R_p^ℓ × R_T)` are `(logP * n * ℓ + logT * n)`-spread. -/
theorem kopis_uniform_ct_isGammaSpread (P : XiphosParams) :
    IsGammaSpread (uniform (PkeCiphertext P)) (P.logP * P.n * P.ℓ + P.logT * P.n) :=
  uniform_isGammaSpread_of_card_ge (le_of_eq (card_pkeCiphertext P).symm)

/-- **Uniform Kopis-768 ciphertext collision floor (`2 ^ (-7680)` on `b'`, `2 ^ (-8704)` on full
`ct`).** Bridges to the QROM spread parameters (`γ = 256, 320, 360 ≤ 7680`). -/
theorem kopis768_uniform_spread_error_bound :
    IsGammaSpread (uniform (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ))
        7680 ∧
      IsGammaSpread (uniform (PkeCiphertext xiphos768Params)) 8704 :=
  ⟨kopis_uniform_vec_isGammaSpread xiphos768Params,
    kopis_uniform_ct_isGammaSpread xiphos768Params⟩

/-- **Uniform Kopis-1024 ciphertext collision floor (`2 ^ (-10240)` on `b'`, `2 ^ (-11776)` on full
`ct`).** Bridges to the QROM spread parameters (`γ = 256, 320, 360 ≤ 10240`). -/
theorem kopis1024_uniform_spread_error_bound :
    IsGammaSpread
        (uniform (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)) 10240 ∧
      IsGammaSpread (uniform (PkeCiphertext xiphos1024Params)) 11776 :=
  ⟨kopis_uniform_vec_isGammaSpread xiphos1024Params,
    kopis_uniform_ct_isGammaSpread xiphos1024Params⟩

/-- Single-secret (`1`-block) Decision-MLWR configuration for Kopis encryption's compressed vector
component `A ↦ CompressToR10(A * s')`. -/
def kopisEncVecMlwrConfig (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MLWRConfig (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) where
  secretDist := secretDist
  roundProd := fun A s' => compressToR10 P (matVecMul A s')

/-- Computable fixed-target decision core for the LWR-to-spread reduction: returns `true` iff the
single sample vector in a `1`-block MLWR instance equals `targetB`. -/
def kopisSpreadDistinguisherCore (P : XiphosParams) (targetB : VecR (ZMod P.p) P.n P.ℓ)
    (inst : MLWRInstance (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1) : Bool :=
  decide (inst.2 0 = targetB)

/-- `1`-block MLWR distinguisher testing whether the challenge vector equals `targetB`. -/
noncomputable def kopisSpreadDistinguisher (P : XiphosParams)
    (targetB : VecR (ZMod P.p) P.n P.ℓ) :
    MLWRDistinguisher (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1 where
  run := fun inst => PMF.pure (kopisSpreadDistinguisherCore P targetB inst)

/-- Distribution of a Kopis PKE ciphertext under a fresh uniform matrix `A ← U(R_q^{ℓ×ℓ})` and
ephemeral secret `s' ← secretDist`, for fixed public vector `vecB` and message `m`. -/
noncomputable def kopisRandMatCtDist (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) : PMF (PkeCiphertext P) :=
  secretDist.bind fun s' =>
    (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
      pkeEncryptFromNonce P ⟨A, vecB⟩ m s'

/-- **LWR-to-spread reduction for Kopis PKE.** Averaged over a uniform matrix `A` (matching
`GenMat(ρ_d)` in the random-oracle model) and ephemeral secret `s' ← secretDist`, the probability
that `pkeEncryptFromNonce` hits any target ciphertext `c` is bounded by the uniform compressed-vector
collision probability `2 ^ (-(logP * n * ℓ))` plus the `1`-block Decision-MLWR advantage of
`kopisSpreadDistinguisher P c.vecBPrime`. -/
theorem kopis_gamma_spread_of_mlwr_error_bound (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) (c : PkeCiphertext P) :
    kopisRandMatCtDist P secretDist vecB m c ≤
      ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
          (kopisSpreadDistinguisher P c.vecBPrime) := by
  -- Hitting `c = (b*, cm*)` implies hitting its first component `b* = compressToR10(A * s')`.
  have hproj :
      kopisRandMatCtDist P secretDist vecB m c ≤
        ((mlwrRealDist (kopisEncVecMlwrConfig P secretDist) 1).bind
          (kopisSpreadDistinguisher P c.vecBPrime).run) true := by
    have hreal :
        ((mlwrRealDist (kopisEncVecMlwrConfig P secretDist) 1).bind
          (kopisSpreadDistinguisher P c.vecBPrime).run) true =
        (secretDist.bind fun s' =>
          (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
            decide (compressToR10 P (matVecMul A s') = c.vecBPrime)) true := by
      simp only [mlwrRealDist, kopisEncVecMlwrConfig, kopisSpreadDistinguisher,
        kopisSpreadDistinguisherCore, PMF.bind_bind, PMF.bind_map]
      refine congrArg (fun μ => μ true) (congrArg (secretDist.bind ·) (funext fun s' => ?_))
      rw [← uniform_fin1_eval0 (α := MatR (ZMod P.q) P.n P.ℓ), PMF.map_comp]
      rfl
    rw [hreal]
    unfold kopisRandMatCtDist
    rw [PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun s' => ?_
    gcongr
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun A => ?_
    by_cases hct : c = pkeEncryptFromNonce P ⟨A, vecB⟩ m s'
    · have hb : compressToR10 P (matVecMul A s') = c.vecBPrime := by
        rw [hct]; rfl
      simp [hct, hb]
    · simp [hct]
  -- Apply the 1-block Decision-MLWR hop to replace `compressToR10(A * s')` with uniform.
  have hmlwr :
      ((mlwrRealDist (kopisEncVecMlwrConfig P secretDist) 1).bind
        (kopisSpreadDistinguisher P c.vecBPrime).run) true ≤
      ((mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1).bind
        (kopisSpreadDistinguisher P c.vecBPrime).run) true +
      mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
        (kopisSpreadDistinguisher P c.vecBPrime) :=
    mlwr_oneshot_replace_keys_prob_le (kopisEncVecMlwrConfig P secretDist) 1
      (kopisSpreadDistinguisher P c.vecBPrime)
  -- Evaluate the uniform collision probability `|VecR_p|⁻¹ = 2 ^ (-(logP * n * ℓ))`.
  have hunif :
      ((mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1).bind
        (kopisSpreadDistinguisher P c.vecBPrime).run) true =
      ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
    have hrew :
        (mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1).bind
          (kopisSpreadDistinguisher P c.vecBPrime).run =
        (uniform (VecR (ZMod P.p) P.n P.ℓ)).map fun b => decide (b = c.vecBPrime) := by
      unfold mlwrUniformDist kopisSpreadDistinguisher kopisSpreadDistinguisherCore
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      have hconst :
          ((uniform (Fin 1 → MatR (ZMod P.q) P.n P.ℓ)).bind fun _ =>
            (uniform (Fin 1 → VecR (ZMod P.p) P.n P.ℓ)).bind fun u =>
              PMF.pure (decide (u 0 = c.vecBPrime))) =
          ((uniform (Fin 1 → VecR (ZMod P.p) P.n P.ℓ)).bind fun u =>
            PMF.pure (decide (u 0 = c.vecBPrime))) := by
        ext b
        rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul]
      rw [hconst, ← uniform_fin1_eval0 (α := VecR (ZMod P.p) P.n P.ℓ), PMF.map_comp]
      rfl
    rw [hrew, uniform_eq_apply, card_vecRP]
  exact hproj.trans (hmlwr.trans (by rw [hunif]))

/-- **Kopis-768 LWR-to-spread bound (deployed literal `2 ^ (-7680)`).** Specialization of
`kopis_gamma_spread_of_mlwr_error_bound` to `xiphos768Params` and `cbdSecretPMF xiphos768Params`. -/
theorem kopis768_gamma_spread_of_mlwr_error_bound
    (vecB : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params) (c : PkeCiphertext xiphos768Params) :
    kopisRandMatCtDist xiphos768Params (cbdSecretPMF xiphos768Params) vecB m c ≤
      ((2 ^ 7680 : ℕ) : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (kopisEncVecMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) 1
          (kopisSpreadDistinguisher xiphos768Params c.vecBPrime) := by
  have hexp : xiphos768Params.logP * xiphos768Params.n * xiphos768Params.ℓ = 7680 := rfl
  simpa only [hexp] using
    kopis_gamma_spread_of_mlwr_error_bound xiphos768Params (cbdSecretPMF xiphos768Params) vecB m c

/-- **Kopis-1024 LWR-to-spread bound (deployed literal `2 ^ (-10240)`).** Specialization of
`kopis_gamma_spread_of_mlwr_error_bound` to `xiphos1024Params` and `cbdSecretPMF xiphos1024Params`. -/
theorem kopis1024_gamma_spread_of_mlwr_error_bound
    (vecB : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params) (c : PkeCiphertext xiphos1024Params) :
    kopisRandMatCtDist xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m c ≤
      ((2 ^ 10240 : ℕ) : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (kopisEncVecMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) 1
          (kopisSpreadDistinguisher xiphos1024Params c.vecBPrime) := by
  have hexp : xiphos1024Params.logP * xiphos1024Params.n * xiphos1024Params.ℓ = 10240 := rfl
  simpa only [hexp] using
    kopis_gamma_spread_of_mlwr_error_bound xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m c

/-- Bridge corollary: if the `1`-block MLWR advantage is at most `((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹`
and `γ + 1 ≤ P.logP * P.n * P.ℓ`, then `kopisRandMatCtDist` is `γ`-spread. -/
theorem kopis_isGammaSpread_of_mlwr_bound (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) (γ : ℕ)
    (hγ : γ + 1 ≤ P.logP * P.n * P.ℓ)
    (hmlwr : ∀ c : PkeCiphertext P,
      mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
        (kopisSpreadDistinguisher P c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCtDist P secretDist vecB m) γ := by
  intro c
  have h1 := kopis_gamma_spread_of_mlwr_error_bound P secretDist vecB m c
  have h2 : ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_le_inv]
    exact_mod_cast Nat.pow_le_pow_right (by omega) hγ
  have hsum : ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹ =
      ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
    have hpow : ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞) = 2 * ((2 ^ γ : ℕ) : ℝ≥0∞) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      push_cast
      rfl
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  calc kopisRandMatCtDist P secretDist vecB m c
      ≤ ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ +
          mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
            (kopisSpreadDistinguisher P c.vecBPrime) := h1
    _ ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹ :=
        add_le_add h2 (hmlwr c)
    _ = ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := hsum

end Xiphos.Kopis
