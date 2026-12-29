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

Formalizes `CBD_μ` peak probabilities and ephemeral secret min-entropy bounds (`> 1436` / `> 1718`
bits), ciphertext `γ`-spreadness (`IsGammaSpread`, `IsPkeGammaSpread`), uniform spread floors, and
the LWR-to-spread reduction (`kopis_gamma_spread_of_mlwr_error_bound`).
-/

namespace Xiphos.Kopis

open Finset Xiphos.Oracle Xiphos.Security
open scoped BigOperators ENNReal

/-! ## Finite-type instances and cardinalities -/

/-- Equivalence between `Poly R n` and `Fin n → R`. -/
def Poly.equivFun {R : Type*} {n : ℕ} : Poly R n ≃ (Fin n → R) :=
  ⟨Poly.coeff, Poly.mk, fun _ => rfl, fun _ => rfl⟩
/-- `Fintype` instance on `Poly R n` transferred from `Fin n → R`. -/
instance Poly.instFintype {R : Type*} {n : ℕ} [Fintype R] : Fintype (Poly R n) :=
  Fintype.ofEquiv (Fin n → R) Poly.equivFun.symm
/-- `Nonempty` instance on `Poly R n` whenever `R` is nonempty. -/
instance Poly.instNonempty {R : Type*} {n : ℕ} [Nonempty R] : Nonempty (Poly R n) :=
  ⟨⟨fun _ => Classical.arbitrary R⟩⟩
/-- Computable `DecidableEq` instance on `Poly R n`. -/
instance Poly.instDecidableEq {R : Type*} {n : ℕ} [DecidableEq R] : DecidableEq (Poly R n) :=
  fun f g => decidable_of_iff (∀ i : Fin n, f.coeff i = g.coeff i)
    ⟨fun h => Poly.ext (funext h), fun h i => congrArg (fun p => p.coeff i) h⟩

/-- Equivalence between `PkeCiphertext P` and `VecR (ZMod P.p) P.n P.ℓ × PolyT P`. -/
def PkeCiphertext.equivProd (P : XiphosParams) :
    PkeCiphertext P ≃ (VecR (ZMod P.p) P.n P.ℓ × PolyT P) :=
  ⟨fun ct => (ct.vecBPrime, ct.cm), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
/-- `Fintype` instance on `PkeCiphertext P`. -/
instance PkeCiphertext.instFintype (P : XiphosParams) : Fintype (PkeCiphertext P) :=
  Fintype.ofEquiv _ (PkeCiphertext.equivProd P).symm
/-- `Nonempty` instance on `PkeCiphertext P`. -/
instance PkeCiphertext.instNonempty (P : XiphosParams) : Nonempty (PkeCiphertext P) := ⟨⟨fun _ => 0, 0⟩⟩
/-- Computable `DecidableEq` instance on `PkeCiphertext P`. -/
instance PkeCiphertext.instDecidableEq (P : XiphosParams) : DecidableEq (PkeCiphertext P) :=
  fun c₁ c₂ => decidable_of_iff (c₁.vecBPrime = c₂.vecBPrime ∧ c₁.cm = c₂.cm)
    ⟨fun ⟨_, _⟩ => by cases c₁; cases c₂; simp_all, fun h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- Cardinality of `Poly R n` is `|R| ^ n`. -/
theorem card_poly {R : Type*} {n : ℕ} [Fintype R] : Fintype.card (Poly R n) = Fintype.card R ^ n := by
  rw [Fintype.card_congr Poly.equivFun, Fintype.card_fun, Fintype.card_fin]
/-- Cardinality of `PolyP P` is `2 ^ (logP * n)`. -/
theorem card_polyP (P : XiphosParams) : Fintype.card (PolyP P) = 2 ^ (P.logP * P.n) := by
  rw [card_poly, ZMod.card, XiphosParams.p, ← Nat.pow_mul]
/-- Cardinality of `PolyT P` is `2 ^ (logT * n)`. -/
theorem card_polyT (P : XiphosParams) : Fintype.card (PolyT P) = 2 ^ (P.logT * P.n) := by
  rw [card_poly, ZMod.card, XiphosParams.T, ← Nat.pow_mul]
/-- Cardinality of `Poly2 P` is `2 ^ n`. -/
theorem card_poly2 (P : XiphosParams) : Fintype.card (Poly2 P) = 2 ^ P.n := by rw [card_poly, ZMod.card]
/-- Cardinality of `VecR (ZMod P.p) P.n P.ℓ` is `2 ^ (logP * n * ℓ)`. -/
theorem card_vecRP (P : XiphosParams) : Fintype.card (VecR (ZMod P.p) P.n P.ℓ) = 2 ^ (P.logP * P.n * P.ℓ) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_polyP, ← Nat.pow_mul]
/-- Cardinality of `PkeCiphertext P` is `2 ^ (logP * n * ℓ + logT * n)`. -/
theorem card_pkeCiphertext (P : XiphosParams) :
    Fintype.card (PkeCiphertext P) = 2 ^ (P.logP * P.n * P.ℓ + P.logT * P.n) := by
  rw [Fintype.card_congr (PkeCiphertext.equivProd P), Fintype.card_prod, card_vecRP, card_polyT, ← Nat.pow_add]

/-- Bridge equation: Kopis-768 `R_p^3` has cardinality `2 ^ 7680`. -/
theorem kopis768_card_vecRP :
    Fintype.card (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) = 2 ^ 7680 := by
  rw [card_vecRP]; congr 1
/-- Bridge equation: Kopis-1024 `R_p^4` has cardinality `2 ^ 10240`. -/
theorem kopis1024_card_vecRP :
    Fintype.card (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) = 2 ^ 10240 := by
  rw [card_vecRP]; congr 1
/-- Bridge equation: Kopis-768 `PkeCiphertext` has cardinality `2 ^ 8704`. -/
theorem kopis768_card_pkeCiphertext : Fintype.card (PkeCiphertext xiphos768Params) = 2 ^ 8704 := by
  rw [card_pkeCiphertext]; congr 1
/-- Bridge equation: Kopis-1024 `PkeCiphertext` has cardinality `2 ^ 11776`. -/
theorem kopis1024_card_pkeCiphertext : Fintype.card (PkeCiphertext xiphos1024Params) = 2 ^ 11776 := by
  rw [card_pkeCiphertext]; congr 1

/-! ## Centered Binomial Distribution (`CBD_μ`) -/

/-- Exact rational point probability `Nat.choose μ k / 2 ^ μ` of `CBD_μ`. -/
def cbdWeight (μ : ℕ) (k : Fin (μ + 1)) : ℚ := (Nat.choose μ k.val : ℚ) / (2 ^ μ : ℚ)
/-- Centered integer value `k - μ / 2` for `CBD_μ`. -/
def cbdVal (μ : ℕ) (k : Fin (μ + 1)) : ℤ := (k.val : ℤ) - ((μ / 2 : ℕ) : ℤ)
/-- `cbdVal μ` is injective on `Fin (μ + 1)`. -/
theorem cbdVal_injective (μ : ℕ) : Function.Injective (cbdVal μ) := fun _ _ h => by
  unfold cbdVal at h; exact Fin.ext (by omega)
/-- Lift a `CBD` outcome into `ZMod P.q` via its centered integer value. -/
def cbdCoeffQ (P : XiphosParams) (k : Fin (P.μ + 1)) : ZMod P.q := (cbdVal P.μ k : ZMod P.q)

/-- Whenever `P.μ < P.q`, `cbdCoeffQ P` is injective on `Fin (P.μ + 1)`. -/
theorem cbdCoeffQ_injective (P : XiphosParams) (hμq : P.μ < P.q) : Function.Injective (cbdCoeffQ P) := by
  intro a b h; unfold cbdCoeffQ cbdVal at h
  have hdvd : (P.q : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.q).mp (by
      rw [show (a.val : ℤ) - (b.val : ℤ) =
        ((a.val : ℤ) - ((P.μ / 2 : ℕ) : ℤ)) - ((b.val : ℤ) - ((P.μ / 2 : ℕ) : ℤ)) by omega,
        Int.cast_sub, h, sub_self])
  obtain ⟨t, ht⟩ := hdvd
  have ha := a.isLt; have hb := b.isLt
  have ht0 : t = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  exact Fin.ext (by rw [ht0, mul_zero] at ht; omega)

/-- Sum of `Nat.choose μ k` over `k : Fin (μ + 1)` equals `2 ^ μ`. -/
theorem sum_fin_choose (μ : ℕ) : ∑ k : Fin (μ + 1), Nat.choose μ k.val = 2 ^ μ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose μ k) (μ + 1)]; exact Nat.sum_range_choose μ
/-- Sum of `cbdWeight μ k` over `k : Fin (μ + 1)` equals `1`. -/
theorem sum_cbdWeight (μ : ℕ) : ∑ k : Fin (μ + 1), cbdWeight μ k = 1 := by
  unfold cbdWeight; rw [← Finset.sum_div, ← Nat.cast_sum, sum_fin_choose]; push_cast
  exact div_self (by positivity)

/-- Probability mass function of `CBD_μ` over `Fin (μ + 1)`. -/
noncomputable def cbdPMF (μ : ℕ) : PMF (Fin (μ + 1)) :=
  PMF.ofFintype (fun k : Fin (μ + 1) => (Nat.choose μ k.val : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) <| by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Nat.cast_sum, sum_fin_choose]; push_cast
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (Nat.two_pow_pos μ).ne')
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Pointwise evaluation of `cbdPMF μ`. -/
theorem cbdPMF_apply (μ : ℕ) (k : Fin (μ + 1)) :
    cbdPMF μ k = (Nat.choose μ k.val : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞) := rfl
/-- Binomial coefficients are maximized at the central index `μ / 2`. -/
theorem choose_le_choose_half (μ k : ℕ) : Nat.choose μ k ≤ Nat.choose μ (μ / 2) :=
  Nat.choose_le_middle k μ
/-- **Exact maximum per-coordinate probability of `CBD_μ` (rational form).** -/
theorem cbd_max_prob_eq (μ : ℕ) :
    (∀ k : Fin (μ + 1), cbdWeight μ k ≤ (Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ)) ∧
      cbdWeight μ ⟨μ / 2, by omega⟩ = (Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ) :=
  ⟨fun k => div_le_div_of_nonneg_right (by exact_mod_cast choose_le_choose_half μ k.val)
    (by positivity), rfl⟩
/-- **Exact maximum per-coordinate probability of `CBD_μ` (`ℝ≥0∞` PMF form).** -/
theorem cbdPMF_max_prob_eq (μ : ℕ) :
    (∀ k : Fin (μ + 1), cbdPMF μ k ≤ (Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) ∧
      cbdPMF μ ⟨μ / 2, by omega⟩ = (Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞) :=
  ⟨fun k => ENNReal.div_le_div_right (by exact_mod_cast choose_le_choose_half μ k.val) _, rfl⟩

/-- **Kopis-768 `CBD_8` peak probability:** `70 / 256 = 35 / 128`. -/
theorem cbd8_max_prob_eq :
    (∀ k : Fin 9, cbdWeight 8 k ≤ (70 / 256 : ℚ)) ∧
      cbdWeight 8 ⟨4, by omega⟩ = (70 / 256 : ℚ) ∧ (70 / 256 : ℚ) = (35 / 128 : ℚ) := by
  have ⟨hle, heq⟩ := cbd_max_prob_eq 8
  have hval : (Nat.choose 8 (8 / 2) : ℚ) / (2 ^ 8 : ℚ) = (70 / 256 : ℚ) := by
    rw [show Nat.choose 8 (8 / 2) = 70 from rfl]; norm_num
  exact ⟨fun k => (hle k).trans_eq hval, heq.trans hval, by norm_num⟩

/-- **Kopis-1024 `CBD_6` peak probability:** `20 / 64 = 5 / 16`. -/
theorem cbd6_max_prob_eq :
    (∀ k : Fin 7, cbdWeight 6 k ≤ (20 / 64 : ℚ)) ∧
      cbdWeight 6 ⟨3, by omega⟩ = (20 / 64 : ℚ) ∧ (20 / 64 : ℚ) = (5 / 16 : ℚ) := by
  have ⟨hle, heq⟩ := cbd_max_prob_eq 6
  have hval : (Nat.choose 6 (6 / 2) : ℚ) / (2 ^ 6 : ℚ) = (20 / 64 : ℚ) := by
    rw [show Nat.choose 6 (6 / 2) = 20 from rfl]; norm_num
  exact ⟨fun k => (hle k).trans_eq hval, heq.trans hval, by norm_num⟩

/-! ## Product `CBD_μ` distribution and ephemeral secret min-entropy bounds -/

/-- Exact rational joint probability of `m` independent `CBD_μ` coordinates. -/
def cbdVecWeight (μ m : ℕ) (v : Fin m → Fin (μ + 1)) : ℚ := ∏ i : Fin m, cbdWeight μ (v i)
/-- Every `m`-coordinate `CBD_μ` vector has weight at most `(choose μ (μ / 2) / 2 ^ μ) ^ m`. -/
theorem cbdVecWeight_le (μ m : ℕ) (v : Fin m → Fin (μ + 1)) :
    cbdVecWeight μ m v ≤ ((Nat.choose μ (μ / 2) : ℚ) / (2 ^ μ : ℚ)) ^ m :=
  (Finset.prod_le_prod₀ (fun _ _ => by unfold cbdWeight; positivity)
    fun i _ => (cbd_max_prob_eq μ).1 (v i)).trans_eq (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])

/-- Product PMF on `Fin m → Fin (μ + 1)` with `m` independent `CBD_μ` coordinates. -/
noncomputable def cbdVecPMF (μ m : ℕ) : PMF (Fin m → Fin (μ + 1)) :=
  PMF.ofFintype (fun v => ∏ i : Fin m, cbdPMF μ (v i)) <| by
    rw [(Fintype.prod_sum (fun (_ : Fin m) k => cbdPMF μ k)).symm]
    simp [show ∑ k : Fin (μ + 1), cbdPMF μ k = 1 by simpa only [tsum_fintype] using (cbdPMF μ).tsum_coe]

/-- Every `m`-coordinate vector in `cbdVecPMF μ m` has mass at most `(choose μ (μ / 2) / 2 ^ μ) ^ m`. -/
theorem cbdVecPMF_le (μ m : ℕ) (v : Fin m → Fin (μ + 1)) :
    cbdVecPMF μ m v ≤ ((Nat.choose μ (μ / 2) : ℝ≥0∞) / (2 ^ μ : ℝ≥0∞)) ^ m :=
  (Finset.prod_le_prod (s := Finset.univ) fun i _ => (cbdPMF_max_prob_eq μ).1 (v i)).trans_eq (by simp)

/-- Embed a flat `Fin (P.ℓ * P.n)` tuple of `CBD` outcomes into `VecR (ZMod P.q) P.n P.ℓ`. -/
def cbdFlatToSecretVec (P : XiphosParams) (v : Fin (P.ℓ * P.n) → Fin (P.μ + 1)) :
    VecR (ZMod P.q) P.n P.ℓ :=
  fun i => ⟨fun j => cbdCoeffQ P (v ⟨i.val * P.n + j.val, by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * P.n + j.val < (i.val + 1) * P.n := by rw [Nat.succ_mul]; omega
      _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hi⟩)⟩

/-- Whenever `P.μ < P.q`, `cbdFlatToSecretVec P` is injective. -/
theorem cbdFlatToSecretVec_injective (P : XiphosParams) (hμq : P.μ < P.q) :
    Function.Injective (cbdFlatToSecretVec P) := by
  intro v₁ v₂ h; funext idx
  let i : Fin P.ℓ := ⟨idx.val / P.n, (Nat.div_lt_iff_lt_mul P.hn).mpr idx.isLt⟩
  let j : Fin P.n := ⟨idx.val % P.n, Nat.mod_lt _ P.hn⟩
  have hcoeff := cbdCoeffQ_injective P hμq
    (congrArg (fun u : VecR (ZMod P.q) P.n P.ℓ => (u i).coeff j) h)
  have hidx : (⟨i.val * P.n + j.val, by
      have hi := i.isLt; have hj := j.isLt
      calc i.val * P.n + j.val < (i.val + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hi⟩ : Fin (P.ℓ * P.n)) = idx :=
    Fin.ext (by dsimp [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val P.n)
  simpa only [hidx] using hcoeff

/-- Exact i.i.d. `CBD_μ` secret-vector distribution over `VecR (ZMod P.q) P.n P.ℓ`. -/
noncomputable def cbdSecretPMF (P : XiphosParams) : PMF (VecR (ZMod P.q) P.n P.ℓ) :=
  (cbdVecPMF P.μ (P.ℓ * P.n)).map (cbdFlatToSecretVec P)

/-- Under `P.μ < P.q`, every secret vector has probability at most `(choose μ (μ / 2) / 2 ^ μ) ^ (ℓ * n)`. -/
theorem cbdSecretPMF_le (P : XiphosParams) (hμq : P.μ < P.q) (s : VecR (ZMod P.q) P.n P.ℓ) :
    cbdSecretPMF P s ≤ ((Nat.choose P.μ (P.μ / 2) : ℝ≥0∞) / (2 ^ P.μ : ℝ≥0∞)) ^ (P.ℓ * P.n) := by
  unfold cbdSecretPMF; rw [PMF.map_apply]
  by_cases hmem : ∃ v, cbdFlatToSecretVec P v = s
  · obtain ⟨v, hv⟩ := hmem
    rw [tsum_eq_single v]
    · simp [hv, cbdVecPMF_le]
    · intro w hw; simp [show s ≠ cbdFlatToSecretVec P w from fun heq =>
        hw (cbdFlatToSecretVec_injective P hμq (heq.symm.trans hv.symm))]
  · push Not at hmem
    exact (ENNReal.tsum_eq_zero.mpr fun a => by simp [(hmem a).symm]).trans_le zero_le

private theorem cbd_min_entropy_of_rat (P : XiphosParams) {a m k : ℕ}
    (hch : Nat.choose P.μ (P.μ / 2) = a) (hm : P.ℓ * P.n = m) (hμq : P.μ < P.q)
    (hq : ((a : ℚ) / (2 ^ P.μ : ℚ)) ^ m ≤ (1 / 2 : ℚ) ^ k) :
    (((a : ℚ) / (2 ^ P.μ : ℚ)) ^ m ≤ (1 / 2 : ℚ) ^ k) ∧
      (∀ v : Fin m → Fin (P.μ + 1), cbdVecWeight P.μ m v ≤ (1 / 2 : ℚ) ^ k) ∧
      (∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) := by
  have hvec : ∀ v : Fin m → Fin (P.μ + 1), cbdVecWeight P.μ m v ≤ (1 / 2 : ℚ) ^ k := fun v =>
    (hch ▸ cbdVecWeight_le P.μ m v).trans hq
  have hnat : a ^ m * 2 ^ k ≤ (2 ^ P.μ) ^ m := by
    have hq' : ((a ^ m : ℕ) : ℚ) / (((2 ^ P.μ) ^ m : ℕ) : ℚ) ≤ 1 / ((2 ^ k : ℕ) : ℚ) := by
      simpa only [div_pow, one_pow, Nat.cast_pow, Nat.cast_ofNat] using hq
    have hmul := (div_le_div_iff₀ (by positivity : (0 : ℚ) < _) (by positivity : (0 : ℚ) < _)).mp hq'
    rw [one_mul, ← Nat.cast_mul] at hmul; exact Nat.cast_le.mp hmul
  have henn : ((a : ℝ≥0∞) / (2 ^ P.μ : ℝ≥0∞)) ^ m ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (Or.inl (by positivity))
        (Or.inl (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num)))),
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast hnat
  exact ⟨hq, hvec, fun s => (hch ▸ hm ▸ cbdSecretPMF_le P hμq s).trans henn⟩

/-- **Kopis-768 ephemeral secret min-entropy lower bound (`> 1436` bits).** -/
theorem kopis768_ephemeral_min_entropy_error_bound :
    ((70 / 256 : ℚ) ^ 768 ≤ (1 / 2 : ℚ) ^ 1436) ∧
      (∀ v : Fin 768 → Fin 9, cbdVecWeight 8 768 v ≤ (1 / 2 : ℚ) ^ 1436) ∧
      (∀ s : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ,
        cbdSecretPMF xiphos768Params s ≤ ((2 ^ 1436 : ℕ) : ℝ≥0∞)⁻¹) := by
  have hstep : (70 / 256 : ℚ) ^ 192 ≤ (1 / 2 : ℚ) ^ 359 := by
    rw [show (70 / 256 : ℚ) ^ 192 = (70 / 256 : ℚ) ^ 96 * (70 / 256 : ℚ) ^ 96 by rw [← pow_add],
      show (1 / 2 : ℚ) ^ 359 = (1 / 2 : ℚ) ^ 180 * (1 / 2 : ℚ) ^ 179 by rw [← pow_add]]; norm_num
  have hq : (70 / 256 : ℚ) ^ 768 ≤ (1 / 2 : ℚ) ^ 1436 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hstep 4
  exact cbd_min_entropy_of_rat xiphos768Params (by decide) rfl (by decide)
    (by norm_num [xiphos768Params] at hq ⊢; exact hq)

/-- **Kopis-1024 ephemeral secret min-entropy lower bound (`> 1718` bits).** -/
theorem kopis1024_ephemeral_min_entropy_error_bound :
    ((20 / 64 : ℚ) ^ 1024 ≤ (1 / 2 : ℚ) ^ 1718) ∧
      (∀ v : Fin 1024 → Fin 7, cbdVecWeight 6 1024 v ≤ (1 / 2 : ℚ) ^ 1718) ∧
      (∀ s : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ,
        cbdSecretPMF xiphos1024Params s ≤ ((2 ^ 1718 : ℕ) : ℝ≥0∞)⁻¹) := by
  have hstep : (20 / 64 : ℚ) ^ 512 ≤ (1 / 2 : ℚ) ^ 859 := by
    rw [show (20 / 64 : ℚ) ^ 512 = (20 / 64 : ℚ) ^ 128 * (20 / 64 : ℚ) ^ 128 *
        (20 / 64 : ℚ) ^ 128 * (20 / 64 : ℚ) ^ 128 by simp only [← pow_add],
      show (1 / 2 : ℚ) ^ 859 = (1 / 2 : ℚ) ^ 215 * (1 / 2 : ℚ) ^ 215 *
        (1 / 2 : ℚ) ^ 215 * (1 / 2 : ℚ) ^ 214 by simp only [← pow_add]]; norm_num
  have hq : (20 / 64 : ℚ) ^ 1024 ≤ (1 / 2 : ℚ) ^ 1718 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) hstep 2
  exact cbd_min_entropy_of_rat xiphos1024Params (by decide) rfl (by decide)
    (by norm_num [xiphos1024Params] at hq ⊢; exact hq)

/-! ## Ciphertext `γ`-spreadness and LWR-to-spread reduction -/

/-- A distribution `ctDist` is `γ`-spread if every point mass is at most `2 ^ (-γ)`. -/
def IsGammaSpread {Ct : Type*} (ctDist : PMF Ct) (γ : ℕ) : Prop :=
  ∀ c : Ct, ctDist c ≤ ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹
/-- An encryption scheme is `γ`-spread if `enc pk m` is `γ`-spread for every `(pk, m)`. -/
def IsPkeGammaSpread {Pk Msg Rand Ct : Type*}
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) (γ : ℕ) : Prop :=
  ∀ pk m, IsGammaSpread (randDist.map (enc pk m)) γ
/-- Monotonicity of `IsGammaSpread`. -/
theorem IsGammaSpread.mono {Ct : Type*} {ctDist : PMF Ct} {γ₁ γ₂ : ℕ}
    (h : IsGammaSpread ctDist γ₂) (hle : γ₁ ≤ γ₂) : IsGammaSpread ctDist γ₁ := fun c =>
  (h c).trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by omega) hle))
/-- Real-valued consequence of `IsGammaSpread`: `(ctDist c).toReal ≤ (2 ^ γ)⁻¹`. -/
theorem IsGammaSpread.toReal_le {Ct : Type*} {ctDist : PMF Ct} {γ : ℕ}
    (h : IsGammaSpread ctDist γ) (c : Ct) : (ctDist c).toReal ≤ (2 ^ γ : ℝ)⁻¹ := by
  simpa [ENNReal.toReal_inv] using
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.two_pow_pos γ).ne')) (h c)
/-- Uniform distribution on a type of cardinality `≥ 2 ^ γ` is `γ`-spread. -/
theorem uniform_isGammaSpread_of_card_ge {Ct : Type*} [Fintype Ct] [Nonempty Ct] {γ : ℕ}
    (hcard : 2 ^ γ ≤ Fintype.card Ct) : IsGammaSpread (uniform Ct) γ := fun _ => by
  rw [uniform_apply, ENNReal.inv_le_inv]; exact_mod_cast hcard
/-- Uniform Kopis compressed ciphertext vectors `U(R_p^ℓ)` are `(logP * n * ℓ)`-spread. -/
theorem kopis_uniform_vec_isGammaSpread (P : XiphosParams) :
    IsGammaSpread (uniform (VecR (ZMod P.p) P.n P.ℓ)) (P.logP * P.n * P.ℓ) :=
  uniform_isGammaSpread_of_card_ge (le_of_eq (card_vecRP P).symm)
/-- Uniform full Kopis ciphertexts `U(R_p^ℓ × R_T)` are `(logP * n * ℓ + logT * n)`-spread. -/
theorem kopis_uniform_ct_isGammaSpread (P : XiphosParams) :
    IsGammaSpread (uniform (PkeCiphertext P)) (P.logP * P.n * P.ℓ + P.logT * P.n) :=
  uniform_isGammaSpread_of_card_ge (le_of_eq (card_pkeCiphertext P).symm)

/-- **Uniform Kopis-768 ciphertext collision floor (`2 ^ (-7680)` / `2 ^ (-8704)`).** -/
theorem kopis768_uniform_spread_error_bound :
    IsGammaSpread (uniform (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)) 7680 ∧
      IsGammaSpread (uniform (PkeCiphertext xiphos768Params)) 8704 :=
  ⟨kopis_uniform_vec_isGammaSpread xiphos768Params, kopis_uniform_ct_isGammaSpread xiphos768Params⟩
/-- **Uniform Kopis-1024 ciphertext collision floor (`2 ^ (-10240)` / `2 ^ (-11776)`).** -/
theorem kopis1024_uniform_spread_error_bound :
    IsGammaSpread (uniform (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)) 10240 ∧
      IsGammaSpread (uniform (PkeCiphertext xiphos1024Params)) 11776 :=
  ⟨kopis_uniform_vec_isGammaSpread xiphos1024Params, kopis_uniform_ct_isGammaSpread xiphos1024Params⟩

/-- `1`-block Decision-MLWR configuration for Kopis encryption's vector `CompressToR10(A * s')`. -/
def kopisEncVecMlwrConfig (P : XiphosParams) (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MLWRConfig (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) :=
  { secretDist, roundProd := fun A s' => compressToR10 P (matVecMul A s') }
/-- Computable fixed-target decision core for the LWR-to-spread reduction. -/
def kopisSpreadDistinguisherCore (P : XiphosParams) (targetB : VecR (ZMod P.p) P.n P.ℓ)
    (inst : MLWRInstance (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1) : Bool :=
  decide (inst.2 0 = targetB)
/-- `1`-block MLWR distinguisher testing whether the challenge vector equals `targetB`. -/
noncomputable def kopisSpreadDistinguisher (P : XiphosParams) (targetB : VecR (ZMod P.p) P.n P.ℓ) :
    MLWRDistinguisher (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1 :=
  ⟨fun inst => PMF.pure (kopisSpreadDistinguisherCore P targetB inst)⟩
/-- Canonical uniform distribution over `BitVec 256`, defined via `BitVec.ofFin` on
`Fin (2 ^ 256)` so it does not require or duplicate a global `Fintype (BitVec 256)` instance. -/
noncomputable def uniformBitVec256 : PMF (BitVec 256) :=
  (uniform (Fin (2 ^ 256))).map BitVec.ofFin

/-- `uniformBitVec256` equals `uniform (BitVec 256)` for any `Fintype (BitVec 256)` instance. -/
theorem uniformBitVec256_eq_uniform [Fintype (BitVec 256)] :
    uniformBitVec256 = uniform (BitVec 256) :=
  uniform_map_bijective BitVec.ofFin
    ⟨fun _ _ h => congrArg BitVec.toFin h, fun b => ⟨b.toFin, BitVec.ofFin_toFin b⟩⟩

/-- **Fixed-key seeded ciphertext `γ`-spreadness** over `H_FO` randomness `r ← Uniform (BitVec 256)`.
For every fixed public key `pk` and message `m`, every ciphertext occurs with probability at most
`2 ^ (-γ)`. -/
def IsSeededPkeGammaSpread {Pk Msg Ct : Type*}
    (enc : Pk → Msg → BitVec 256 → Ct) (γ : ℕ) : Prop :=
  ∀ pk m, IsGammaSpread (uniformBitVec256.map (enc pk m)) γ

/-- Monotonicity of `IsSeededPkeGammaSpread`. -/
theorem IsSeededPkeGammaSpread.mono {Pk Msg Ct : Type*}
    {enc : Pk → Msg → BitVec 256 → Ct} {γ₁ γ₂ : ℕ}
    (h : IsSeededPkeGammaSpread enc γ₂) (hle : γ₁ ≤ γ₂) :
    IsSeededPkeGammaSpread enc γ₁ :=
  fun pk m => (h pk m).mono hle

/-- `IsSeededPkeGammaSpread` is `IsPkeGammaSpread` specialized to `randDist = uniformBitVec256`. -/
theorem IsSeededPkeGammaSpread.to_isPkeGammaSpread {Pk Msg Ct : Type*}
    {enc : Pk → Msg → BitVec 256 → Ct} {γ : ℕ}
    (h : IsSeededPkeGammaSpread enc γ) :
    IsPkeGammaSpread uniformBitVec256 enc γ := h

/-- Equivalence between `IsSeededPkeGammaSpread` and `IsPkeGammaSpread (uniform (BitVec 256))`
under any `Fintype (BitVec 256)` instance. -/
theorem isSeededPkeGammaSpread_iff_uniform [Fintype (BitVec 256)] {Pk Msg Ct : Type*}
    (enc : Pk → Msg → BitVec 256 → Ct) (γ : ℕ) :
    IsSeededPkeGammaSpread enc γ ↔ IsPkeGammaSpread (uniform (BitVec 256)) enc γ := by
  simp only [IsSeededPkeGammaSpread, IsPkeGammaSpread, uniformBitVec256_eq_uniform]

/-- Any `γ`-spread distribution pushed forward from `uniformBitVec256` satisfies `γ ≤ 256`. -/
theorem IsSeededPkeGammaSpread.gamma_le_256 {Pk Msg Ct : Type*} [Nonempty Pk] [Nonempty Msg]
    {enc : Pk → Msg → BitVec 256 → Ct} {γ : ℕ}
    (h : IsSeededPkeGammaSpread enc γ) : γ ≤ 256 := by
  classical
  let pk₀ : Pk := Classical.arbitrary Pk
  let m₀ : Msg := Classical.arbitrary Msg
  let f : Fin (2 ^ 256) → Ct := fun r => enc pk₀ m₀ (BitVec.ofFin r)
  have hfmap : (uniform (Fin (2 ^ 256))).map f = uniformBitVec256.map (enc pk₀ m₀) := by
    unfold uniformBitVec256; rw [PMF.map_comp]; rfl
  have hle_sum : (1 : ℝ≥0∞) ≤
      ((2 ^ 256 : ℕ) : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
    calc (1 : ℝ≥0∞)
        = ∑' c : Ct, ((uniform (Fin (2 ^ 256))).map f) c := ((uniform (Fin (2 ^ 256))).map f).tsum_coe.symm
      _ = ∑ c ∈ Finset.univ.image f, ((uniform (Fin (2 ^ 256))).map f) c := by
          refine tsum_eq_sum fun c hc => ?_
          rw [PMF.map_apply]; refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          simp only [ite_eq_right_iff]; intro heq
          exact absurd (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq.symm⟩) hc
      _ ≤ ∑ _c ∈ Finset.univ.image f, ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ :=
          Finset.sum_le_sum fun c _ => hfmap ▸ h pk₀ m₀ c
      _ = ((Finset.univ.image f).card : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast (Finset.card_image_le (f := f) (s := Finset.univ)).trans_eq (by simp)
  have h2γ_le : ((2 ^ γ : ℕ) : ℝ≥0∞) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
    have hne0 : ((2 ^ γ : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.two_pow_pos γ).ne'
    have hmul : (1 : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞) ≤
        ((2 ^ 256 : ℕ) : ℝ≥0∞) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ γ : ℕ) : ℝ≥0∞) := by gcongr
    rwa [one_mul, mul_assoc, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), mul_one] at hmul
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (Nat.cast_le (α := ℝ≥0∞).mp h2γ_le)

/-- **Legacy Assumption A4 (UNSATISFIABLE for all `γ > 0`, CF-08).**
Quantifies over all unconstrained algebraic `pk : PkePublicKey P`, including the degenerate zero
key `pk = ⟨0, 0⟩` where encryption is constant in `r` (see
`not_fixedKeySeededSpreadAssumptionA4_of_pos`). Retained only for compatibility; use
`AdmissibleKeySeededSpreadAssumptionA4` instead. -/
structure FixedKeySeededSpreadAssumptionA4 (P : XiphosParams)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) (γ : ℕ) : Prop where
  /-- Birthday-safe exponent ceiling (`γ ≤ 255`). -/
  hγ_le_255 : γ ≤ 255
  /-- Fixed-key seeded spreadness over `r ← Uniform (BitVec 256)` for every algebraic key. -/
  hspread : IsSeededPkeGammaSpread
    (fun pk m r => pkeEncryptFromNonce P pk m (genSecret r)) γ

/-- Under the degenerate zero public key `pk = ⟨0, 0⟩`, `pkeEncryptFromNonce` is constant in the
ephemeral secret `s'`. -/
theorem pkeEncryptFromNonce_zero_pk_const (P : XiphosParams) (m : Poly2 P)
    (s' : VecR (ZMod P.q) P.n P.ℓ) :
    pkeEncryptFromNonce P ⟨0, 0⟩ m s' = pkeEncryptFromNonce P ⟨0, 0⟩ m 0 := by
  have hm : matVecMul (0 : MatR (ZMod P.q) P.n P.ℓ) s' = 0 := by
    funext i; ext k; simp [matVecMul]
  have hm0 : matVecMul (0 : MatR (ZMod P.q) P.n P.ℓ) 0 = 0 := by
    funext i; ext k; simp [matVecMul]
  have hd : vecDot (0 : VecR (ZMod P.p) P.n P.ℓ) (vecMap (castQP P) s') = 0 := by
    ext k; simp [vecDot]
  have hd0 : vecDot (0 : VecR (ZMod P.p) P.n P.ℓ) (vecMap (castQP P) 0) = 0 := by
    ext k; simp [vecDot]
  simp only [pkeEncryptFromNonce, hm, hm0, hd, hd0]

/-- **Counterexample (CF-08):** For every `γ > 0` and every `genSecret`, unconstrained
`IsSeededPkeGammaSpread` on `pkeEncryptFromNonce` is **false**, witnessed by `pk = ⟨0, 0⟩`
and `m = 0`. -/
theorem not_isSeededPkeGammaSpread_pkeEncryptFromNonce_of_pos (P : XiphosParams)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) {γ : ℕ} (hγ : 0 < γ) :
    ¬ IsSeededPkeGammaSpread (fun pk m r => pkeEncryptFromNonce P pk m (genSecret r)) γ := by
  intro h
  set c0 := pkeEncryptFromNonce P ⟨0, 0⟩ 0 0
  have hmass : (uniformBitVec256.map fun r => pkeEncryptFromNonce P ⟨0, 0⟩ 0 (genSecret r)) c0 = 1 := by
    have hconst : (fun r => pkeEncryptFromNonce P ⟨0, 0⟩ 0 (genSecret r)) = fun _ => c0 :=
      funext fun r => pkeEncryptFromNonce_zero_pk_const P 0 (genSecret r)
    rw [hconst, PMF.map_apply]
    simp [uniformBitVec256.tsum_coe]
  have hle := h ⟨0, 0⟩ 0 c0
  rw [hmass] at hle
  have hpow : (1 : ℝ≥0∞) < ((2 ^ γ : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.one_lt_two_pow (by omega : γ ≠ 0)
  have hlt : ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    exact hpow
  exact not_le_of_gt hlt hle

/-- **Counterexample (CF-08):** `FixedKeySeededSpreadAssumptionA4` is **false for every `γ > 0`**
and every `genSecret`, because it quantifies over unconstrained algebraic `pk = ⟨0, 0⟩`. -/
theorem not_fixedKeySeededSpreadAssumptionA4_of_pos (P : XiphosParams)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) {γ : ℕ} (hγ : 0 < γ) :
    ¬ FixedKeySeededSpreadAssumptionA4 P genSecret γ :=
  fun h => not_isSeededPkeGammaSpread_pkeEncryptFromNonce_of_pos P genSecret hγ h.hspread

/-- **Repaired Assumption A4 (admissible-key seeded `γ`-spreadness, CF-08).**
Restricts the fixed-key seeded spreadness claim to an explicit admissible-key predicate
`admissiblePk : PkePublicKey P → Prop` (which must exclude degenerate keys such as `⟨0, 0⟩`; see
`not_admissible_zero_pk_of_admissibleKeySeededSpreadA4`), with birthday-safe ceiling `γ ≤ 255`.

**Status:** Unproved residual assumption for real Kopis `genMat`/`genSecret`. The random-matrix
CBD helper `kopisRandMatCbdCtHelper` averages over uniform `A` and unseeded `CBD` secrets `s'`,
so it does **not** discharge this assumption. -/
structure AdmissibleKeySeededSpreadAssumptionA4 (P : XiphosParams)
    (admissiblePk : PkePublicKey P → Prop)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) (γ : ℕ) : Prop where
  /-- Birthday-safe exponent ceiling (`γ ≤ 255`). -/
  hγ_le_255 : γ ≤ 255
  /-- Fixed-key seeded spreadness over `r ← Uniform (BitVec 256)` for every admissible key. -/
  hspread : ∀ pk, admissiblePk pk → ∀ m,
    IsGammaSpread (uniformBitVec256.map fun r => pkeEncryptFromNonce P pk m (genSecret r)) γ

/-- Any admissible-key predicate satisfying `AdmissibleKeySeededSpreadAssumptionA4` for `γ > 0`
necessarily excludes the degenerate zero public key `⟨0, 0⟩`. -/
theorem not_admissible_zero_pk_of_admissibleKeySeededSpreadA4 (P : XiphosParams)
    (admissiblePk : PkePublicKey P → Prop)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) {γ : ℕ} (hγ : 0 < γ)
    (hA4 : AdmissibleKeySeededSpreadAssumptionA4 P admissiblePk genSecret γ) :
    ¬ admissiblePk ⟨0, 0⟩ := by
  intro hadm
  set c0 := pkeEncryptFromNonce P ⟨0, 0⟩ 0 0
  have hmass : (uniformBitVec256.map fun r => pkeEncryptFromNonce P ⟨0, 0⟩ 0 (genSecret r)) c0 = 1 := by
    have hconst : (fun r => pkeEncryptFromNonce P ⟨0, 0⟩ 0 (genSecret r)) = fun _ => c0 :=
      funext fun r => pkeEncryptFromNonce_zero_pk_const P 0 (genSecret r)
    rw [hconst, PMF.map_apply]
    simp [uniformBitVec256.tsum_coe]
  have hle := hA4.hspread ⟨0, 0⟩ hadm 0 c0
  rw [hmass] at hle
  have hpow : (1 : ℝ≥0∞) < ((2 ^ γ : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.one_lt_two_pow (by omega : γ ≠ 0)
  exact not_le_of_gt (ENNReal.inv_lt_one.mpr hpow) hle

/-- Random-matrix CBD helper distribution: samples ephemeral secret `s' ← secretDist` and a fresh
uniform matrix `A ← U(R_q^{ℓ×ℓ})`, then encrypts `m` under `(A, vecB)`.

**Note (CF-08):** This helper averages over a uniform random matrix `A` and an unseeded `CBD`
secret `s'`. It does **not** establish fixed-key `H_FO`-seed spreadness
(`IsSeededPkeGammaSpread` / `FixedKeySeededSpreadAssumptionA4`). -/
noncomputable def kopisRandMatCbdCtHelper (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) : PMF (PkeCiphertext P) :=
  secretDist.bind fun s' => (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
    pkeEncryptFromNonce P ⟨A, vecB⟩ m s'

/-- **Random-matrix CBD MLWR-to-spread helper for Kopis PKE.** Bounds point masses of
`kopisRandMatCbdCtHelper` (averaged over uniform `A` and `s' ← secretDist`) by
`2 ^ (-(logP * n * ℓ))` plus a `1`-block MLWR advantage. Does **not** discharge fixed-key
`H_FO`-seed spreadness (`FixedKeySeededSpreadAssumptionA4`). -/
theorem kopis_gamma_spread_of_mlwr_error_bound (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) (c : PkeCiphertext P) :
    kopisRandMatCbdCtHelper P secretDist vecB m c ≤
      ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
          (kopisSpreadDistinguisher P c.vecBPrime) := by
  have hproj : kopisRandMatCbdCtHelper P secretDist vecB m c ≤
      ((mlwrRealDist (kopisEncVecMlwrConfig P secretDist) 1).bind
        (kopisSpreadDistinguisher P c.vecBPrime).run) true := by
    have hreal : ((mlwrRealDist (kopisEncVecMlwrConfig P secretDist) 1).bind
        (kopisSpreadDistinguisher P c.vecBPrime).run) true =
        (secretDist.bind fun s' => (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
          decide (compressToR10 P (matVecMul A s') = c.vecBPrime)) true := by
      simp only [mlwrRealDist, kopisEncVecMlwrConfig, kopisSpreadDistinguisher,
        kopisSpreadDistinguisherCore, PMF.bind_bind, PMF.bind_map]
      refine congrArg (fun μ => μ true) (congrArg (secretDist.bind ·) (funext fun _ => ?_))
      rw [← uniform_fin1_eval0 (α := MatR (ZMod P.q) P.n P.ℓ), PMF.map_comp]; rfl
    rw [hreal]; unfold kopisRandMatCbdCtHelper; rw [PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun s' => ?_; gcongr
    rw [PMF.map_apply, PMF.map_apply]; refine ENNReal.tsum_le_tsum fun A => ?_
    by_cases hct : c = pkeEncryptFromNonce P ⟨A, vecB⟩ m s'
    · simp [hct, show compressToR10 P (matVecMul A s') = c.vecBPrime by rw [hct]; rfl]
    · simp [hct]
  have hunif : ((mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1).bind
      (kopisSpreadDistinguisher P c.vecBPrime).run) true = ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
    have hrew : (mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) 1).bind
        (kopisSpreadDistinguisher P c.vecBPrime).run =
        (uniform (VecR (ZMod P.p) P.n P.ℓ)).map fun b => decide (b = c.vecBPrime) := by
      unfold mlwrUniformDist kopisSpreadDistinguisher kopisSpreadDistinguisherCore
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [show ((uniform (Fin 1 → MatR (ZMod P.q) P.n P.ℓ)).bind fun _ =>
            (uniform (Fin 1 → VecR (ZMod P.p) P.n P.ℓ)).bind fun u =>
              PMF.pure (decide (u 0 = c.vecBPrime))) =
          ((uniform (Fin 1 → VecR (ZMod P.p) P.n P.ℓ)).bind fun u =>
            PMF.pure (decide (u 0 = c.vecBPrime))) by
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform _).tsum_coe, one_mul],
        ← uniform_fin1_eval0 (α := VecR (ZMod P.p) P.n P.ℓ), PMF.map_comp]; rfl
    rw [hrew, uniform_eq_apply, card_vecRP]
  exact hproj.trans ((mlwr_oneshot_replace_keys_prob_le (kopisEncVecMlwrConfig P secretDist) 1
    (kopisSpreadDistinguisher P c.vecBPrime)).trans (by rw [hunif]))

/-- **Kopis-768 random-matrix CBD helper bound (deployed literal `2 ^ (-7680)`).** Does not
discharge fixed-key `H_FO`-seed spreadness (`FixedKeySeededSpreadAssumptionA4`). -/
theorem kopis768_gamma_spread_of_mlwr_error_bound
    (vecB : VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params) (c : PkeCiphertext xiphos768Params) :
    kopisRandMatCbdCtHelper xiphos768Params (cbdSecretPMF xiphos768Params) vecB m c ≤
      ((2 ^ 7680 : ℕ) : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (kopisEncVecMlwrConfig xiphos768Params (cbdSecretPMF xiphos768Params)) 1
          (kopisSpreadDistinguisher xiphos768Params c.vecBPrime) := by
  simpa only [show xiphos768Params.logP * xiphos768Params.n * xiphos768Params.ℓ = 7680 from rfl]
    using kopis_gamma_spread_of_mlwr_error_bound xiphos768Params (cbdSecretPMF xiphos768Params) vecB m c

/-- **Kopis-1024 random-matrix CBD helper bound (deployed literal `2 ^ (-10240)`).** Does not
discharge fixed-key `H_FO`-seed spreadness (`FixedKeySeededSpreadAssumptionA4`). -/
theorem kopis1024_gamma_spread_of_mlwr_error_bound
    (vecB : VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params) (c : PkeCiphertext xiphos1024Params) :
    kopisRandMatCbdCtHelper xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m c ≤
      ((2 ^ 10240 : ℕ) : ℝ≥0∞)⁻¹ +
        mlwrAdvantage (kopisEncVecMlwrConfig xiphos1024Params (cbdSecretPMF xiphos1024Params)) 1
          (kopisSpreadDistinguisher xiphos1024Params c.vecBPrime) := by
  simpa only [show xiphos1024Params.logP * xiphos1024Params.n * xiphos1024Params.ℓ = 10240 from rfl]
    using kopis_gamma_spread_of_mlwr_error_bound xiphos1024Params (cbdSecretPMF xiphos1024Params) vecB m c

/-- If `1`-block MLWR advantage is at most `2 ^ (-(γ + 1))` and `γ + 1 ≤ logP * n * ℓ`, then the
random-matrix CBD helper `kopisRandMatCbdCtHelper` is `γ`-spread. Does not discharge fixed-key
`H_FO`-seed spreadness (`FixedKeySeededSpreadAssumptionA4`). -/
theorem kopis_isGammaSpread_of_mlwr_bound (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) (γ : ℕ) (hγ : γ + 1 ≤ P.logP * P.n * P.ℓ)
    (hmlwr : ∀ c : PkeCiphertext P,
      mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
        (kopisSpreadDistinguisher P c.vecBPrime) ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹) :
    IsGammaSpread (kopisRandMatCbdCtHelper P secretDist vecB m) γ := fun c => by
  have h2 : ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by omega) hγ)
  exact (kopis_gamma_spread_of_mlwr_error_bound P secretDist vecB m c).trans
    ((add_le_add h2 (hmlwr c)).trans_eq <| by
      rw [show ((2 ^ (γ + 1) : ℕ) : ℝ≥0∞) = 2 * ((2 ^ γ : ℕ) : ℝ≥0∞) by
          rw [Nat.pow_succ, Nat.mul_comm]; push_cast; rfl,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
        ← add_mul, ENNReal.inv_two_add_inv_two, one_mul])

end Xiphos.Kopis
