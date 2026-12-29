module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Spread
public import Xiphos.Params
public import Xiphos.Security.MLWR

@[expose] public section

/-!
# Key-averaged encryption collision weight and unconditional Kopis bounds

Defines the coin-collision probability `collProb`, the two-message variant `pairCollProb`, the
key-and-message-averaged collision weight `collWeight`, and the `ℓ₂`-squared spread weight
`coinSpreadWeight`, proving `coinSpreadWeight_eq_collWeight` and `pairCollWeight_le_collWeight`.
Relaxes worst-case `γ`-spreadness (`collWeight_le_of_isSpread`) and admissible-key seeded
spreadness (`collWeight_le_of_admissible_and_bad`).

## Unconditional Kopis collision weight

For any Kopis parameter set with power-of-two ring degree `n = 2 ^ m` (`m ≥ 1`) and modulus
`q = 2 ^ e`, the generator `t = X - 1` satisfies `2 ∈ t ^ n * R_q`, so every polynomial
`u ∈ R_q` with at least one odd coefficient satisfies `2 * R_q ⊆ u * R_q`. Counting small
elements in the `CompressToR10` collision difference set bounds the collision probability of
`A * s'` across `ℓ` independent uniform rows without any MLWR assumption:

* `kopis768_collWeight_error_bound`: `collWeight ≤ 2 ^ (-1435)` (tighter sum:
  `2 ^ (-1436) + 2 ^ (-3840)`).
* `kopis1024_collWeight_error_bound`: `collWeight ≤ 2 ^ (-1717)` (tighter sum:
  `2 ^ (-1718) + 2 ^ (-6144)`).

By contrast, `kopis1024_id_mat_vecBPrime_const` shows that even the invertible identity matrix
collapses `CompressToR10(A * s')` to `0` on the full support of `CBD_6`, so any admissible-key
predicate for `AdmissibleKeySeededSpreadAssumptionA4` (admissible-key fixed-key seeded
`γ`-spreadness from `Xiphos/Kopis/Spread.lean`) must exclude more than `⟨0, 0⟩`.
-/

namespace Xiphos.Kopis

open Finset Xiphos.Oracle Xiphos.Security
open scoped BigOperators ENNReal

/-! ## Generic collision probability and collision weight -/

section Generic

variable {Pk Sk Msg Rand Ct : Type*}

/-- Single-message coin-collision probability
`Pr_{r₁, r₂ ← randDist}[enc pk m r₁ = enc pk m r₂]`. -/
noncomputable def collProb [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) : ℝ≥0∞ :=
  (randDist.bind fun r₁ => randDist.map fun r₂ => decide (enc pk m r₁ = enc pk m r₂)) true

/-- Two-message coin-collision probability
`Pr_{r₁, r₂ ← randDist}[enc pk m₁ r₁ = enc pk m₂ r₂]`. -/
noncomputable def pairCollProb [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m₁ m₂ : Msg) : ℝ≥0∞ :=
  (randDist.bind fun r₁ => randDist.map fun r₂ => decide (enc pk m₁ r₁ = enc pk m₂ r₂)) true

/-- `ℓ₂`-squared ciphertext spread probability `∑ c, (randDist.map (enc pk m) c) ^ 2`. -/
noncomputable def coinSpreadProb (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) : ℝ≥0∞ :=
  ∑' c : Ct, (randDist.map (enc pk m) c) ^ 2

/-- Key-and-message-averaged coin-collision weight
`𝔼_{(pk, sk) ← keyGen, m ← msgDist}[collProb pk m]`. -/
noncomputable def collWeight [DecidableEq Ct] (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg)
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) : ℝ≥0∞ :=
  ∑' p : Pk × Sk, keyGen p * ∑' m : Msg, msgDist m * collProb randDist enc p.1 m

/-- Key-and-message-averaged two-message coin-collision weight. -/
noncomputable def pairCollWeight [DecidableEq Ct] (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg)
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) : ℝ≥0∞ :=
  ∑' p : Pk × Sk, keyGen p * ∑' m₁ : Msg, msgDist m₁ *
    ∑' m₂ : Msg, msgDist m₂ * pairCollProb randDist enc p.1 m₁ m₂

/-- Key-and-message-averaged `ℓ₂`-squared ciphertext spread weight. -/
noncomputable def coinSpreadWeight (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg)
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) : ℝ≥0∞ :=
  ∑' p : Pk × Sk, keyGen p * ∑' m : Msg, msgDist m * coinSpreadProb randDist enc p.1 m

/-- Two-message collision probability equals the inner product of the two ciphertext PMFs. -/
theorem pairCollProb_eq_tsum_mul [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m₁ m₂ : Msg) :
    pairCollProb randDist enc pk m₁ m₂ =
      ∑' c : Ct, randDist.map (enc pk m₁) c * randDist.map (enc pk m₂) c := by
  unfold pairCollProb
  simp_rw [PMF.bind_apply, PMF.map_apply]
  have h1 : ∀ r₁ : Rand,
      (∑' r₂ : Rand, if true = decide (enc pk m₁ r₁ = enc pk m₂ r₂) then randDist r₂ else 0) =
        randDist.map (enc pk m₂) (enc pk m₁ r₁) := by
    intro r₁; rw [PMF.map_apply]
    exact tsum_congr fun r₂ => by
      by_cases h : enc pk m₁ r₁ = enc pk m₂ r₂
      · rw [ite_eq_left (by simp [h]), ite_eq_left h]
      · rw [ite_eq_right (by simp [h]), ite_eq_right h]
  refine (tsum_congr fun a => congrArg (randDist a * ·)
    ((tsum_congr fun a_1 => by convert rfl).trans (h1 a))).trans ?_
  have h2 : ∀ r₁ : Rand,
      randDist r₁ * randDist.map (enc pk m₂) (enc pk m₁ r₁) =
        ∑' c : Ct, (if c = enc pk m₁ r₁ then randDist r₁ else 0) *
          randDist.map (enc pk m₂) c := by
    intro r₁; rw [tsum_eq_single (enc pk m₁ r₁)]
    · rw [ite_eq_left rfl]
    · intro c hc; rw [ite_eq_right hc, zero_mul]
  simp_rw [h2]; rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  rw [ENNReal.tsum_mul_right, PMF.map_apply]
  congr 1; exact tsum_congr fun r₁ => by
    by_cases h : c = enc pk m₁ r₁
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

/-- Single-message collision probability equals the `ℓ₂`-squared ciphertext spread probability. -/
theorem coinSpreadProb_eq_collProb [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) :
    coinSpreadProb randDist enc pk m = collProb randDist enc pk m := by
  unfold coinSpreadProb collProb
  have h := pairCollProb_eq_tsum_mul randDist enc pk m m
  unfold pairCollProb at h
  rw [h]
  exact tsum_congr fun c => sq _

/-- **Collision weight identity.** Averaging the `ℓ₂`-squared ciphertext mass over keys and
messages equals the key-and-message-averaged coin-collision weight. -/
theorem coinSpreadWeight_eq_collWeight [DecidableEq Ct] (keyGen : PMF (Pk × Sk))
    (msgDist : PMF Msg) (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) :
    coinSpreadWeight keyGen msgDist randDist enc = collWeight keyGen msgDist randDist enc := by
  unfold coinSpreadWeight collWeight
  simp_rw [coinSpreadProb_eq_collProb]

/-- By `2ab ≤ a² + b²`, two-message collision probability is at most the average of the two
single-message collision probabilities. -/
theorem pairCollProb_le_avg_collProb [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m₁ m₂ : Msg) :
    2 * pairCollProb randDist enc pk m₁ m₂ ≤
      collProb randDist enc pk m₁ + collProb randDist enc pk m₂ := by
  rw [pairCollProb_eq_tsum_mul, ← coinSpreadProb_eq_collProb, ← coinSpreadProb_eq_collProb]
  unfold coinSpreadProb
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => ?_
  set a := randDist.map (enc pk m₁) c
  set b := randDist.map (enc pk m₂) c
  have hfin : a ≠ ∞ ∧ b ≠ ∞ :=
    ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ c),
     ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ c)⟩
  rw [← ENNReal.ofReal_toReal hfin.1, ← ENNReal.ofReal_toReal hfin.2]
  have hr : 2 * (a.toReal * b.toReal) ≤ a.toReal ^ 2 + b.toReal ^ 2 := by
    nlinarith [sq_nonneg (a.toReal - b.toReal)]
  have hcast : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [hcast, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hr

/-- **Two-message collision weight bound.** Averaging over independent messages, `pairCollWeight`
never exceeds `collWeight`. -/
theorem pairCollWeight_le_collWeight [DecidableEq Ct] (keyGen : PMF (Pk × Sk))
    (msgDist : PMF Msg) (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) :
    pairCollWeight keyGen msgDist randDist enc ≤ collWeight keyGen msgDist randDist enc := by
  have hkey : ∀ pk : Pk,
      (∑' m₁, msgDist m₁ * ∑' m₂, msgDist m₂ * pairCollProb randDist enc pk m₁ m₂) ≤
        ∑' m, msgDist m * collProb randDist enc pk m := by
    intro pk
    have h2 : 2 * (∑' m₁, msgDist m₁ * ∑' m₂, msgDist m₂ * pairCollProb randDist enc pk m₁ m₂) ≤
        2 * (∑' m, msgDist m * collProb randDist enc pk m) := by
      calc 2 * (∑' m₁, msgDist m₁ * ∑' m₂, msgDist m₂ * pairCollProb randDist enc pk m₁ m₂)
          = ∑' m₁, msgDist m₁ * ∑' m₂, msgDist m₂ * (2 * pairCollProb randDist enc pk m₁ m₂) := by
              rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun m₁ => ?_
              rw [mul_left_comm, ← ENNReal.tsum_mul_left]
              congr 1; exact tsum_congr fun m₂ => by rw [mul_left_comm]
        _ ≤ ∑' m₁, msgDist m₁ * ∑' m₂, msgDist m₂ *
              (collProb randDist enc pk m₁ + collProb randDist enc pk m₂) :=
              ENNReal.tsum_le_tsum fun m₁ => mul_le_mul_right
                (ENNReal.tsum_le_tsum fun m₂ =>
                  mul_le_mul_right (pairCollProb_le_avg_collProb randDist enc pk m₁ m₂) _) _
        _ = (∑' m₁, msgDist m₁ * collProb randDist enc pk m₁) +
              (∑' m₂, msgDist m₂ * collProb randDist enc pk m₂) := by
              have hinner (m₁ : Msg) :
                  (∑' m₂, msgDist m₂ * (collProb randDist enc pk m₁ + collProb randDist enc pk m₂)) =
                    collProb randDist enc pk m₁ + ∑' m₂, msgDist m₂ * collProb randDist enc pk m₂ := by
                simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, msgDist.tsum_coe, one_mul]
              simp_rw [hinner, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, msgDist.tsum_coe,
                one_mul]
        _ = 2 * (∑' m, msgDist m * collProb randDist enc pk m) := (two_mul _).symm
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
  exact ENNReal.tsum_le_tsum fun p => mul_le_mul_right (hkey p.1) _

/-- `collProb` is always at most `1`. -/
theorem collProb_le_one [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) :
    collProb randDist enc pk m ≤ 1 :=
  PMF.coe_le_one _ true

/-- Pointwise `γ`-spreadness of `enc pk m` bounds its collision probability by `2 ^ (-γ)`. -/
theorem collProb_le_of_isGammaSpread [DecidableEq Ct] (randDist : PMF Rand)
    (enc : Pk → Msg → Rand → Ct) (pk : Pk) (m : Msg) {γ : ℕ}
    (h : IsGammaSpread (randDist.map (enc pk m)) γ) :
    collProb randDist enc pk m ≤ ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← coinSpreadProb_eq_collProb]
  unfold coinSpreadProb
  calc ∑' c : Ct, (randDist.map (enc pk m) c) ^ 2
      = ∑' c : Ct, randDist.map (enc pk m) c * randDist.map (enc pk m) c :=
        tsum_congr fun c => sq _
    _ ≤ ∑' c : Ct, randDist.map (enc pk m) c * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.tsum_le_tsum fun c => mul_le_mul_right (h c) _
    _ = (∑' c : Ct, randDist.map (enc pk m) c) * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
    _ = ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by rw [(randDist.map (enc pk m)).tsum_coe, one_mul]

/-- **Worst-case spreadness implies collision weight bound.** `IsPkeGammaSpread` gives
`collWeight ≤ 2 ^ (-γ)`, so `collWeight` strictly relaxes worst-case `γ`-spreadness. -/
theorem collWeight_le_of_isSpread [DecidableEq Ct] (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg)
    (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct) {γ : ℕ}
    (h : IsPkeGammaSpread randDist enc γ) :
    collWeight keyGen msgDist randDist enc ≤ ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold collWeight
  calc ∑' p : Pk × Sk, keyGen p * ∑' m : Msg, msgDist m * collProb randDist enc p.1 m
      ≤ ∑' p : Pk × Sk, keyGen p * ∑' m : Msg, msgDist m * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.tsum_le_tsum fun p => mul_le_mul_right
          (ENNReal.tsum_le_tsum fun m =>
            mul_le_mul_right (collProb_le_of_isGammaSpread randDist enc p.1 m (h p.1 m)) _) _
    _ = ∑' p : Pk × Sk, keyGen p * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
        simp_rw [ENNReal.tsum_mul_right, msgDist.tsum_coe, one_mul]
    _ = ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.tsum_mul_right, keyGen.tsum_coe, one_mul]

/-- **Admissible-key spreadness plus bad-key mass bounds `collWeight`.** Splitting `keyGen` on
`admissiblePk` charges `2 ^ (-γ)` on admissible keys and `1` on non-admissible keys (such as
degenerate `⟨0, 0⟩`), yielding `collWeight ≤ 2 ^ (-γ) + Pr[¬ admissiblePk]`. -/
theorem collWeight_le_of_admissible_and_bad [DecidableEq Ct] (keyGen : PMF (Pk × Sk))
    (msgDist : PMF Msg) (randDist : PMF Rand) (enc : Pk → Msg → Rand → Ct)
    (admissiblePk : Pk → Prop) {γ : ℕ} {εBad : ℝ≥0∞}
    (hspread : ∀ pk, admissiblePk pk → ∀ m, IsGammaSpread (randDist.map (enc pk m)) γ)
    (hbad : keyGen.toOuterMeasure {p | ¬ admissiblePk p.1} ≤ εBad) :
    collWeight keyGen msgDist randDist enc ≤ ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ + εBad := by
  classical
  unfold collWeight
  have hpt : ∀ p : Pk × Sk,
      keyGen p * (∑' m : Msg, msgDist m * collProb randDist enc p.1 m) ≤
        keyGen p * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ +
          ({q : Pk × Sk | ¬ admissiblePk q.1}).indicator keyGen p := by
    intro p
    by_cases hadm : admissiblePk p.1
    · rw [Set.indicator_of_notMem (by simp [hadm]), add_zero]
      refine mul_le_mul_right ?_ _
      calc ∑' m : Msg, msgDist m * collProb randDist enc p.1 m
          ≤ ∑' m : Msg, msgDist m * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ :=
            ENNReal.tsum_le_tsum fun m => mul_le_mul_right
              (collProb_le_of_isGammaSpread randDist enc p.1 m (hspread p.1 hadm m)) _
        _ = ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, msgDist.tsum_coe, one_mul]
    · rw [Set.indicator_of_mem (by simp [hadm])]
      refine le_trans ?_ le_add_self
      calc keyGen p * (∑' m : Msg, msgDist m * collProb randDist enc p.1 m)
          ≤ keyGen p * (∑' m : Msg, msgDist m * 1) := mul_le_mul_right
            (ENNReal.tsum_le_tsum fun m => mul_le_mul_right (collProb_le_one ..) _) _
        _ = keyGen p := by simp [msgDist.tsum_coe]
  calc ∑' p : Pk × Sk, keyGen p * ∑' m : Msg, msgDist m * collProb randDist enc p.1 m
      ≤ ∑' p : Pk × Sk, (keyGen p * ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ +
          ({q : Pk × Sk | ¬ admissiblePk q.1}).indicator keyGen p) := ENNReal.tsum_le_tsum hpt
    _ = ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ + keyGen.toOuterMeasure {q : Pk × Sk | ¬ admissiblePk q.1} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, keyGen.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply]
    _ ≤ ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ + εBad := add_le_add_right hbad _

/-- Corollary specializing `collWeight_le_of_admissible_and_bad` directly to
`AdmissibleKeySeededSpreadAssumptionA4`. -/
theorem kopis_collWeight_le_of_admissibleA4 (P : XiphosParams)
    (keyGen : PMF (PkePublicKey P × VecR (ZMod P.q) P.n P.ℓ)) (msgDist : PMF (Poly2 P))
    (admissiblePk : PkePublicKey P → Prop)
    (genSecret : BitVec 256 → VecR (ZMod P.q) P.n P.ℓ) {γ : ℕ} {εBad : ℝ≥0∞}
    (hA4 : AdmissibleKeySeededSpreadAssumptionA4 P admissiblePk genSecret γ)
    (hbad : keyGen.toOuterMeasure {p | ¬ admissiblePk p.1} ≤ εBad) :
    collWeight keyGen msgDist uniformBitVec256
      (fun pk m r => pkeEncryptFromNonce P pk m (genSecret r)) ≤
        ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ + εBad :=
  collWeight_le_of_admissible_and_bad keyGen msgDist uniformBitVec256
    (fun pk m r => pkeEncryptFromNonce P pk m (genSecret r))
    admissiblePk hA4.hspread hbad

end Generic

/-! ## Ideal containment in `R_{2^e} = (ℤ / 2^e ℤ)[X] / (X^(2^m) + 1)` -/

section NegacyclicIdeal

/-- All interior binomial coefficients of `2 ^ m` are even. -/
private theorem two_dvd_choose_two_pow : ∀ m i : ℕ, 0 < i → i < 2 ^ m → 2 ∣ Nat.choose (2 ^ m) i
  | 0, _, h0, h1 => by omega
  | m + 1, i, h0, h1 => by
    rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [Nat.pow_succ, Nat.mul_two]]
    have hz : (Nat.choose (2 ^ m + 2 ^ m) i : ZMod 2) = 0 := by
      rw [Nat.add_choose_eq, Nat.cast_sum]
      refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x _
        rw [Nat.cast_mul, Nat.cast_mul, mul_comm (Nat.choose (2 ^ m) x.2 : ZMod 2)]
        exact CharTwo.add_self_eq_zero _
      · intro x hx hne
        have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.mp hx
        intro hfix
        have heq : x.1 = x.2 := (congrArg Prod.fst hfix).symm
        have hdvd := two_dvd_choose_two_pow m x.1 (by omega) (by omega)
        have h0c : (Nat.choose (2 ^ m) x.1 : ZMod 2) = 0 :=
          (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
        exact hne (by rw [Nat.cast_mul, h0c, zero_mul])
      · intro x hx; exact Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hx)
      · intro x _; rfl
    exact (ZMod.natCast_eq_zero_iff _ 2).mp hz

/-- Monomial basis element `X ^ j` in `Poly R n`. -/
private def monoPoly {R : Type*} [CommRing R] {n : ℕ} (j : ℕ) : Poly R n :=
  ⟨fun i => if i.val = j then 1 else 0⟩

/-- Multiplying monomial `X ^ j` by `X` yields `X ^ (j + 1)` whenever `j + 1 < n`. -/
private theorem monoPoly_mul_one_step {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {j : ℕ} (hj : j + 1 < n) :
    (monoPoly (R := R) (n := n) j) * (monoPoly 1) = monoPoly (j + 1) := by
  ext k; rw [Poly.mul_coeff]
  have hlt : j < n := by omega
  rw [Finset.sum_eq_single ⟨j, hlt⟩]
  · simp only [monoPoly]
    by_cases hk : j ≤ k.val
    · rw [dite_eq_left_of_eq_true (eq_true hk)]
      by_cases hkj : k.val = j + 1
      · simp [hkj]
      · simp [show k.val - j ≠ 1 by omega, hkj]
    · rw [dite_eq_right_of_eq_false (eq_false hk)]
      simp [show n + k.val - j ≠ 1 by omega, show k.val ≠ j + 1 by omega]
  · intro i _ hi
    have hne : i.val ≠ j := fun h => hi (Fin.ext h)
    simp only [monoPoly, hne, ↓reduceIte, zero_mul, neg_zero, dite_eq_ite, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `j`-th power of `X` equals `monoPoly j` for all `j < n`. -/
private theorem monoPoly_pow {R : Type*} [CommRing R] {n : ℕ} [NeZero n] :
    ∀ j : ℕ, j < n → (monoPoly (R := R) (n := n) 1) ^ j = monoPoly j
  | 0, _ => by ext i; simp [monoPoly]
  | 1, _ => by simp
  | j + 2, h => by
    rw [pow_succ, monoPoly_pow (j + 1) (by omega), monoPoly_mul_one_step h]

/-- In `R[X] / (X^n + 1)` with `n ≥ 2`, the monomial `X` satisfies `X ^ n = -1`. -/
private theorem monoPoly_pow_n {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) :
    (monoPoly (R := R) (n := n) 1) ^ n = -1 := by
  have hn_eq : (monoPoly (R := R) (n := n) 1) ^ n =
      (monoPoly (R := R) (n := n) 1) ^ (n - 1) * monoPoly 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hn_eq, monoPoly_pow (n - 1) (by omega)]
  ext k; rw [Poly.mul_coeff, Poly.neg_coeff, Poly.one_coeff]
  rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp only [monoPoly]
    by_cases hk0 : k.val = 0
    · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hk0, ↓reduceIte, Nat.add_zero, show n - (n - 1) = 1 by omega, mul_one]
    · by_cases hkn : n - 1 ≤ k.val
      · rw [dite_eq_left_of_eq_true (eq_true hkn)]
        have h1 : k.val - (n - 1) ≠ 1 := by have := k.isLt; omega
        simp only [hk0, ↓reduceIte, h1, mul_zero, neg_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hkn)]
        have h1 : n + k.val - (n - 1) ≠ 1 := by have := k.isLt; omega
        simp only [hk0, ↓reduceIte, h1, mul_zero, neg_zero]
  · intro i _ hi
    have hne : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
    simp only [monoPoly, hne, ↓reduceIte, zero_mul, neg_zero, dite_eq_ite, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Constant polynomial `c * 1` in `Poly R n`. -/
private def constPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (c : R) : Poly R n :=
  ⟨fun i => if i.val = 0 then c else 0⟩

/-- Multiplying by `constPoly c` scales every polynomial coefficient by `c`. -/
private theorem constPoly_mul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (c : R) (f : Poly R n) :
    constPoly c * f = ⟨fun k => c * f.coeff k⟩ := by
  ext k; rw [Poly.mul_coeff, Finset.sum_eq_single ⟨0, k.pos⟩]
  · simp [constPoly]
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [constPoly, hne, ↓reduceIte, zero_mul, neg_zero, dite_eq_ite, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `constPoly (a : R)` agrees with the natural-number cast `(a : Poly R n)`. -/
private theorem constPoly_eq_natCast {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : ℕ) :
    (constPoly (a : R) : Poly R n) = (a : Poly R n) := by
  induction a with
  | zero => ext i; simp [constPoly]
  | succ a ih =>
    ext i
    simp only [Nat.cast_succ, Poly.add_coeff, ← ih, constPoly, Poly.one_coeff]
    split_ifs <;> simp

/-- `constPoly` preserves addition. -/
private theorem constPoly_add {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a b : R) :
    (constPoly (a + b) : Poly R n) = constPoly a + constPoly b := by
  ext i; simp only [constPoly, Poly.add_coeff]; split_ifs <;> simp

/-- `constPoly` preserves negation. -/
private theorem constPoly_neg {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a : R) :
    (constPoly (-a) : Poly R n) = -constPoly a := by
  ext i; simp only [constPoly, Poly.neg_coeff]; split_ifs <;> simp

/-- `constPoly` preserves multiplication. -/
private theorem constPoly_mul_const {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (a b : R) :
    (constPoly (a * b) : Poly R n) = constPoly a * constPoly b := by
  rw [constPoly_mul]; ext i; simp [constPoly]

/-- A unit constant polynomial perturbed by a nilpotent element remains a unit. -/
private theorem isUnit_constPoly_add_nilpotent {e n : ℕ} [NeZero e] [NeZero n]
    {c : ZMod (2 ^ e)} (hc : IsUnit c) {y : Poly (ZMod (2 ^ e)) n} (hy : IsNilpotent y) :
    IsUnit (constPoly c + y) := by
  obtain ⟨u, rfl⟩ := hc
  have hcu : IsUnit (constPoly (u : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) :=
    ⟨⟨constPoly u, constPoly (↑u⁻¹), by rw [← constPoly_mul_const, Units.mul_inv]; ext i; simp [constPoly],
      by rw [← constPoly_mul_const, Units.inv_mul]; ext i; simp [constPoly]⟩, rfl⟩
  obtain ⟨uc, huc⟩ := hcu
  have hmul : constPoly (u : ZMod (2 ^ e)) + y = (uc : Poly (ZMod (2 ^ e)) n) * (1 + ((uc⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * y) := by
    rw [mul_add, mul_one, ← mul_assoc, ← huc, uc.mul_inv, one_mul]
  rw [hmul]
  have hnil : IsNilpotent (((uc⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * y) := by
    have h := (Commute.all y ((uc⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n)).isNilpotent_mul_right hy
    rwa [mul_comm] at h
  exact uc.isUnit.mul hnil.isUnit_one_add

/-- Any element of `ZMod (2 ^ e)` with odd canonical representative is a unit. -/
private theorem isUnit_zmod_two_pow_of_odd {e : ℕ} {c : ZMod (2 ^ e)} (hodd : c.val % 2 = 1) :
    IsUnit c := by
  have : c = (c.val : ZMod (2 ^ e)) := (ZMod.natCast_zmod_val c).symm
  rw [this, ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)).pow_right e

/-- Any polynomial in `(ℤ / 2^e ℤ)[X] / (X^(2^m) + 1)` with an odd coefficient divides
`constPoly 2`. -/
private theorem isUnit_two_pow_negacyclic_of_not_even {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (u : Poly (ZMod (2 ^ e)) (2 ^ m)) (hodd : ∃ j : Fin (2 ^ m), (u.coeff j).val % 2 = 1) :
    ∃ z : Poly (ZMod (2 ^ e)) (2 ^ m), u * z = constPoly (2 : ZMod (2 ^ e)) := by
  let n := 2 ^ m
  have hn2 : 2 ≤ n := Nat.le_self_pow (by omega) 2
  have : NeZero n := ⟨Nat.ne_of_gt (by omega)⟩
  have : NeZero e := ⟨by omega⟩
  let x : Poly (ZMod (2 ^ e)) n := monoPoly 1
  let t : Poly (ZMod (2 ^ e)) n := x - 1
  have hx_eq : x = t + 1 := by simp [t]
  -- Binomial expansion of `(t + 1) ^ n = x ^ n = -1` expresses `t ^ n` as `2 * w₀` with `w₀` a unit.
  have htn_eq : ∃ w₀ : Poly (ZMod (2 ^ e)) n,
      IsUnit w₀ ∧ t ^ n = constPoly (2 : ZMod (2 ^ e)) * w₀ := by
    have hpow : (t + 1) ^ n = -1 := by rw [← hx_eq]; exact monoPoly_pow_n hn2
    rw [add_pow] at hpow
    have hsplit : ∑ i ∈ Finset.range (n + 1), t ^ i * 1 ^ (n - i) * (Nat.choose n i : Poly (ZMod (2 ^ e)) n) =
        1 + (∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) + t ^ n := by
      rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega : 0 < n)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        Nat.choose_self, Nat.sub_self]
      have hmid : ∑ i ∈ Finset.Ico 1 n, t ^ i * (Nat.choose n i : Poly (ZMod (2 ^ e)) n) =
          ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hmid]
    rw [hsplit] at hpow
    have htn : t ^ n = -constPoly (2 : ZMod (2 ^ e)) -
        ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i := by
      have h2 : (constPoly (2 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) = 1 + 1 := by
        simpa [one_add_one_eq_two] using constPoly_eq_natCast (R := ZMod (2 ^ e)) (n := n) 2
      rw [h2]
      calc t ^ n = (1 + (∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) + t ^ n) -
              (1 + ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) := by ring
        _ = -1 - (1 + ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i) := by
              rw [hpow]
        _ = -(1 + 1) - ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i := by
              ring
    let qSum : Poly (ZMod (2 ^ e)) n :=
      ∑ i ∈ Finset.Ico 1 n, constPoly ((Nat.choose n i / 2 : ℕ) : ZMod (2 ^ e)) * t ^ (i - 1)
    have hmid2 : ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : Poly (ZMod (2 ^ e)) n) * t ^ i =
        constPoly (2 : ZMod (2 ^ e)) * (t * qSum) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ⟨h1, hlt⟩ := Finset.mem_Ico.mp hi
      have hdvd : 2 ∣ Nat.choose n i := two_dvd_choose_two_pow m i h1 hlt
      have hch : (Nat.choose n i : Poly (ZMod (2 ^ e)) n) =
          constPoly (2 : ZMod (2 ^ e)) * constPoly ((Nat.choose n i / 2 : ℕ) : ZMod (2 ^ e)) := by
        rw [← constPoly_eq_natCast, ← constPoly_mul_const]
        congr 1; exact_mod_cast (by
          rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
            ← Nat.cast_mul, Nat.mul_div_cancel' hdvd] :
          (Nat.choose n i : ZMod (2 ^ e)) = (2 : ZMod (2 ^ e)) * ((Nat.choose n i / 2 : ℕ) : ZMod (2 ^ e)))
      rw [hch, show t ^ i = t * t ^ (i - 1) by rw [← pow_succ', Nat.sub_add_cancel h1]]
      ring
    have htn2 : t ^ n = constPoly (2 : ZMod (2 ^ e)) * (constPoly (-1 : ZMod (2 ^ e)) + t * (-qSum)) := by
      rw [htn, hmid2, constPoly_neg, show constPoly (1 : ZMod (2 ^ e)) = (1 : Poly (ZMod (2 ^ e)) n) by
        ext i; simp [constPoly]]; ring
    have ht_nilp : IsNilpotent t := by
      refine ⟨n * e, ?_⟩
      have h2e : (constPoly (2 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) ^ e = 0 := by
        rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl, constPoly_eq_natCast,
          ← Nat.cast_pow]
        have hzero : ((2 ^ e : ℕ) : ZMod (2 ^ e)) = 0 := ZMod.natCast_self (2 ^ e)
        rw [← constPoly_eq_natCast, hzero]; ext i; simp [constPoly]
      rw [pow_mul, htn2, mul_pow, h2e, zero_mul]
    refine ⟨constPoly (-1 : ZMod (2 ^ e)) + t * (-qSum), ?_, htn2⟩
    refine isUnit_constPoly_add_nilpotent ?_ ((Commute.all (-qSum) t).isNilpotent_mul_left ht_nilp |> fun h => by
      simpa [mul_comm] using h)
    exact IsUnit.neg isUnit_one
  obtain ⟨w₀, hw₀, htn_w₀⟩ := htn_eq
  obtain ⟨w₀u, hw₀u⟩ := hw₀
  have htwo_eq : constPoly (2 : ZMod (2 ^ e)) = t ^ n * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) := by
    rw [htn_w₀, mul_assoc, ← hw₀u, w₀u.mul_inv, mul_one]
  -- Expand `u` in the basis `{1, t, ..., t^(n-1)}` using `X = t + 1`.
  let c : Fin n → ZMod (2 ^ e) := fun i =>
    ∑ j : Fin n, if i.val ≤ j.val then (Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j else 0
  have hu_basis : u = ∑ i : Fin n, constPoly (c i) * t ^ i.val := by
    have hu_x : u = ∑ j : Fin n, constPoly (u.coeff j) * x ^ j.val := by
      conv_lhs =>
        rw [show u = ∑ j : Fin n, constPoly (u.coeff j) * monoPoly j.val by
          ext k; rw [Poly.sum_coeff, Finset.sum_eq_single k]
          · rw [constPoly_mul]; simp [monoPoly]
          · intro j _ hj; rw [constPoly_mul]; simp [monoPoly, show k.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h]
      exact Finset.sum_congr rfl fun j _ => by rw [monoPoly_pow j.val j.isLt]
    rw [hu_x]
    have hstep : ∑ j : Fin n, constPoly (u.coeff j) * x ^ j.val =
        ∑ j : Fin n, ∑ i : Fin n,
          constPoly (if i.val ≤ j.val then (Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j else 0) *
            t ^ i.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx_eq, add_pow, Finset.mul_sum]
      have hrange : ∑ i ∈ Finset.range (j.val + 1),
          constPoly (u.coeff j) * (t ^ i * 1 ^ (j.val - i) * (Nat.choose j.val i : Poly (ZMod (2 ^ e)) n)) =
          ∑ i : Fin n, if i.val ≤ j.val then
            constPoly ((Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j) * t ^ i.val else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i, by have := Finset.mem_range.mp hi; omega⟩)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change i ≤ j.val; have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun i hi => ⟨i.val, Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega), rfl⟩)
          (fun i _ => by
            rw [one_pow, mul_one, ← constPoly_eq_natCast, constPoly_mul_const]; ring)
      rw [hrange]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hle : i.val ≤ j.val
        · rw [ite_eq_left hle, ite_eq_left hle]
        · rw [ite_eq_right hle, ite_eq_right hle]
          have hz : (constPoly (0 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) = 0 := by ext r; simp [constPoly]
          rw [hz, zero_mul]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    change ∑ j : Fin n, constPoly (if i.val ≤ j.val then (Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j else 0) =
      constPoly (∑ j : Fin n, if i.val ≤ j.val then (Nat.choose j.val i.val : ZMod (2 ^ e)) * u.coeff j else 0)
    have hsum_const : ∀ s : Finset (Fin n), ∀ g : Fin n → ZMod (2 ^ e),
        ∑ j ∈ s, (constPoly (g j) : Poly (ZMod (2 ^ e)) n) = constPoly (∑ j ∈ s, g j) := by
      intro s g; induction s using Finset.induction_on with
      | empty => ext r; simp [constPoly]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, constPoly_add]
    exact hsum_const Finset.univ _
  -- Not all `c i` are even; otherwise `u` would have all even coefficients.
  have hnot_all_even : ∃ i : Fin n, (c i).val % 2 = 1 := by
    by_contra hall; push Not at hall
    obtain ⟨j, hj⟩ := hodd
    have hcoeff_even : (u.coeff j).val % 2 = 0 := by
      have hu2 : u = constPoly (2 : ZMod (2 ^ e)) *
          ∑ i : Fin n, constPoly (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) * t ^ i.val := by
        rw [hu_basis, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hci_even : 2 ∣ (c i).val := by have := hall i; have := (c i).val_lt; omega
        rw [← mul_assoc, ← constPoly_mul_const]
        congr 2
        have hci_eq : (2 : ZMod (2 ^ e)) * (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) = c i := by
          rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
            ← Nat.cast_mul, Nat.mul_div_cancel' hci_even, ZMod.natCast_zmod_val]
        exact hci_eq.symm
      have hcoeff_eq : u.coeff j =
          ((2 : ℕ) : ZMod (2 ^ e)) * ((∑ i : Fin n, constPoly (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) * t ^ i.val).coeff j) := by
        have h := congrArg (fun p : Poly (ZMod (2 ^ e)) n => p.coeff j) hu2
        rw [constPoly_mul] at h
        exact h
      rw [hcoeff_eq]
      by_cases he1 : e = 1
      · subst he1
        have h2z : ((2 : ℕ) : ZMod (2 ^ 1)) = 0 := by decide
        rw [h2z, zero_mul]; simp
      · have h2lt : 2 < 2 ^ e :=
          calc 2 < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        have h2val : (((2 : ℕ) : ZMod (2 ^ e)).val) = 2 := ZMod.val_natCast_of_lt h2lt
        rw [ZMod.val_mul, h2val]
        exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (dvd_pow_self 2 (by omega))).mpr (dvd_mul_right 2 _))
    omega
  -- Pick the smallest index `k` with `c k` odd and factor `u = t ^ k * unit`.
  let oddSet : Finset (Fin n) := Finset.univ.filter fun i => (c i).val % 2 = 1
  have hne : oddSet.Nonempty := let ⟨i, hi⟩ := hnot_all_even; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k : Fin n := oddSet.min' hne
  have hk_odd : (c k).val % 2 = 1 := (Finset.mem_filter.mp (Finset.min'_mem oddSet hne)).2
  have hk_min : ∀ i : Fin n, i < k → (c i).val % 2 = 0 := fun i hi => by
    have hnmem : i ∉ oddSet := fun hmem => not_le_of_gt hi (Finset.min'_le oddSet i hmem)
    have := (c i).val_lt; simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnmem; omega
  let low : Poly (ZMod (2 ^ e)) n :=
    ∑ i ∈ Finset.univ.filter (· < k), constPoly (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) * t ^ i.val
  let high : Poly (ZMod (2 ^ e)) n :=
    ∑ i ∈ Finset.univ.filter (k < ·), constPoly (c i) * t ^ (i.val - k.val - 1)
  have hu_factor : u = t ^ k.val * (constPoly (c k) + t * (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low + high)) := by
    have hsplit_u : u =
        (∑ i ∈ Finset.univ.filter (· < k), constPoly (c i) * t ^ i.val) +
          constPoly (c k) * t ^ k.val +
          (∑ i ∈ Finset.univ.filter (k < ·), constPoly (c i) * t ^ i.val) := by
      rw [hu_basis]
      have hpart : (Finset.univ : Finset (Fin n)) =
          insert k (Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_filter, true_and, true_iff]; exact lt_trichotomy i k |> fun h =>
            h.elim (Or.inr ∘ Or.inl) (fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr))
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 =>
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]; ring
    have hlow : (∑ i ∈ Finset.univ.filter (· < k), constPoly (c i) * t ^ i.val) =
        t ^ k.val * (t * (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low)) := by
      have hlow1 : (∑ i ∈ Finset.univ.filter (· < k), constPoly (c i) * t ^ i.val) =
          constPoly (2 : ZMod (2 ^ e)) * low := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        have hdvd : 2 ∣ (c i).val := Nat.dvd_of_mod_eq_zero (hk_min i (Finset.mem_filter.mp hi).2)
        rw [← mul_assoc, ← constPoly_mul_const]; congr 2
        have hci_eq : (2 : ZMod (2 ^ e)) * (((c i).val / 2 : ℕ) : ZMod (2 ^ e)) = c i := by
          rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl,
            ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
        exact hci_eq.symm
      rw [hlow1, htwo_eq]
      have hpow_split : t ^ n = t ^ k.val * (t * t ^ (n - k.val - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; have := k.isLt; omega
      rw [hpow_split]; ring
    have hhigh : (∑ i ∈ Finset.univ.filter (k < ·), constPoly (c i) * t ^ i.val) =
        t ^ k.val * (t * high) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : k.val < i.val := (Finset.mem_filter.mp hi).2
      rw [show t ^ i.val = t ^ k.val * (t * t ^ (i.val - k.val - 1)) by
        rw [← pow_succ', ← pow_add]; congr 1; omega]; ring
    rw [hsplit_u, hlow, hhigh]; ring
  have ht_nilp : IsNilpotent t := by
    refine ⟨n * e, ?_⟩
    have h2e : (constPoly (2 : ZMod (2 ^ e)) : Poly (ZMod (2 ^ e)) n) ^ e = 0 := by
      rw [show (2 : ZMod (2 ^ e)) = ((2 : ℕ) : ZMod (2 ^ e)) from rfl, constPoly_eq_natCast,
        ← Nat.cast_pow]
      have hzero : ((2 ^ e : ℕ) : ZMod (2 ^ e)) = 0 := ZMod.natCast_self (2 ^ e)
      rw [← constPoly_eq_natCast, hzero]; ext i; simp [constPoly]
    rw [pow_mul, htn_w₀, mul_pow, h2e, zero_mul]
  obtain ⟨wu, hwu⟩ := isUnit_constPoly_add_nilpotent
    (isUnit_zmod_two_pow_of_odd hk_odd)
    ((Commute.all (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low + high) t).isNilpotent_mul_left ht_nilp
      |> fun h => by simpa [mul_comm] using h)
  refine ⟨((wu⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * (t ^ (n - k.val) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n)), ?_⟩
  have hwu' : constPoly (c k) + t * (t ^ (n - k.val - 1) * ((w₀u⁻¹ : _ˣ) : Poly (ZMod (2 ^ e)) n) * low + high) =
      (wu : Poly (ZMod (2 ^ e)) n) := by
    rw [hwu]; ring
  rw [hu_factor, hwu', mul_assoc (t ^ k.val), ← mul_assoc (wu : Poly (ZMod (2 ^ e)) n),
    wu.mul_inv, one_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' k.isLt.le, ← htwo_eq]

/-- Unconditional ideal floor in Kopis rings. For `n = 2 ^ m` (`m ≥ 1`), `q = 2 ^ e`, and
any `Δ ∈ R_q` with a coefficient not divisible by `2 ^ (v + 1)`, the principal ideal `Δ * R_q`
contains `2 ^ (v + 1) * R_q`. -/
private theorem two_pow_succ_mul_mem_ideal_of_not_dvd {m e v : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (Δ : Poly (ZMod (2 ^ e)) (2 ^ m))
    (hndvd : ∃ j : Fin (2 ^ m), ¬ (2 ^ (v + 1) ∣ (Δ.coeff j).val)) (_hv : v < e) :
    ∀ r : Poly (ZMod (2 ^ e)) (2 ^ m),
      ∃ a : Poly (ZMod (2 ^ e)) (2 ^ m), a * Δ = constPoly ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ e)) * r := by
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (Nat.two_pow_pos m)⟩
  let badExp : Finset ℕ := (Finset.range (v + 1)).filter fun w =>
    ∃ j : Fin (2 ^ m), ¬ (2 ^ (w + 1) ∣ (Δ.coeff j).val)
  have hv_mem : v ∈ badExp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self v), hndvd⟩
  have hne : badExp.Nonempty := ⟨v, hv_mem⟩
  let v' := badExp.min' hne
  have hv'_mem := Finset.mem_filter.mp (Finset.min'_mem badExp hne)
  have hv'_le : v' ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv'_mem.1)
  have hv'_dvd : ∀ j : Fin (2 ^ m), 2 ^ v' ∣ (Δ.coeff j).val := by
    intro j
    by_cases hv0 : v' = 0
    · simp [hv0]
    · have hnmem : v' - 1 ∉ badExp := fun h => not_le_of_gt (Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos)
        (Finset.min'_le badExp (v' - 1) h)
      have hall : ∀ j : Fin (2 ^ m), 2 ^ ((v' - 1) + 1) ∣ (Δ.coeff j).val := by
        by_contra h; push Not at h
        exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)
      simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)] using hall j
  let u : Poly (ZMod (2 ^ e)) (2 ^ m) := ⟨fun j => (((Δ.coeff j).val / 2 ^ v' : ℕ) : ZMod (2 ^ e))⟩
  have hΔ_eq : Δ = constPoly ((2 ^ v' : ℕ) : ZMod (2 ^ e)) * u := by
    ext j; rw [constPoly_mul]; dsimp only [u]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hv'_dvd j), ZMod.natCast_zmod_val]
  have hu_odd : ∃ j : Fin (2 ^ m), (u.coeff j).val % 2 = 1 := by
    obtain ⟨j, hj⟩ := hv'_mem.2
    have hq_lt : (Δ.coeff j).val / 2 ^ v' < 2 ^ e :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Δ.coeff j).val_lt
    have hnot2 : ¬ 2 ∣ (Δ.coeff j).val / 2 ^ v' := fun ⟨q, hq⟩ => hj <| by
      rw [Nat.pow_succ]; exact ⟨q, by rw [← Nat.mul_div_cancel' (hv'_dvd j), hq, mul_assoc]⟩
    refine ⟨j, ?_⟩
    change (((Δ.coeff j).val / 2 ^ v' : ℕ) : ZMod (2 ^ e)).val % 2 = 1
    rw [ZMod.val_natCast_of_lt hq_lt]; omega
  obtain ⟨z, hz⟩ := isUnit_two_pow_negacyclic_of_not_even hm he u hu_odd
  intro r
  refine ⟨constPoly ((2 ^ (v - v') : ℕ) : ZMod (2 ^ e)) * z * r, ?_⟩
  rw [hΔ_eq, show constPoly ((2 ^ (v - v') : ℕ) : ZMod (2 ^ e)) * z * r *
      (constPoly ((2 ^ v' : ℕ) : ZMod (2 ^ e)) * u) =
      constPoly ((2 ^ (v - v') : ℕ) : ZMod (2 ^ e)) * constPoly ((2 ^ v' : ℕ) : ZMod (2 ^ e)) *
        (u * z) * r by ring,
    hz, ← constPoly_mul_const, ← constPoly_mul_const]
  congr 2; push_cast
  rw [← pow_add, ← pow_succ]
  congr 1; omega

/-- Cardinality lower bound on any ideal of `Poly (ZMod (2 ^ e)) (2 ^ m)` containing
`2 ^ (v + 1) * R`. -/
private theorem card_ideal_ge_of_contains_two_pow {m e v : ℕ} (hv : v + 1 ≤ e)
    (Δ : Poly (ZMod (2 ^ e)) (2 ^ m))
    (hcontains : ∀ r : Poly (ZMod (2 ^ e)) (2 ^ m),
      ∃ a : Poly (ZMod (2 ^ e)) (2 ^ m),
        a * Δ = constPoly ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ e)) * r) :
    2 ^ ((e - (v + 1)) * 2 ^ m) ≤
      (Finset.univ.image fun a : Poly (ZMod (2 ^ e)) (2 ^ m) => a * Δ).card := by
  have : NeZero (2 ^ m) := ⟨Nat.ne_of_gt (Nat.two_pow_pos m)⟩
  let φ : (Fin (2 ^ m) → Fin (2 ^ (e - (v + 1)))) → Poly (ZMod (2 ^ e)) (2 ^ m) :=
    fun g => constPoly ((2 ^ (v + 1) : ℕ) : ZMod (2 ^ e)) * ⟨fun j => ((g j).val : ZMod (2 ^ e))⟩
  have hinj : Function.Injective φ := by
    intro g₁ g₂ h; funext j
    have hc := congrArg (fun f : Poly (ZMod (2 ^ e)) (2 ^ m) => f.coeff j) h
    simp only [φ, constPoly_mul, ← Nat.cast_mul] at hc
    have hlt (x : Fin (2 ^ (e - (v + 1)))) : 2 ^ (v + 1) * x.val < 2 ^ e :=
      calc 2 ^ (v + 1) * x.val < 2 ^ (v + 1) * 2 ^ (e - (v + 1)) :=
            Nat.mul_lt_mul_of_pos_left x.isLt (Nat.two_pow_pos _)
        _ = 2 ^ e := by rw [← Nat.pow_add, Nat.add_sub_cancel' hv]
    have hv' := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (hlt (g₁ j)), ZMod.val_natCast_of_lt (hlt (g₂ j))] at hv'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hv')
  have hsub : Finset.univ.image φ ⊆
      Finset.univ.image fun a : Poly (ZMod (2 ^ e)) (2 ^ m) => a * Δ := by
    intro y hy
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a, ha⟩ := hcontains ⟨fun j => ((g j).val : ZMod (2 ^ e))⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩
  calc 2 ^ ((e - (v + 1)) * 2 ^ m)
      = Fintype.card (Fin (2 ^ m) → Fin (2 ^ (e - (v + 1)))) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul]
    _ = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (Finset.univ.image fun a : Poly (ZMod (2 ^ e)) (2 ^ m) => a * Δ).card :=
          Finset.card_le_card hsub

/-- For any finite additive group homomorphism `f : G →+ G`, every element in its image has the
same fiber size, so the preimage of any set `S` has cardinality at most
`S.card * |G| / |image f|`. -/
private theorem card_preimage_mul_image_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G →+ G) (S : Finset G) :
    (Finset.univ.filter fun a : G => f a ∈ S).card * (Finset.univ.image f).card ≤
      S.card * Fintype.card G := by
  have hfiber : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun a : G => f a = y).card = (Finset.univ.filter fun a : G => f a = 0).card := by
    intro y hy
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun a _ => a - a₀) ?_ ?_ ?_
    · intro a ha; simp [Finset.mem_filter.mp ha |>.2]
    · intro a₁ _ a₂ _ h; exact sub_left_inj.mp h
    · intro b hb; exact ⟨b + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hb).2, zero_add]⟩, add_sub_cancel_right b a₀⟩
  have hker_mul : (Finset.univ.filter fun a : G => f a = 0).card * (Finset.univ.image f).card =
      Fintype.card G := by
    rw [← Finset.card_univ (α := G)]
    have hpart : ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun a : G => f a = y).card =
        (Finset.univ : Finset G).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext a; simp
      · intro y₁ _ y₂ _ hne; exact Finset.disjoint_left.mpr fun a h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpre : (Finset.univ.filter fun a : G => f a ∈ S).card ≤
      S.card * (Finset.univ.filter fun a : G => f a = 0).card := by
    calc (Finset.univ.filter fun a : G => f a ∈ S).card
        = ((S ∩ Finset.univ.image f).biUnion fun y => Finset.univ.filter fun a : G => f a = y).card := by
            congr 1; ext a; simp [Finset.mem_biUnion, Finset.mem_inter]
      _ ≤ ∑ y ∈ S ∩ Finset.univ.image f, (Finset.univ.filter fun a : G => f a = y).card :=
            Finset.card_biUnion_le
      _ = (S ∩ Finset.univ.image f).card * (Finset.univ.filter fun a : G => f a = 0).card := by
            rw [Finset.sum_congr rfl fun y hy => hfiber y (Finset.mem_inter.mp hy).2,
              Finset.sum_const, smul_eq_mul]
      _ ≤ S.card * (Finset.univ.filter fun a : G => f a = 0).card :=
            Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_left)
  calc (Finset.univ.filter fun a : G => f a ∈ S).card * (Finset.univ.image f).card
      ≤ (S.card * (Finset.univ.filter fun a : G => f a = 0).card) * (Finset.univ.image f).card :=
          Nat.mul_le_mul_right _ hpre
    _ = S.card * Fintype.card G := by rw [mul_assoc, hker_mul]

end NegacyclicIdeal

/-! ## Unconditional Kopis collision weight bounds -/

section KopisCollWeight

/-- Idealized Kopis key-generation distribution: sample a uniform matrix `A ← U(R_q^{ℓ×ℓ})` and an
independent secret `s ← cbdSecretPMF P`, returning `(pkeKeyGenFromSamples P A s, s)`. -/
noncomputable def kopisKeyGenPMF (P : XiphosParams) :
    PMF (PkePublicKey P × VecR (ZMod P.q) P.n P.ℓ) :=
  (uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
    (cbdSecretPMF P).map fun s => (pkeKeyGenFromSamples P A s, s)

/-- Small-difference coefficient set, the image of `[-(2 ^ P.shiftQP - 1), 2 ^ P.shiftQP - 1]` in
`ZMod P.q`, containing every `y - x` with `compressToRpCoeff P x = compressToRpCoeff P y`. -/
private def smallDiffCoeffs (P : XiphosParams) : Finset (ZMod P.q) :=
  (Finset.range (2 ^ (P.shiftQP + 1) - 1)).image fun (k : ℕ) =>
    (((k : ℤ) - ((2 ^ P.shiftQP : ℕ) : ℤ) + 1 : ℤ) : ZMod P.q)

/-- The small-difference coefficient set has cardinality at most `2 ^ (P.shiftQP + 1)`. -/
private theorem card_smallDiffCoeffs_le (P : XiphosParams) :
    (smallDiffCoeffs P).card ≤ 2 ^ (P.shiftQP + 1) := by
  calc (smallDiffCoeffs P).card
      ≤ (Finset.range (2 ^ (P.shiftQP + 1) - 1)).card := Finset.card_image_le
    _ = 2 ^ (P.shiftQP + 1) - 1 := Finset.card_range _
    _ ≤ 2 ^ (P.shiftQP + 1) := Nat.sub_le _ _

/-- Two coefficients with equal `compressToRpCoeff` output differ by an element of
`smallDiffCoeffs P`. -/
private theorem sub_mem_smallDiffCoeffs_of_compress_eq (P : XiphosParams) {x y : ZMod P.q}
    (h : compressToRpCoeff P x = compressToRpCoeff P y) :
    y - x ∈ smallDiffCoeffs P := by
  have hsc := congrArg (scaleUpCoeff P) h
  rw [scaleUpCoeff_compressToRpCoeff, scaleUpCoeff_compressToRpCoeff] at hsc
  have hdiff : y - x = ((compressToRpErr P x - compressToRpErr P y : ℤ) : ZMod P.q) := by
    rw [Int.cast_sub]
    have hx := eq_sub_of_add_eq hsc.symm
    calc y - x = (x + (compressToRpErr P x : ZMod P.q) - (compressToRpErr P y : ZMod P.q)) - x := by
          rw [← hx]
      _ = (compressToRpErr P x : ZMod P.q) - (compressToRpErr P y : ZMod P.q) := by ring
  have ⟨hxlo, hxhi⟩ := compressToRpErr_bounds P x
  have ⟨hylo, hyhi⟩ := compressToRpErr_bounds P y
  have hpow : (2 * P.h1 : ℤ) = ((2 ^ P.shiftQP : ℕ) : ℤ) := by
    exact_mod_cast P.two_pow_shiftQP_eq_two_mul_h1.symm
  have hpow2 : (2 ^ (P.shiftQP + 1) : ℤ) = 2 * ((2 ^ P.shiftQP : ℕ) : ℤ) := by
    exact_mod_cast (by rw [Nat.pow_succ, Nat.mul_comm] : 2 ^ (P.shiftQP + 1) = 2 * 2 ^ P.shiftQP)
  set d : ℤ := compressToRpErr P x - compressToRpErr P y
  have hlo : -((2 ^ P.shiftQP : ℕ) : ℤ) + 1 ≤ d := by linarith
  have hhi : d ≤ ((2 ^ P.shiftQP : ℕ) : ℤ) - 1 := by linarith
  let k : ℕ := (d + ((2 ^ P.shiftQP : ℕ) : ℤ) - 1).toNat
  have hk_cast : (k : ℤ) = d + ((2 ^ P.shiftQP : ℕ) : ℤ) - 1 := Int.toNat_of_nonneg (by linarith)
  have hk_lt : k < 2 ^ (P.shiftQP + 1) - 1 := by
    have h1 : (k : ℤ) < ((2 ^ (P.shiftQP + 1) : ℕ) : ℤ) - 1 := by
      have hp : ((2 ^ (P.shiftQP + 1) : ℕ) : ℤ) = 2 * ((2 ^ P.shiftQP : ℕ) : ℤ) := by exact_mod_cast hpow2
      linarith
    have hpos : 1 ≤ 2 ^ (P.shiftQP + 1) := Nat.one_le_two_pow
    exact_mod_cast (by omega : (k : ℤ) < ((2 ^ (P.shiftQP + 1) - 1 : ℕ) : ℤ))
  have hk_eq : (k : ℤ) - ((2 ^ P.shiftQP : ℕ) : ℤ) + 1 = d := by linarith
  rw [hdiff]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, by rw [hk_eq]⟩

/-- Small-difference polynomial set in `PolyQ P` of cardinality at most
`2 ^ ((shiftQP + 1) * n)`. -/
private def smallDiffPolys (P : XiphosParams) : Finset (PolyQ P) :=
  (Fintype.piFinset fun _ : Fin P.n => smallDiffCoeffs P).image Poly.mk

/-- The small-difference polynomial set has cardinality at most `2 ^ ((P.shiftQP + 1) * P.n)`. -/
private theorem card_smallDiffPolys_le (P : XiphosParams) :
    (smallDiffPolys P).card ≤ 2 ^ ((P.shiftQP + 1) * P.n) := by
  calc (smallDiffPolys P).card
      ≤ (Fintype.piFinset fun _ : Fin P.n => smallDiffCoeffs P).card := Finset.card_image_le
    _ = ∏ _ : Fin P.n, (smallDiffCoeffs P).card := Fintype.card_piFinset _
    _ = (smallDiffCoeffs P).card ^ P.n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (2 ^ (P.shiftQP + 1)) ^ P.n := Nat.pow_le_pow_left (card_smallDiffCoeffs_le P) _
    _ = 2 ^ ((P.shiftQP + 1) * P.n) := (Nat.pow_mul 2 _ _).symm

/-- Two polynomials with equal `compressToRpPoly` output differ by an element of
`smallDiffPolys P`. -/
private theorem sub_mem_smallDiffPolys_of_compress_eq (P : XiphosParams) {f g : PolyQ P}
    (h : compressToRpPoly P f = compressToRpPoly P g) :
    g - f ∈ smallDiffPolys P := by
  refine Finset.mem_image.mpr ⟨(g - f).coeff, Fintype.mem_piFinset.mpr fun k => ?_, rfl⟩
  exact sub_mem_smallDiffCoeffs_of_compress_eq P (congrArg (fun p => p.coeff k) h)

/-- Transfers `card_ideal_ge_of_contains_two_pow` along `n = 2 ^ m` and `q = 2 ^ e` for any `Δ`
not divisible by `2 ^ (v + 1)`. -/
private theorem card_ideal_ge_of_not_dvd_eq {n q m e v : ℕ} [NeZero q]
    (hm : 1 ≤ m) (he : 1 ≤ e) (hv : v < e) (hn : n = 2 ^ m) (hq : q = 2 ^ e)
    (Δ : Poly (ZMod q) n) (hndvd : ∃ k : Fin n, ¬ (2 ^ (v + 1) ∣ (Δ.coeff k).val)) :
    2 ^ ((e - (v + 1)) * n) ≤ (Finset.univ.image fun a : Poly (ZMod q) n => a * Δ).card := by
  subst hn; subst hq
  exact card_ideal_ge_of_contains_two_pow (by omega) Δ
    (two_pow_succ_mul_mem_ideal_of_not_dvd hm he Δ hndvd hv)

/-- Single-row collision probability bound for fixed `Δ = s'₁ - s'₂` whose `j`-th coordinate is
not divisible by `2 ^ (v + 1)`. -/
private theorem uniform_row_compress_coll_le (P : XiphosParams) {m v : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    {u₁ u₂ : VecR (ZMod P.q) P.n P.ℓ} (j : Fin P.ℓ)
    (hndvd : ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ ((u₁ j - u₂ j).coeff k).val)) :
    ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
      decide (compressToRpPoly P (vecDot row u₁) = compressToRpPoly P (vecDot row u₂))) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹ := by
  let Δ := u₁ j - u₂ j
  have hv_lt_q : v < P.logQ := by have := P.hlogP_lt_logQ; omega
  have he : 1 ≤ P.logQ := by omega
  have hcard_ideal : 2 ^ ((P.logQ - (v + 1)) * P.n) ≤
      (Finset.univ.image fun a : PolyQ P => a * Δ).card :=
    card_ideal_ge_of_not_dvd_eq hm he hv_lt_q hn rfl Δ hndvd
  -- For any fixed entries at `k ≠ j`, varying `row j` yields the same bound.
  have hfixed : ∀ row₀ : VecR (ZMod P.q) P.n P.ℓ,
      ((uniform (PolyQ P)).map fun a =>
        decide (compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
          compressToRpPoly P (vecDot (Function.update row₀ j a) u₂))) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹ := by
    intro row₀
    let off : PolyQ P := ∑ k ∈ Finset.univ.erase j, row₀ k * (u₁ k - u₂ k)
    let S : Finset (PolyQ P) := (smallDiffPolys P).image fun s => s - off
    let mulΔ : PolyQ P →+ PolyQ P := AddMonoidHom.mk' (fun a => a * Δ) (fun a b => add_mul a b Δ)
    have hsub : Finset.univ.filter (fun a : PolyQ P =>
        compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
          compressToRpPoly P (vecDot (Function.update row₀ j a) u₂)) ⊆
        Finset.univ.filter (fun a : PolyQ P => mulΔ a ∈ S) := by
      intro a ha
      have heq := (Finset.mem_filter.mp ha).2
      have hsmall := sub_mem_smallDiffPolys_of_compress_eq P heq.symm
      have hdot : vecDot (Function.update row₀ j a) u₁ - vecDot (Function.update row₀ j a) u₂ =
          a * Δ + off := by
        rw [← vecDot_sub_right]
        unfold vecDot
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl
      rw [hdot] at hsmall
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact Finset.mem_image.mpr ⟨a * Δ + off, hsmall, by change a * Δ + off - off = a * Δ; abel⟩
    have hcnt_mul := card_preimage_mul_image_le mulΔ S
    have hcard_S : S.card ≤ 2 ^ ((P.shiftQP + 1) * P.n) :=
      Finset.card_image_le.trans (card_smallDiffPolys_le P)
    have hpow_rel : 2 ^ ((P.shiftQP + 1) * P.n) * 2 ^ ((P.logP - v - 2) * P.n) ≤
        2 ^ ((P.logQ - (v + 1)) * P.n) := by
      rw [← Nat.pow_add, ← Nat.add_mul]
      refine Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right P.n ?_)
      have hplt := P.hlogP_lt_logQ
      unfold XiphosParams.shiftQP; omega
    have hnat_bound :
        (Finset.univ.filter fun a : PolyQ P =>
          compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
            compressToRpPoly P (vecDot (Function.update row₀ j a) u₂)).card *
          2 ^ ((P.logP - v - 2) * P.n) ≤ Fintype.card (PolyQ P) := by
      have h1 : (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
          2 ^ ((P.logQ - (v + 1)) * P.n) ≤ 2 ^ ((P.shiftQP + 1) * P.n) * Fintype.card (PolyQ P) :=
        calc (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
              2 ^ ((P.logQ - (v + 1)) * P.n)
            ≤ (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
                (Finset.univ.image mulΔ).card := Nat.mul_le_mul_left _ hcard_ideal
          _ ≤ S.card * Fintype.card (PolyQ P) := hcnt_mul
          _ ≤ 2 ^ ((P.shiftQP + 1) * P.n) * Fintype.card (PolyQ P) :=
                Nat.mul_le_mul_right _ hcard_S
      have h2 : (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
          2 ^ ((P.logP - v - 2) * P.n) * 2 ^ ((P.shiftQP + 1) * P.n) ≤
          Fintype.card (PolyQ P) * 2 ^ ((P.shiftQP + 1) * P.n) :=
        calc _ = (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
                  (2 ^ ((P.shiftQP + 1) * P.n) * 2 ^ ((P.logP - v - 2) * P.n)) := by ring
          _ ≤ (Finset.univ.filter fun a : PolyQ P => mulΔ a ∈ S).card *
                2 ^ ((P.logQ - (v + 1)) * P.n) := Nat.mul_le_mul_left _ hpow_rel
          _ ≤ 2 ^ ((P.shiftQP + 1) * P.n) * Fintype.card (PolyQ P) := h1
          _ = Fintype.card (PolyQ P) * 2 ^ ((P.shiftQP + 1) * P.n) := by ring
      exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
        (Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos _))
    rw [PMF.map_apply, tsum_fintype]
    have hsum_eq :
        ∑ a : PolyQ P, (if true = decide (compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
            compressToRpPoly P (vecDot (Function.update row₀ j a) u₂)) then uniform (PolyQ P) a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : PolyQ P =>
            compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
              compressToRpPoly P (vecDot (Function.update row₀ j a) u₂)),
            (Fintype.card (PolyQ P) : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hpa : compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
          compressToRpPoly P (vecDot (Function.update row₀ j a) u₂)
      · rw [ite_eq_left (by simp [hpa]), ite_eq_left hpa, uniform_apply]
      · rw [ite_eq_right (by simp [hpa]), ite_eq_right hpa]
    refine ((Finset.sum_congr rfl fun a _ => by convert rfl).trans hsum_eq).trans_le ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul
      (Or.inl (by exact_mod_cast Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le
        (Or.inl (by exact_mod_cast (Nat.two_pow_pos _).ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    exact_mod_cast hnat_bound
  have hupd := uniform_update_eq (α := PolyQ P) j
  rw [show ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row =>
      decide (compressToRpPoly P (vecDot row u₁) = compressToRpPoly P (vecDot row u₂))) =
      ((uniform (VecR (ZMod P.q) P.n P.ℓ)).bind fun row₀ =>
        (uniform (PolyQ P)).map fun a =>
          decide (compressToRpPoly P (vecDot (Function.update row₀ j a) u₁) =
            compressToRpPoly P (vecDot (Function.update row₀ j a) u₂))) by
    conv_lhs => rw [← hupd]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]]
  exact pmf_bind_true_le _ _ _ fun row₀ _ => hfixed row₀

/-- Joint matrix collision probability across `ℓ` independent uniform rows of `A`. -/
private theorem uniform_mat_compress_coll_le (P : XiphosParams) {m v : ℕ}
    (hm : 1 ≤ m) (hn : P.n = 2 ^ m) (hv : v + 2 ≤ P.logP)
    {u₁ u₂ : VecR (ZMod P.q) P.n P.ℓ} (j : Fin P.ℓ)
    (hndvd : ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ ((u₁ j - u₂ j).coeff k).val)) :
    ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
      decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true ≤
        ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
  let pRow : ℝ≥0∞ := ((2 ^ ((P.logP - v - 2) * P.n) : ℕ) : ℝ≥0∞)⁻¹
  let goodRow (row : VecR (ZMod P.q) P.n P.ℓ) : Prop :=
    compressToRpPoly P (vecDot row u₁) = compressToRpPoly P (vecDot row u₂)
  have hrow : ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row => decide (goodRow row)) true ≤ pRow :=
    uniform_row_compress_coll_le P hm hn hv j hndvd
  have hprod : ∀ k : ℕ,
      ((uniform (Fin k → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
        decide (∀ i : Fin k, goodRow (rows i))) true ≤ pRow ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact PMF.coe_le_one _ true
    | succ k ih =>
      have heq : ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
          decide (∀ i : Fin (k + 1), goodRow (rows i))) true =
          ((uniform (Fin k → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
            decide (∀ i : Fin k, goodRow (rows i))) true *
          ((uniform (VecR (ZMod P.q) P.n P.ℓ)).map fun row => decide (goodRow row)) true := by
        have hsplit := congrArg (fun μ => (μ.map fun p =>
          decide ((∀ i : Fin k, goodRow (p.1 i)) ∧ goodRow p.2)) true)
          (uniform_fin_succ_split (M := k) (α := VecR (ZMod P.q) P.n P.ℓ))
        simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at hsplit
        have hiff : ∀ rows : Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ,
            (∀ i : Fin (k + 1), goodRow (rows i)) ↔
              (∀ i : Fin k, goodRow (Fin.init rows i)) ∧ goodRow (rows (Fin.last k)) :=
          fun rows => ⟨fun h => ⟨fun i => h i.castSucc, h (Fin.last k)⟩,
            fun ⟨h1, h2⟩ i => Fin.lastCases h2 h1 i⟩
        rw [show ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
              decide (∀ i : Fin (k + 1), goodRow (rows i))) true =
            ((uniform (Fin (k + 1) → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
              decide ((∀ i : Fin k, goodRow (Fin.init rows i)) ∧ goodRow (rows (Fin.last k)))) true
          by congr 1; exact congrArg _ (funext fun rows => by simp [hiff rows]), hsplit]
        rw [PMF.bind_apply, PMF.map_apply, PMF.map_apply]
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun rows => ?_
        by_cases hr : ∀ i : Fin k, goodRow (rows i)
        · simp [hr]
        · simp [hr, PMF.map_apply]
      rw [heq, pow_succ]
      exact mul_le_mul' ih hrow
  have hiff_mat : ∀ A : MatR (ZMod P.q) P.n P.ℓ,
      (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂)) ↔
        ∀ i : Fin P.ℓ, goodRow (A i) :=
    fun A => ⟨fun h i => congrArg (fun v => v i) h, fun h => funext h⟩
  rw [show ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
        decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true =
      ((uniform (Fin P.ℓ → VecR (ZMod P.q) P.n P.ℓ)).map fun rows =>
        decide (∀ i : Fin P.ℓ, goodRow (rows i))) true
    by congr 1; exact congrArg _ (funext fun A => by simp [hiff_mat A])]
  refine (hprod P.ℓ).trans_eq ?_
  dsimp only [pRow]
  rw [← ENNReal.inv_pow]
  congr 1; norm_cast; exact (Nat.pow_mul 2 _ _).symm

/-- Any two distinct vectors in the support of `cbdSecretPMF P` differ by at least one coefficient
not divisible by `2 ^ (v + 1)` whenever `v + 1 ≤ P.logQ`, `P.μ < P.q`, and `P.μ < 2 ^ (v + 1)`. -/
private theorem exists_not_dvd_sub_of_mem_cbdSecret_support (P : XiphosParams) {v : ℕ}
    (hvq : v + 1 ≤ P.logQ) (hμq : P.μ < P.q) (hμv : P.μ < 2 ^ (v + 1))
    {u₁ u₂ : VecR (ZMod P.q) P.n P.ℓ}
    (h₁ : u₁ ∈ (cbdSecretPMF P).support) (h₂ : u₂ ∈ (cbdSecretPMF P).support)
    (hne : u₁ ≠ u₂) :
    ∃ j : Fin P.ℓ, ∃ k : Fin P.n, ¬ (2 ^ (v + 1) ∣ ((u₁ j - u₂ j).coeff k).val) := by
  unfold cbdSecretPMF at h₁ h₂
  obtain ⟨w₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
  obtain ⟨w₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
  have hwne : w₁ ≠ w₂ := fun heq => hne (congrArg _ heq)
  have hex : ∃ idx : Fin (P.ℓ * P.n), w₁ idx ≠ w₂ idx := by
    by_contra h; push Not at h; exact hwne (funext h)
  obtain ⟨idx, hidx⟩ := hex
  let j : Fin P.ℓ := ⟨idx.val / P.n, (Nat.div_lt_iff_lt_mul P.hn).mpr idx.isLt⟩
  let k : Fin P.n := ⟨idx.val % P.n, Nat.mod_lt _ P.hn⟩
  have heq_idx : (⟨j.val * P.n + k.val, by
      have hj := j.isLt; have hk := k.isLt
      calc j.val * P.n + k.val < (j.val + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ P.ℓ * P.n := Nat.mul_le_mul_right P.n hj⟩ : Fin (P.ℓ * P.n)) = idx :=
    Fin.ext (by dsimp [j, k]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val P.n)
  refine ⟨j, k, ?_⟩
  set a := (w₁ idx).val
  set b := (w₂ idx).val
  have ha : a ≤ P.μ := Nat.lt_succ_iff.mp (w₁ idx).isLt
  have hb : b ≤ P.μ := Nat.lt_succ_iff.mp (w₂ idx).isLt
  have hab : a ≠ b := fun h => hidx (Fin.ext h)
  have hval_eq : ((cbdFlatToSecretVec P w₁ j - cbdFlatToSecretVec P w₂ j).coeff k).val =
      if b ≤ a then a - b else P.q - (b - a) := by
    simp only [Poly.sub_coeff, cbdFlatToSecretVec, heq_idx, cbdCoeffQ, cbdVal]
    change ((((a : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q) -
      (((b : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q)).val = _
    rw [show ((((a : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q) -
        (((b : ℤ) - ((P.μ / 2 : ℕ) : ℤ) : ℤ) : ZMod P.q)) =
      (((a : ℤ) - (b : ℤ) : ℤ) : ZMod P.q) by push_cast; ring]
    split_ifs with hle
    · rw [show (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) by omega, Int.cast_natCast,
        ZMod.val_natCast_of_lt (by omega)]
    · rw [show (a : ℤ) - (b : ℤ) = ((P.q - (b - a) : ℕ) : ℤ) - (P.q : ℤ) by omega,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
        ZMod.val_natCast_of_lt (by omega)]
  rw [hval_eq]
  split_ifs with hle
  · intro hdvd
    have hpos : 0 < a - b := by omega
    have := Nat.le_of_dvd hpos hdvd
    omega
  · intro hdvd
    have hv_dvd_q : 2 ^ (v + 1) ∣ P.q := Nat.pow_dvd_pow 2 hvq
    have hsub_dvd : 2 ^ (v + 1) ∣ b - a := by
      rw [show b - a = P.q - (P.q - (b - a)) by omega]
      exact Nat.dvd_sub hv_dvd_q hdvd
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hsub_dvd
    omega

/-- **Unconditional symbolic Kopis collision weight bound.** Over `kopisKeyGenPMF P` and
`cbdSecretPMF P`, the key-and-message-averaged collision weight is at most `max_s cbdSecretPMF P s`
plus `2 ^ (-(logP - v - 2) * n * ℓ)` — with zero MLWR assumption. -/
theorem kopis_collWeight_prob_le (P : XiphosParams) (msgDist : PMF (Poly2 P))
    {m v k : ℕ} (hm : 1 ≤ m) (hn : P.n = 2 ^ m)
    (hv : v + 2 ≤ P.logP) (hμq : P.μ < P.q) (hμv : P.μ < 2 ^ (v + 1))
    (hmin : ∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) :
    collWeight (kopisKeyGenPMF P) msgDist (cbdSecretPMF P) (pkeEncryptFromNonce P) ≤
      ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hvec_bound :
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
        (cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true ≤
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_comm]
    have hstep : ∀ u₁ ∈ (cbdSecretPMF P).support,
        ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
          (cbdSecretPMF P).map fun u₂ =>
            decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true ≤
          ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
      intro u₁ hu₁
      have hcomm :
          ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
            (cbdSecretPMF P).map fun u₂ =>
              decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) =
          ((cbdSecretPMF P).bind fun u₂ =>
            (uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
              decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) := by
        ext b
        simp only [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm.trans (tsum_congr fun u₂ => tsum_congr fun A => by
          split_ifs <;> simp [mul_comm])
      rw [hcomm]
      have hinner : ∀ u₂ ∈ (cbdSecretPMF P).support,
          ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
            decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true ≤
            (if u₁ = u₂ then (1 : ℝ≥0∞) else ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) := by
        intro u₂ hu₂
        by_cases heq : u₁ = u₂
        · subst heq; rw [ite_eq_left rfl]; exact PMF.coe_le_one _ true
        · rw [ite_eq_right heq]
          obtain ⟨j, hj⟩ := exists_not_dvd_sub_of_mem_cbdSecret_support P (by have := P.hlogP_lt_logQ; omega) hμq hμv hu₁ hu₂ heq
          exact uniform_mat_compress_coll_le P hm hn hv j hj
      rw [PMF.bind_apply]
      calc ∑' u₂, cbdSecretPMF P u₂ *
              ((uniform (MatR (ZMod P.q) P.n P.ℓ)).map fun A =>
                decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true
          ≤ ∑' u₂, cbdSecretPMF P u₂ *
              (if u₁ = u₂ then (1 : ℝ≥0∞) else ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) :=
            ENNReal.tsum_le_tsum fun u₂ => by
              by_cases hz : cbdSecretPMF P u₂ = 0
              · simp [hz]
              · exact mul_le_mul_right (hinner u₂ ((PMF.mem_support_iff _ _).mpr hz)) _
        _ ≤ ∑' u₂, ((if u₁ = u₂ then cbdSecretPMF P u₁ else 0) +
              cbdSecretPMF P u₂ * ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹) :=
            ENNReal.tsum_le_tsum fun u₂ => by
              by_cases heq : u₁ = u₂
              · subst heq; simp
              · simp [heq]
        _ = cbdSecretPMF P u₁ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.tsum_add, tsum_eq_single u₁ (fun u₂ hu₂ => by simp [Ne.symm hu₂]),
              ite_eq_left rfl, ENNReal.tsum_mul_right, (cbdSecretPMF P).tsum_coe, one_mul]
        _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ ((P.logP - v - 2) * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ :=
            add_le_add_left (hmin u₁) _
    exact pmf_bind_true_le _ _ _ hstep
  unfold collWeight kopisKeyGenPMF
  have hle_A : ∀ (A : MatR (ZMod P.q) P.n P.ℓ) (b : VecR (ZMod P.p) P.n P.ℓ) (msg : Poly2 P),
      collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) ⟨A, b⟩ msg ≤
        ((cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true := by
    intro A b msg; unfold collProb
    rw [PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun u₁ => mul_le_mul_right ?_ _
    rw [PMF.map_apply, PMF.map_apply]
    refine ENNReal.tsum_le_tsum fun u₂ => ?_
    by_cases hct : pkeEncryptFromNonce P ⟨A, b⟩ msg u₁ = pkeEncryptFromNonce P ⟨A, b⟩ msg u₂
    · have hv' : compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂) :=
        congrArg PkeCiphertext.vecBPrime hct
      simp [hct, hv']
    · simp [hct]
  have htsum_eq :
      ∑' p : PkePublicKey P × VecR (ZMod P.q) P.n P.ℓ,
        ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
          (cbdSecretPMF P).map fun s => (pkeKeyGenFromSamples P A s, s)) p *
          (∑' msg : Poly2 P, msgDist msg * collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) p.1 msg) ≤
      ((uniform (MatR (ZMod P.q) P.n P.ℓ)).bind fun A =>
        (cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true := by
    have hinner : ∀ (A : MatR (ZMod P.q) P.n P.ℓ) (s : VecR (ZMod P.q) P.n P.ℓ),
        (∑' msg : Poly2 P, msgDist msg *
          collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) (pkeKeyGenFromSamples P A s) msg) ≤
        ((cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true :=
      fun A s => (ENNReal.tsum_le_tsum fun msg => mul_le_mul_right (hle_A A _ msg) _).trans_eq
        (by rw [ENNReal.tsum_mul_right, msgDist.tsum_coe, one_mul])
    classical
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun A => ?_
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    have hstep1 : ∀ s,
        (∑' p : PkePublicKey P × VecR (ZMod P.q) P.n P.ℓ,
          (if p = (pkeKeyGenFromSamples P A s, s) then cbdSecretPMF P s else 0) *
            ∑' msg : Poly2 P, msgDist msg * collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) p.1 msg) =
        cbdSecretPMF P s *
          ∑' msg : Poly2 P, msgDist msg *
            collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) (pkeKeyGenFromSamples P A s) msg := by
      intro s
      rw [tsum_eq_single (pkeKeyGenFromSamples P A s, s)]
      · rw [ite_eq_left rfl]
      · intro p hp; rw [ite_eq_right hp, zero_mul]
    have hstep2 : (∑' s, cbdSecretPMF P s *
          ∑' msg : Poly2 P, msgDist msg *
            collProb (cbdSecretPMF P) (pkeEncryptFromNonce P) (pkeKeyGenFromSamples P A s) msg) ≤
        ((cbdSecretPMF P).bind fun u₁ => (cbdSecretPMF P).map fun u₂ =>
          decide (compressToR10 P (matVecMul A u₁) = compressToR10 P (matVecMul A u₂))) true := by
      refine (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hinner A s) _).trans_eq ?_
      rw [ENNReal.tsum_mul_right, (cbdSecretPMF P).tsum_coe, one_mul]
    exact (tsum_congr fun s => (tsum_congr fun p => by convert rfl).trans (hstep1 s)).trans_le
      (hstep2.trans_eq (by rw [PMF.bind_apply]; exact tsum_congr fun u₁ => by rw [PMF.map_apply]))
  exact htsum_eq.trans hvec_bound

/-- For `1 ≤ a ≤ b`, `2 ^ (-a) + 2 ^ (-b) ≤ 2 ^ (-(a - 1))` in `ℝ≥0∞`. -/
private theorem inv_pow_add_inv_pow_le_succ {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ (a - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hle : ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by omega) hab)
  calc ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹
      ≤ ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ + ((2 ^ a : ℕ) : ℝ≥0∞)⁻¹ := add_le_add_right hle _
    _ = ((2 ^ (a - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [show ((2 ^ a : ℕ) : ℝ≥0∞) = 2 * ((2 ^ (a - 1) : ℕ) : ℝ≥0∞) by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          push_cast; rfl,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
          ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **Kopis-768 unconditional collision weight bound (`≤ 2 ^ (-1435)`).** Uses zero MLWR
assumption: combines the `CBD_8` min-entropy floor `2 ^ (-1436)` with the unconditional ideal-size
bound `2 ^ (-3840)`. -/
theorem kopis768_collWeight_error_bound (msgDist : PMF (Poly2 xiphos768Params)) :
    collWeight (kopisKeyGenPMF xiphos768Params) msgDist
      (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params) ≤
        ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kopis_collWeight_prob_le xiphos768Params msgDist (m := 8) (v := 3) (k := 1436)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kopis768_ephemeral_min_entropy_error_bound.2.2
  rw [show (xiphos768Params.logP - 3 - 2) * xiphos768Params.n * xiphos768Params.ℓ = 3840 from rfl] at h
  have hle := inv_pow_add_inv_pow_le_succ (a := 1436) (b := 3840) (by decide) (by decide)
  exact h.trans (by simpa only [show (1436 - 1 : ℕ) = 1435 from rfl] using hle)

/-- **Kopis-1024 unconditional collision weight bound (`≤ 2 ^ (-1717)`).** Uses zero MLWR
assumption: combines the `CBD_6` min-entropy floor `2 ^ (-1718)` with the unconditional ideal-size
bound `2 ^ (-6144)`. -/
theorem kopis1024_collWeight_error_bound (msgDist : PMF (Poly2 xiphos1024Params)) :
    collWeight (kopisKeyGenPMF xiphos1024Params) msgDist
      (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params) ≤
        ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := kopis_collWeight_prob_le xiphos1024Params msgDist (m := 8) (v := 2) (k := 1718)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kopis1024_ephemeral_min_entropy_error_bound.2.2
  rw [show (xiphos1024Params.logP - 2 - 2) * xiphos1024Params.n * xiphos1024Params.ℓ = 6144 from rfl] at h
  have hle := inv_pow_add_inv_pow_le_succ (a := 1718) (b := 6144) (by decide) (by decide)
  exact h.trans (by simpa only [show (1718 - 1 : ℕ) = 1717 from rfl] using hle)

/-- **Kopis-768 unconditional two-message collision weight bound (`≤ 2 ^ (-1435)`).** -/
theorem kopis768_pairCollWeight_error_bound (msgDist : PMF (Poly2 xiphos768Params)) :
    pairCollWeight (kopisKeyGenPMF xiphos768Params) msgDist
      (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params) ≤
        ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ :=
  (pairCollWeight_le_collWeight ..).trans (kopis768_collWeight_error_bound msgDist)

/-- **Kopis-1024 unconditional two-message collision weight bound (`≤ 2 ^ (-1717)`).** -/
theorem kopis1024_pairCollWeight_error_bound (msgDist : PMF (Poly2 xiphos1024Params)) :
    pairCollWeight (kopisKeyGenPMF xiphos1024Params) msgDist
      (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params) ≤
        ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ :=
  (pairCollWeight_le_collWeight ..).trans (kopis1024_collWeight_error_bound msgDist)

/-- **MLWR-based random-matrix CBD helper collision bound.** Bounds the `ℓ₂`-squared collision
probability of `kopisRandMatCbdCtHelper` using `kopis_gamma_spread_of_mlwr_error_bound`. Because
`kopisRandMatCbdCtHelper` samples a fresh matrix `A` per encryption rather than sharing `A`,
prefer `kopis_collWeight_prob_le` for the shared-`A` key-and-message-averaged collision weight. -/
theorem kopis_collWeight_of_mlwr_error_bound (P : XiphosParams)
    (secretDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (vecB : VecR (ZMod P.p) P.n P.ℓ) (m : Poly2 P) :
    (∑' c : PkeCiphertext P, (kopisRandMatCbdCtHelper P secretDist vecB m c) ^ 2) ≤
      ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ +
        ∑' c : PkeCiphertext P,
          kopisRandMatCbdCtHelper P secretDist vecB m c *
            mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
              (kopisSpreadDistinguisher P c.vecBPrime) := by
  calc ∑' c : PkeCiphertext P, (kopisRandMatCbdCtHelper P secretDist vecB m c) ^ 2
      = ∑' c : PkeCiphertext P,
          kopisRandMatCbdCtHelper P secretDist vecB m c *
            kopisRandMatCbdCtHelper P secretDist vecB m c := tsum_congr fun c => sq _
    _ ≤ ∑' c : PkeCiphertext P,
          kopisRandMatCbdCtHelper P secretDist vecB m c *
            (((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ +
              mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
                (kopisSpreadDistinguisher P c.vecBPrime)) :=
        ENNReal.tsum_le_tsum fun c =>
          mul_le_mul_right (kopis_gamma_spread_of_mlwr_error_bound P secretDist vecB m c) _
    _ = ((2 ^ (P.logP * P.n * P.ℓ) : ℕ) : ℝ≥0∞)⁻¹ +
          ∑' c : PkeCiphertext P,
            kopisRandMatCbdCtHelper P secretDist vecB m c *
              mlwrAdvantage (kopisEncVecMlwrConfig P secretDist) 1
                (kopisSpreadDistinguisher P c.vecBPrime) := by
        simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
          (kopisRandMatCbdCtHelper P secretDist vecB m).tsum_coe, one_mul]

/-- **Identity-matrix counterexample for Kopis-1024.** Even for the invertible identity matrix `I`,
every `s'` in the support of `cbdSecretPMF xiphos1024Params` has coefficients in `[-3, 3]`, so
`CompressToR10(I * s') = 0` identically. Hence any admissible-key predicate for
`AdmissibleKeySeededSpreadAssumptionA4` must exclude structured matrices beyond `⟨0, 0⟩`. -/
theorem kopis1024_id_mat_vecBPrime_const
    (s' : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (hs' : s' ∈ (cbdSecretPMF xiphos1024Params).support) :
    let idMat : MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ :=
      fun i j => if i = j then 1 else 0
    compressToR10 xiphos1024Params (matVecMul idMat s') = fun _ => 0 := by
  intro idMat
  unfold cbdSecretPMF at hs'
  obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
  have hmul : matVecMul idMat (cbdFlatToSecretVec xiphos1024Params w) =
      cbdFlatToSecretVec xiphos1024Params w := by
    funext i; simp only [matVecMul, idMat]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hmul]
  funext i; ext j
  simp only [compressToR10, vecMap, Poly.map_coeff, cbdFlatToSecretVec, cbdCoeffQ, cbdVal,
    compressToRpCoeff, Poly.zero_coeff]
  have hidx_lt : i.val * xiphos1024Params.n + j.val < xiphos1024Params.ℓ * xiphos1024Params.n := by
    have hi := i.isLt; have hj := j.isLt
    calc i.val * xiphos1024Params.n + j.val < (i.val + 1) * xiphos1024Params.n := by
          rw [Nat.succ_mul]; omega
      _ ≤ xiphos1024Params.ℓ * xiphos1024Params.n := Nat.mul_le_mul_right _ hi
  have hlt : (w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val < 7 := (w _).isLt
  have hsum_val :
      (((((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val : ℤ) - 3 : ℤ) : ZMod 8192) + 4).val =
        (w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val + 1 := by
    rw [show (((((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val : ℤ) - 3 : ℤ) : ZMod 8192) + 4) =
      (((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val + 1 : ℕ) : ZMod 8192) by push_cast; ring]
    exact ZMod.val_natCast_of_lt (by omega)
  have hsum_val' :
      (((((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val : ℤ) - 3 : ℤ) :
          ZMod xiphos1024Params.q) + (4 : ZMod xiphos1024Params.q)).val =
        (w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val + 1 := by
    change (((((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val : ℤ) - 3 : ℤ) :
        ZMod 8192) + (4 : ZMod 8192)).val = _
    exact hsum_val
  rw [show ((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val : ℤ) -
        ((xiphos1024Params.μ / 2 : ℕ) : ℤ) =
        ((w ⟨i.val * xiphos1024Params.n + j.val, hidx_lt⟩).val : ℤ) - 3 from rfl,
      show xiphos1024Params.h1 = 4 from rfl,
      show xiphos1024Params.shiftQP = 3 from rfl,
      Nat.cast_ofNat, hsum_val',
      show (2 ^ 3 : ℕ) = 8 from rfl, Nat.div_eq_of_lt (by omega), Nat.cast_zero]

end KopisCollWeight

end Xiphos.Kopis
