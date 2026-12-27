module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Algebraic QROM decryption-failure crossover and numerical bounds

Published quantum random-oracle model (QROM) analyses of the Fujisaki–Okamoto (FO) transform bound
the decryption-failure-rate (DFR) contribution of an adversary making `qH` quantum random-oracle
queries against a PKE with honest decryption failure rate `δ` by two standard expressions:

* `8 * qH ^ 2 * δ` — quadratic in the query count and linear in `δ`
  (Hofheinz–Hövelmanns–Kiltz,
  <a href="https://eprint.iacr.org/2017/604">A Modular Analysis of the Fujisaki-Okamoto
  Transformation</a>; Bindel–Hamburg–Hövelmanns–Hülsing–Persichetti,
  <a href="https://eprint.iacr.org/2019/590">Tighter Proofs of CCA Security in the Quantum Random
  Oracle Model</a>).
* `8 * qH * √δ` — linear in the query count and square-root in `δ` (Bindel et al.,
  <a href="https://eprint.iacr.org/2019/590">ePrint 2019/590</a>).

## What this file proves

* `qrom_dfr_crossover_poly_iff` — square-root-free rational equivalence
  `(8 * qH ^ 2 * δ) ^ 2 ≤ (8 * qH) ^ 2 * δ ↔ qH ^ 2 * δ ≤ 1`.
* `qrom_dfr_crossover_sq_iff` and `qrom_dfr_crossover_iff` — real equivalences
  `8 * qH ^ 2 * δ ≤ 8 * qH * √δ ↔ qH ^ 2 * δ ≤ 1 ↔ qH ≤ (√δ)⁻¹`.
* `qrom_dfr_crossover_error_bound` — exact piecewise evaluation of
  `min (8 * qH ^ 2 * δ) (8 * qH * √δ)` on both sides of the crossover `qH = (√δ)⁻¹`.
* `xiphos768_qrom_dfr_crossover_error_bound`, `xiphos768_qrom_dfr_q48_error_bound`, and
  `xiphos768_qrom_dfr_q64_error_bound` — concrete evaluations for Xiphos-768 (`δ = 2⁻¹³⁶`,
  crossover at `qH = 2⁶⁸`, query budgets `2⁴⁸` and `2⁶⁴`).
* `xiphos1024_qrom_dfr_crossover_error_bound`, `xiphos1024_qrom_dfr_q48_error_bound`, and
  `xiphos1024_qrom_dfr_q64_error_bound` — concrete evaluations for Xiphos-1024 (`δ = 2⁻¹⁶⁵`,
  crossover at `qH = 2⁸² * √2`, query budgets `2⁴⁸` and `2⁶⁴`).

## Scope and unformalized boundary

This file formalizes only the algebraic comparison and numerical evaluation of the published QROM
DFR formulas. Superposition quantum oracle semantics, O2H lemmas, and quantum-query reductions are
not formalized in this repository; all oracle-query security reductions in `Xiphos.Security.*`
live in the classical random-oracle model (`Xiphos.Oracle.MultiOracleComp`).
-/

namespace Xiphos.Security.QROMBounds

/-! ## Generic algebraic crossover -/

/-- Square-root-free rational crossover: the squared quadratic QROM DFR term `(8 * qH ^ 2 * δ) ^ 2`
is at most the squared square-root term `(8 * qH) ^ 2 * δ` if and only if `qH ^ 2 * δ ≤ 1`. -/
theorem qrom_dfr_crossover_poly_iff {qH δ : ℚ} (hqH : 0 < qH) (hδ : 0 < δ) :
    (8 * qH ^ 2 * δ) ^ 2 ≤ (8 * qH) ^ 2 * δ ↔ qH ^ 2 * δ ≤ 1 := by
  have hpos : (0 : ℚ) < 64 * qH ^ 2 * δ := by positivity
  have hrew : (8 * qH ^ 2 * δ) ^ 2 = (64 * qH ^ 2 * δ) * (qH ^ 2 * δ) := by ring
  have hrew' : (8 * qH) ^ 2 * δ = (64 * qH ^ 2 * δ) * 1 := by ring
  rw [hrew, hrew', mul_le_mul_iff_right₀ hpos]

/-- Real squared-product crossover: `8 * qH ^ 2 * δ ≤ 8 * qH * √δ` if and only if
`qH ^ 2 * δ ≤ 1`. -/
theorem qrom_dfr_crossover_sq_iff {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ) :
    8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ ↔ qH ^ 2 * δ ≤ 1 := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have h8q_pos : 0 < 8 * qH := by positivity
  have hfac : 0 < 8 * qH * Real.sqrt δ := by positivity
  have hmul : 8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    calc 8 * qH ^ 2 * δ = 8 * qH ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by rw [hsq]
      _ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by ring
  have hstep1 : 8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ ↔ qH * Real.sqrt δ ≤ 1 := by
    conv_lhs => rw [hmul]
    conv_rhs => skip
    have h1 : (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) ≤ (8 * qH * Real.sqrt δ) * 1 ↔
        qH * Real.sqrt δ ≤ 1 := mul_le_mul_iff_right₀ hfac
    simpa only [mul_one] using h1
  rw [hstep1]
  have hnonneg : 0 ≤ qH * Real.sqrt δ := by positivity
  have hsq_eq : (qH * Real.sqrt δ) ^ 2 = qH ^ 2 * δ := by
    rw [mul_pow, Real.sq_sqrt hδ.le]
  constructor
  · intro h
    have h2 : (qH * Real.sqrt δ) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnonneg h 2
    simpa only [hsq_eq, one_pow] using h2
  · intro h
    have h2 : (qH * Real.sqrt δ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      simpa only [hsq_eq, one_pow] using h
    have hsqrt := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at hsqrt

/-- Real query-threshold crossover: `8 * qH ^ 2 * δ ≤ 8 * qH * √δ` if and only if
`qH ≤ (√δ)⁻¹`. -/
theorem qrom_dfr_crossover_iff {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ) :
    8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ ↔ qH ≤ (Real.sqrt δ)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hfac : 0 < 8 * qH * Real.sqrt δ := by positivity
  have hmul : 8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    calc 8 * qH ^ 2 * δ = 8 * qH ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by rw [hsq]
      _ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by ring
  calc 8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ
      ↔ (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) ≤ (8 * qH * Real.sqrt δ) * 1 := by
        rw [hmul, mul_one]
    _ ↔ qH * Real.sqrt δ ≤ 1 := mul_le_mul_iff_right₀ hfac
    _ ↔ qH ≤ 1 / Real.sqrt δ := (le_div_iff₀ hsqrt_pos).symm
    _ ↔ qH ≤ (Real.sqrt δ)⁻¹ := by rw [one_div]

/-- At the crossover threshold `qH = (√δ)⁻¹`, both QROM DFR expressions coincide and equal `8`. -/
theorem qrom_dfr_crossover_eq {δ : ℝ} (hδ : 0 < δ) :
    8 * ((Real.sqrt δ)⁻¹) ^ 2 * δ = 8 * (Real.sqrt δ)⁻¹ * Real.sqrt δ ∧
      8 * ((Real.sqrt δ)⁻¹) ^ 2 * δ = 8 := by
  have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have hval : 8 * ((Real.sqrt δ)⁻¹) ^ 2 * δ = 8 := by
    rw [inv_pow, hsq, mul_assoc, inv_mul_cancel₀ hδ.ne', mul_one]
  have hval' : 8 * (Real.sqrt δ)⁻¹ * Real.sqrt δ = 8 := by
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  exact ⟨hval.trans hval'.symm, hval⟩

/-- Throughout the non-trivial probability regime `8 * qH ^ 2 * δ < 1`, the quadratic-in-`qH` bound
is strictly smaller than the square-root bound `8 * qH * √δ`. -/
theorem qrom_dfr_quad_lt_sqrt_of_lt_one {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ)
    (hlt : 8 * qH ^ 2 * δ < 1) :
    8 * qH ^ 2 * δ < 8 * qH * Real.sqrt δ := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hfac : 0 < 8 * qH * Real.sqrt δ := by positivity
  have hmul : 8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    calc 8 * qH ^ 2 * δ = 8 * qH ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by rw [hsq]
      _ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by ring
  have hprod_sq : (qH * Real.sqrt δ) ^ 2 < (1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ.le, one_pow]
    have hq2δ_pos : 0 < qH ^ 2 * δ := by positivity
    have h8 : qH ^ 2 * δ < 8 * qH ^ 2 * δ := by
      calc qH ^ 2 * δ = 1 * (qH ^ 2 * δ) := (one_mul _).symm
        _ < 8 * (qH ^ 2 * δ) := mul_lt_mul_of_pos_right (by norm_num) hq2δ_pos
        _ = 8 * qH ^ 2 * δ := by ring
    exact h8.trans hlt
  have hprod : qH * Real.sqrt δ < 1 := by
    have hnonneg : 0 ≤ qH * Real.sqrt δ := by positivity
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hprod_sq
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at hsqrt
  calc 8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := hmul
    _ < (8 * qH * Real.sqrt δ) * 1 := mul_lt_mul_of_pos_left hprod hfac
    _ = 8 * qH * Real.sqrt δ := mul_one _

/-- **Algebraic QROM DFR crossover.** For positive `qH` and `δ`, the tighter of the two published
QROM FO DFR bounds (`8 * qH ^ 2 * δ` vs `8 * qH * √δ`) switches at `qH = (√δ)⁻¹`: below the
crossover the quadratic-in-`qH`, linear-in-`δ` term is smaller, and above it the linear-in-`qH`,
square-root-in-`δ` term is smaller. This is an algebraic identity over `ℝ` on the published formulas
and does not formalize superposition QROM oracle semantics. -/
theorem qrom_dfr_crossover_error_bound {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ) :
    (qH ≤ (Real.sqrt δ)⁻¹ →
      min (8 * qH ^ 2 * δ) (8 * qH * Real.sqrt δ) = 8 * qH ^ 2 * δ ∧
        8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ) ∧
    ((Real.sqrt δ)⁻¹ ≤ qH →
      min (8 * qH ^ 2 * δ) (8 * qH * Real.sqrt δ) = 8 * qH * Real.sqrt δ ∧
        8 * qH * Real.sqrt δ ≤ 8 * qH ^ 2 * δ) := by
  constructor
  · intro hle
    have h := (qrom_dfr_crossover_iff hqH hδ).mpr hle
    exact ⟨min_eq_left h, h⟩
  · intro hge
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hfac : 0 < 8 * qH * Real.sqrt δ := by positivity
    have hprod : 1 ≤ qH * Real.sqrt δ := by
      rw [← div_le_iff₀ hsqrt_pos, one_div]
      exact hge
    have hmul : 8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by
      have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
      calc 8 * qH ^ 2 * δ = 8 * qH ^ 2 * (Real.sqrt δ * Real.sqrt δ) := by rw [hsq]
        _ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by ring
    have h : 8 * qH * Real.sqrt δ ≤ 8 * qH ^ 2 * δ := by
      calc 8 * qH * Real.sqrt δ = (8 * qH * Real.sqrt δ) * 1 := (mul_one _).symm
        _ ≤ (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left hprod hfac.le
        _ = 8 * qH ^ 2 * δ := hmul.symm
    exact ⟨min_eq_right h, h⟩

/-! ## Concrete Xiphos-768 QROM DFR evaluations (`δ = 2⁻¹³⁶`) -/

/-- Exact square root of the Xiphos-768 Kopis DFR `δ = 2⁻¹³⁶`: `√(2⁻¹³⁶) = 2⁻⁶⁸`. -/
theorem sqrt_inv_two_pow_136 : Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 ^ 68 : ℝ)⁻¹ := by
  have hsq : ((2 ^ 68 : ℝ)⁻¹) ^ 2 = (2 ^ 136 : ℝ)⁻¹ := by norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- **Xiphos-768 QROM DFR crossover.** For the Kopis-768 DFR `δ = 2⁻¹³⁶`, the crossover threshold
is `qH = 2⁶⁸`: `8 * qH ^ 2 * 2⁻¹³⁶ ≤ 8 * qH * √(2⁻¹³⁶)` if and only if `qH ≤ 2⁶⁸`. Algebraic
specialization of `qrom_dfr_crossover_iff`; superposition QROM semantics remain unformalized. -/
theorem xiphos768_qrom_dfr_crossover_error_bound {qH : ℝ} (hqH : 0 < qH) :
    (Real.sqrt ((2 ^ 136 : ℝ)⁻¹))⁻¹ = (2 ^ 68 : ℝ) ∧
      (8 * qH ^ 2 * (2 ^ 136 : ℝ)⁻¹ ≤ 8 * qH * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) ↔
        qH ≤ (2 ^ 68 : ℝ)) := by
  have hthresh : (Real.sqrt ((2 ^ 136 : ℝ)⁻¹))⁻¹ = (2 ^ 68 : ℝ) := by
    rw [sqrt_inv_two_pow_136, inv_inv]
  have hδ : (0 : ℝ) < (2 ^ 136 : ℝ)⁻¹ := by positivity
  refine ⟨hthresh, ?_⟩
  rw [qrom_dfr_crossover_iff hqH hδ, hthresh]

/-- **Xiphos-768 QROM DFR evaluation at `qH = 2⁴⁸`.** Below the `2⁶⁸` crossover, the quadratic
bound evaluates to `2⁻³⁷` whereas the square-root bound evaluates to `2⁻¹⁷`. Algebraic evaluation
of published QROM FO formulas; superposition QROM semantics remain unformalized. -/
theorem xiphos768_qrom_dfr_q48_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹ ∧
      8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 ^ 17 : ℝ)⁻¹ ∧
      min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
          (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 37 : ℝ)⁻¹ := by
  have hquad : 8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹ := by norm_num
  have hsqrt : 8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 ^ 17 : ℝ)⁻¹ := by
    rw [sqrt_inv_two_pow_136]; norm_num
  refine ⟨hquad, hsqrt, ?_⟩
  rw [hquad, hsqrt, min_eq_left (by norm_num)]

/-- **Xiphos-768 QROM DFR evaluation at `qH = 2⁶⁴`.** Still below the `2⁶⁸` crossover, the
quadratic bound evaluates to `2⁻⁵` (`1/32`) whereas the square-root bound evaluates to `2⁻¹`
(`1/2`). Algebraic evaluation of published QROM FO formulas; superposition QROM semantics remain
unformalized. -/
theorem xiphos768_qrom_dfr_q64_error_bound :
    8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹ ∧
      8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 : ℝ)⁻¹ ∧
      min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
          (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 5 : ℝ)⁻¹ := by
  have hquad : 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹ := by norm_num
  have hsqrt : 8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by
    rw [sqrt_inv_two_pow_136]; norm_num
  refine ⟨hquad, hsqrt, ?_⟩
  rw [hquad, hsqrt, min_eq_left (by norm_num)]

/-! ## Concrete Xiphos-1024 QROM DFR evaluations (`δ = 2⁻¹⁶⁵`) -/

/-- Exact square root of the Xiphos-1024 Kopis DFR `δ = 2⁻¹⁶⁵`:
`√(2⁻¹⁶⁵) = (2⁸² * √2)⁻¹`. -/
theorem sqrt_inv_two_pow_165 :
    Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ 82 : ℝ) * Real.sqrt 2)⁻¹ := by
  have hsq : (((2 ^ 82 : ℝ) * Real.sqrt 2)⁻¹) ^ 2 = (2 ^ 165 : ℝ)⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- **Xiphos-1024 QROM DFR crossover.** For the Kopis-1024 DFR `δ = 2⁻¹⁶⁵`, the exact crossover
threshold is `2⁸² * √2` (`2⁸² < 2⁸² * √2 < 2⁸³`): the quadratic bound is sharper at `qH = 2⁸²`
and the square-root bound is sharper at `qH = 2⁸³`. Algebraic specialization of
`qrom_dfr_crossover_iff`; superposition QROM semantics remain unformalized. -/
theorem xiphos1024_qrom_dfr_crossover_error_bound {qH : ℝ} (hqH : 0 < qH) :
    (Real.sqrt ((2 ^ 165 : ℝ)⁻¹))⁻¹ = (2 ^ 82 : ℝ) * Real.sqrt 2 ∧
      (2 ^ 82 : ℝ) < (2 ^ 82 : ℝ) * Real.sqrt 2 ∧
      (2 ^ 82 : ℝ) * Real.sqrt 2 < (2 ^ 83 : ℝ) ∧
      (8 * qH ^ 2 * (2 ^ 165 : ℝ)⁻¹ ≤ 8 * qH * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) ↔
        qH ≤ (2 ^ 82 : ℝ) * Real.sqrt 2) := by
  have hthresh : (Real.sqrt ((2 ^ 165 : ℝ)⁻¹))⁻¹ = (2 ^ 82 : ℝ) * Real.sqrt 2 := by
    rw [sqrt_inv_two_pow_165, inv_inv]
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < (2 : ℝ) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      have : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [← this, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlow : (2 ^ 82 : ℝ) < (2 ^ 82 : ℝ) * Real.sqrt 2 := by
    have hp : (0 : ℝ) < (2 ^ 82 : ℝ) := by positivity
    simpa only [mul_one] using mul_lt_mul_of_pos_left hsqrt2_gt1 hp
  have hhigh : (2 ^ 82 : ℝ) * Real.sqrt 2 < (2 ^ 83 : ℝ) := by
    have hp : (0 : ℝ) < (2 ^ 82 : ℝ) := by positivity
    have h83 : (2 ^ 82 : ℝ) * 2 = (2 ^ 83 : ℝ) := by norm_num
    rw [← h83]
    exact mul_lt_mul_of_pos_left hsqrt2_lt2 hp
  have hδ : (0 : ℝ) < (2 ^ 165 : ℝ)⁻¹ := by positivity
  refine ⟨hthresh, hlow, hhigh, ?_⟩
  rw [qrom_dfr_crossover_iff hqH hδ, hthresh]

/-- **Xiphos-1024 QROM DFR evaluation at `qH = 2⁴⁸`.** Below the `2⁸² * √2` crossover, the
quadratic bound evaluates to `2⁻⁶⁶` whereas the square-root bound evaluates to `(2³¹ * √2)⁻¹`.
Algebraic evaluation of published QROM FO formulas; superposition QROM semantics remain
unformalized. -/
theorem xiphos1024_qrom_dfr_q48_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 66 : ℝ)⁻¹ ∧
      8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ 31 : ℝ) * Real.sqrt 2)⁻¹ ∧
      min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
          (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 66 : ℝ)⁻¹ := by
  have hquad : 8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 66 : ℝ)⁻¹ := by norm_num
  have hsqrt : 8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) =
      ((2 ^ 31 : ℝ) * Real.sqrt 2)⁻¹ := by
    rw [sqrt_inv_two_pow_165, mul_inv, ← mul_assoc]
    have hpow : 8 * (2 ^ 48 : ℝ) * (2 ^ 82 : ℝ)⁻¹ = (2 ^ 31 : ℝ)⁻¹ := by norm_num
    rw [hpow, ← mul_inv]
  have hle : (2 ^ 66 : ℝ)⁻¹ ≤ ((2 ^ 31 : ℝ) * Real.sqrt 2)⁻¹ := by
    have hpos : (0 : ℝ) < (2 ^ 31 : ℝ) * Real.sqrt 2 := by positivity
    rw [inv_le_inv₀ (by positivity) hpos]
    have hsqrt2_lt2 : Real.sqrt 2 < (2 : ℝ) := by
      have : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hstep : (2 ^ 31 : ℝ) * Real.sqrt 2 ≤ (2 ^ 31 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hsqrt2_lt2.le (by positivity)
    exact hstep.trans (by norm_num)
  refine ⟨hquad, hsqrt, ?_⟩
  rw [hquad, hsqrt, min_eq_left hle]

/-- **Xiphos-1024 QROM DFR evaluation at `qH = 2⁶⁴`.** Below the `2⁸² * √2` crossover, the
quadratic bound evaluates to `2⁻³⁴` whereas the square-root bound evaluates to `(2¹⁵ * √2)⁻¹`.
Algebraic evaluation of published QROM FO formulas; superposition QROM semantics remain
unformalized. -/
theorem xiphos1024_qrom_dfr_q64_error_bound :
    8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 34 : ℝ)⁻¹ ∧
      8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ 15 : ℝ) * Real.sqrt 2)⁻¹ ∧
      min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
          (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 34 : ℝ)⁻¹ := by
  have hquad : 8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 34 : ℝ)⁻¹ := by norm_num
  have hsqrt : 8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) =
      ((2 ^ 15 : ℝ) * Real.sqrt 2)⁻¹ := by
    rw [sqrt_inv_two_pow_165, mul_inv, ← mul_assoc]
    have hpow : 8 * (2 ^ 64 : ℝ) * (2 ^ 82 : ℝ)⁻¹ = (2 ^ 15 : ℝ)⁻¹ := by norm_num
    rw [hpow, ← mul_inv]
  have hle : (2 ^ 34 : ℝ)⁻¹ ≤ ((2 ^ 15 : ℝ) * Real.sqrt 2)⁻¹ := by
    have hpos : (0 : ℝ) < (2 ^ 15 : ℝ) * Real.sqrt 2 := by positivity
    rw [inv_le_inv₀ (by positivity) hpos]
    have hsqrt2_lt2 : Real.sqrt 2 < (2 : ℝ) := by
      have : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hstep : (2 ^ 15 : ℝ) * Real.sqrt 2 ≤ (2 ^ 15 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hsqrt2_lt2.le (by positivity)
    exact hstep.trans (by norm_num)
  refine ⟨hquad, hsqrt, ?_⟩
  rw [hquad, hsqrt, min_eq_left hle]

end Xiphos.Security.QROMBounds
