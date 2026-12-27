module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Algebraic QROM decryption-failure crossover and numerical bounds

Algebraic comparison of the two published QROM Fujisaki–Okamoto (FO) decryption-failure-rate
(DFR) expressions for `qH` quantum random-oracle queries and honest PKE DFR `δ`:

* `8 * qH ^ 2 * δ` (Hofheinz–Hövelmanns–Kiltz,
  <a href="https://eprint.iacr.org/2017/604">ePrint 2017/604</a>; Bindel et al.,
  <a href="https://eprint.iacr.org/2019/590">ePrint 2019/590</a>), and
* `8 * qH * √δ` (Bindel et al., <a href="https://eprint.iacr.org/2019/590">ePrint 2019/590</a>).

This file proves only the algebraic identities over `ℚ` and `ℝ` and concrete evaluations for
Xiphos-768 (`δ = 2⁻¹³⁶`) and Xiphos-1024 (`δ = 2⁻¹⁶⁵`); quantum oracle semantics live in
`Xiphos.QROM.*`.
-/

namespace Xiphos.Security.QROMBounds

/-! ## Generic algebraic crossover -/

private theorem quad_eq_factor {qH δ : ℝ} (hδ : 0 < δ) :
    8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := by
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
  nlinarith

private theorem sqrt2_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_⟩
  · simpa using Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
  · have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Square-root-free rational crossover: `(8 * qH ^ 2 * δ) ^ 2 ≤ (8 * qH) ^ 2 * δ ↔ qH ^ 2 * δ ≤ 1`. -/
theorem qrom_dfr_crossover_poly_iff {qH δ : ℚ} (hqH : 0 < qH) (hδ : 0 < δ) :
    (8 * qH ^ 2 * δ) ^ 2 ≤ (8 * qH) ^ 2 * δ ↔ qH ^ 2 * δ ≤ 1 := by
  have hpos : (0 : ℚ) < 64 * qH ^ 2 * δ := by positivity
  rw [show (8 * qH ^ 2 * δ) ^ 2 = (64 * qH ^ 2 * δ) * (qH ^ 2 * δ) by ring,
    show (8 * qH) ^ 2 * δ = (64 * qH ^ 2 * δ) * 1 by ring, mul_le_mul_iff_right₀ hpos]

/-- Real query-threshold crossover: `8 * qH ^ 2 * δ ≤ 8 * qH * √δ ↔ qH ≤ (√δ)⁻¹`. -/
theorem qrom_dfr_crossover_iff {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ) :
    8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ ↔ qH ≤ (Real.sqrt δ)⁻¹ := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hfac : 0 < 8 * qH * Real.sqrt δ := by positivity
  calc 8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ
      ↔ (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) ≤ (8 * qH * Real.sqrt δ) * 1 := by
        rw [quad_eq_factor hδ, mul_one]
    _ ↔ qH * Real.sqrt δ ≤ 1 := mul_le_mul_iff_right₀ hfac
    _ ↔ qH ≤ 1 / Real.sqrt δ := (le_div_iff₀ hsqrt_pos).symm
    _ ↔ qH ≤ (Real.sqrt δ)⁻¹ := by rw [one_div]

/-- Real squared-product crossover: `8 * qH ^ 2 * δ ≤ 8 * qH * √δ ↔ qH ^ 2 * δ ≤ 1`. -/
theorem qrom_dfr_crossover_sq_iff {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ) :
    8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ ↔ qH ^ 2 * δ ≤ 1 := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hnonneg : 0 ≤ qH * Real.sqrt δ := by positivity
  rw [qrom_dfr_crossover_iff hqH hδ, ← one_div, le_div_iff₀ hsqrt_pos]
  rw [show qH ^ 2 * δ = (qH * Real.sqrt δ) ^ 2 by rw [mul_pow, Real.sq_sqrt hδ.le]]
  constructor
  · intro h; simpa using pow_le_pow_left₀ hnonneg h 2
  · intro h
    have := Real.sqrt_le_sqrt (by simpa using h : (qH * Real.sqrt δ) ^ 2 ≤ (1 : ℝ) ^ 2)
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_sq (by norm_num)] at this

/-- At the crossover threshold `qH = (√δ)⁻¹`, both QROM DFR expressions coincide and equal `8`. -/
theorem qrom_dfr_crossover_eq {δ : ℝ} (hδ : 0 < δ) :
    8 * ((Real.sqrt δ)⁻¹) ^ 2 * δ = 8 * (Real.sqrt δ)⁻¹ * Real.sqrt δ ∧
      8 * ((Real.sqrt δ)⁻¹) ^ 2 * δ = 8 := by
  have hval : 8 * ((Real.sqrt δ)⁻¹) ^ 2 * δ = 8 := by
    rw [inv_pow, Real.sq_sqrt hδ.le, mul_assoc, inv_mul_cancel₀ hδ.ne', mul_one]
  have hval' : 8 * (Real.sqrt δ)⁻¹ * Real.sqrt δ = 8 := by
    rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ).ne', mul_one]
  exact ⟨hval.trans hval'.symm, hval⟩

/-- Throughout `8 * qH ^ 2 * δ < 1`, the quadratic bound is strictly smaller than `8 * qH * √δ`. -/
theorem qrom_dfr_quad_lt_sqrt_of_lt_one {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ)
    (hlt : 8 * qH ^ 2 * δ < 1) :
    8 * qH ^ 2 * δ < 8 * qH * Real.sqrt δ := by
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hfac : 0 < 8 * qH * Real.sqrt δ := by positivity
  have hprod_sq : (qH * Real.sqrt δ) ^ 2 < (1 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ.le, one_pow]
    linarith [show 0 < qH ^ 2 * δ by positivity]
  have hprod : qH * Real.sqrt δ < 1 := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hprod_sq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at this
  calc 8 * qH ^ 2 * δ = (8 * qH * Real.sqrt δ) * (qH * Real.sqrt δ) := quad_eq_factor hδ
    _ < (8 * qH * Real.sqrt δ) * 1 := mul_lt_mul_of_pos_left hprod hfac
    _ = 8 * qH * Real.sqrt δ := mul_one _

/-- **Algebraic QROM DFR crossover.** Piecewise evaluation of `min (8 * qH ^ 2 * δ) (8 * qH * √δ)`
on both sides of the crossover `qH = (√δ)⁻¹`. -/
theorem qrom_dfr_crossover_error_bound {qH δ : ℝ} (hqH : 0 < qH) (hδ : 0 < δ) :
    (qH ≤ (Real.sqrt δ)⁻¹ →
      min (8 * qH ^ 2 * δ) (8 * qH * Real.sqrt δ) = 8 * qH ^ 2 * δ ∧
        8 * qH ^ 2 * δ ≤ 8 * qH * Real.sqrt δ) ∧
    ((Real.sqrt δ)⁻¹ ≤ qH →
      min (8 * qH ^ 2 * δ) (8 * qH * Real.sqrt δ) = 8 * qH * Real.sqrt δ ∧
        8 * qH * Real.sqrt δ ≤ 8 * qH ^ 2 * δ) := by
  refine ⟨fun hle => ?_, fun hge => ?_⟩
  · have h := (qrom_dfr_crossover_iff hqH hδ).mpr hle
    exact ⟨min_eq_left h, h⟩
  · have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hprod : 1 ≤ qH * Real.sqrt δ := by rwa [← div_le_iff₀ hsqrt_pos, one_div]
    have h : 8 * qH * Real.sqrt δ ≤ 8 * qH ^ 2 * δ := by
      rw [quad_eq_factor hδ]
      exact le_mul_of_one_le_right (by positivity) hprod
    exact ⟨min_eq_right h, h⟩

/-! ## Concrete Xiphos-768 (`δ = 2⁻¹³⁶`) and Xiphos-1024 (`δ = 2⁻¹⁶⁵`) evaluations -/

/-- Exact square root of the Xiphos-768 Kopis DFR `δ = 2⁻¹³⁶`: `√(2⁻¹³⁶) = 2⁻⁶⁸`. -/
theorem sqrt_inv_two_pow_136 : Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 ^ 68 : ℝ)⁻¹ := by
  rw [← show ((2 ^ 68 : ℝ)⁻¹) ^ 2 = (2 ^ 136 : ℝ)⁻¹ by norm_num, Real.sqrt_sq (by positivity)]

/-- **Xiphos-768 QROM DFR crossover** (`δ = 2⁻¹³⁶`, threshold `qH = 2⁶⁸`). -/
theorem xiphos768_qrom_dfr_crossover_error_bound {qH : ℝ} (hqH : 0 < qH) :
    (Real.sqrt ((2 ^ 136 : ℝ)⁻¹))⁻¹ = (2 ^ 68 : ℝ) ∧
      (8 * qH ^ 2 * (2 ^ 136 : ℝ)⁻¹ ≤ 8 * qH * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) ↔
        qH ≤ (2 ^ 68 : ℝ)) := by
  have hthresh : (Real.sqrt ((2 ^ 136 : ℝ)⁻¹))⁻¹ = (2 ^ 68 : ℝ) := by
    rw [sqrt_inv_two_pow_136, inv_inv]
  exact ⟨hthresh, by rw [qrom_dfr_crossover_iff hqH (by positivity), hthresh]⟩

/-- **Xiphos-768 QROM DFR evaluation at `qH = 2⁴⁸`** (`2⁻³⁷` vs `2⁻¹⁷`). -/
theorem xiphos768_qrom_dfr_q48_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 37 : ℝ)⁻¹ ∧
      8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 ^ 17 : ℝ)⁻¹ ∧
      min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
          (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 37 : ℝ)⁻¹ := by
  rw [sqrt_inv_two_pow_136]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Xiphos-768 QROM DFR evaluation at `qH = 2⁶⁴`** (`2⁻⁵` vs `2⁻¹`). -/
theorem xiphos768_qrom_dfr_q64_error_bound :
    8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ = (2 ^ 5 : ℝ)⁻¹ ∧
      8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹) = (2 : ℝ)⁻¹ ∧
      min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹)
          (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 136 : ℝ)⁻¹)) = (2 ^ 5 : ℝ)⁻¹ := by
  rw [sqrt_inv_two_pow_136]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- Exact square root of the Xiphos-1024 Kopis DFR `δ = 2⁻¹⁶⁵`: `√(2⁻¹⁶⁵) = (2⁸² * √2)⁻¹`. -/
theorem sqrt_inv_two_pow_165 :
    Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ 82 : ℝ) * Real.sqrt 2)⁻¹ := by
  have hsq : (((2 ^ 82 : ℝ) * Real.sqrt 2)⁻¹) ^ 2 = (2 ^ 165 : ℝ)⁻¹ := by
    rw [inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [← hsq, Real.sqrt_sq (by positivity)]

private theorem xiphos1024_qrom_dfr_eval_helper (e qE sE : ℕ)
    (hquad : 8 * (2 ^ e : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ qE : ℝ)⁻¹)
    (hpow : 8 * (2 ^ e : ℝ) * (2 ^ 82 : ℝ)⁻¹ = (2 ^ sE : ℝ)⁻¹)
    (hexp : sE + 1 ≤ qE) :
    8 * (2 ^ e : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ qE : ℝ)⁻¹ ∧
      8 * (2 ^ e : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ sE : ℝ) * Real.sqrt 2)⁻¹ ∧
      min (8 * (2 ^ e : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
          (8 * (2 ^ e : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ qE : ℝ)⁻¹ := by
  have hsqrt : 8 * (2 ^ e : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) =
      ((2 ^ sE : ℝ) * Real.sqrt 2)⁻¹ := by
    rw [sqrt_inv_two_pow_165, mul_inv, ← mul_assoc, hpow, ← mul_inv]
  have hle : (2 ^ qE : ℝ)⁻¹ ≤ ((2 ^ sE : ℝ) * Real.sqrt 2)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    calc (2 ^ sE : ℝ) * Real.sqrt 2 ≤ (2 ^ sE : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left sqrt2_bounds.2.le (by positivity)
      _ = (2 ^ (sE + 1) : ℝ) := by rw [pow_succ]
      _ ≤ (2 ^ qE : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
  exact ⟨hquad, hsqrt, by rw [hquad, hsqrt, min_eq_left hle]⟩

/-- **Xiphos-1024 QROM DFR crossover** (`δ = 2⁻¹⁶⁵`, threshold `2⁸² * √2`). -/
theorem xiphos1024_qrom_dfr_crossover_error_bound {qH : ℝ} (hqH : 0 < qH) :
    (Real.sqrt ((2 ^ 165 : ℝ)⁻¹))⁻¹ = (2 ^ 82 : ℝ) * Real.sqrt 2 ∧
      (2 ^ 82 : ℝ) < (2 ^ 82 : ℝ) * Real.sqrt 2 ∧
      (2 ^ 82 : ℝ) * Real.sqrt 2 < (2 ^ 83 : ℝ) ∧
      (8 * qH ^ 2 * (2 ^ 165 : ℝ)⁻¹ ≤ 8 * qH * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) ↔
        qH ≤ (2 ^ 82 : ℝ) * Real.sqrt 2) := by
  have hthresh : (Real.sqrt ((2 ^ 165 : ℝ)⁻¹))⁻¹ = (2 ^ 82 : ℝ) * Real.sqrt 2 := by
    rw [sqrt_inv_two_pow_165, inv_inv]
  have ⟨h1, h2⟩ := sqrt2_bounds
  refine ⟨hthresh, by nlinarith [show (0 : ℝ) < 2 ^ 82 by positivity],
    by nlinarith [show (0 : ℝ) < 2 ^ 82 by positivity],
    by rw [qrom_dfr_crossover_iff hqH (by positivity), hthresh]⟩

/-- **Xiphos-1024 QROM DFR evaluation at `qH = 2⁴⁸`** (`2⁻⁶⁶` vs `(2³¹ * √2)⁻¹`). -/
theorem xiphos1024_qrom_dfr_q48_error_bound :
    8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 66 : ℝ)⁻¹ ∧
      8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ 31 : ℝ) * Real.sqrt 2)⁻¹ ∧
      min (8 * (2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
          (8 * (2 ^ 48 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 66 : ℝ)⁻¹ :=
  xiphos1024_qrom_dfr_eval_helper 48 66 31 (by norm_num) (by norm_num) (by omega)

/-- **Xiphos-1024 QROM DFR evaluation at `qH = 2⁶⁴`** (`2⁻³⁴` vs `(2¹⁵ * √2)⁻¹`). -/
theorem xiphos1024_qrom_dfr_q64_error_bound :
    8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ = (2 ^ 34 : ℝ)⁻¹ ∧
      8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹) = ((2 ^ 15 : ℝ) * Real.sqrt 2)⁻¹ ∧
      min (8 * (2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹)
          (8 * (2 ^ 64 : ℝ) * Real.sqrt ((2 ^ 165 : ℝ)⁻¹)) = (2 ^ 34 : ℝ)⁻¹ :=
  xiphos1024_qrom_dfr_eval_helper 64 34 15 (by norm_num) (by norm_num) (by omega)

end Xiphos.Security.QROMBounds
