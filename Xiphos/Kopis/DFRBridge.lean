module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Kopis.DFR
public import Xiphos.QROM.ImplicitHq
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Tightened Kopis DFR (Fourier/Bahadur–Rao), message independence, and `pkeMaxKeyDfr` bridge

Closes the 5-bit (Kopis-768) and 6-bit (Kopis-1024) slack between the Chernoff bounds in
`Xiphos.Kopis.DFR` (`2⁻¹³¹` / `2⁻¹⁵⁹`) and discrete convolution (`2⁻¹³⁶·¹²` / `2⁻¹⁶⁵·²¹`), proves
exact message independence of Kopis PKE decryption failure (`0` bits lost over all `2²⁵⁶` messages),
and establishes conditional bridges to `pkeChallengeDfr`, `pkeMaxKeyDfr`, `PublishedKeyDfrBound`,
and `Xiphos.Security.UnifiedROM`'s `hDFR` hypothesis.

## Exact results and remaining gaps

- **Fourier/Bahadur–Rao single-key bounds** (*proven*, conditional on
  `KopisDfrIndependenceAssumption` or the weakened `KopisCoeffTailBound` at `m = 0`):
  - Kopis-768: single-coefficient `≤ 2⁻¹⁴⁴`, full-polynomial (`256` coords) `≤ 2⁻¹³⁶`
    (`kopis768_single_coeff_dfr_tight_bound`,
    `kopis768_pke_decrypt_fail_prob_le_of_independence_tight`,
    `kopis768_pke_decrypt_fail_prob_le_of_tail_le`).
  - Kopis-1024: single-coefficient `≤ 2⁻¹⁷³`, full-polynomial (`256` coords) `≤ 2⁻¹⁶⁵`
    (`kopis1024_single_coeff_dfr_tight_bound`,
    `kopis1024_pke_decrypt_fail_prob_le_of_independence_tight`,
    `kopis1024_pke_decrypt_fail_prob_le_of_tail_le`).
- **Message independence** (*proven*, unconditional on algebraic Kopis): because
  `2 ^ shiftPT ∣ 2 ^ (logP - 1)` (`64 ∣ 512` for Kopis-768, `16 ∣ 512` for Kopis-1024),
  `pkeCiphertextNoiseP`, `pkeNoiseQ`, and `pkeDecrypt s (pkeEncryptFromNonce pk m s') ≠ m` are
  invariant in `m` (`pkeDecrypt_pkeEncrypt_eq_iff_zero_msg`, `kopis_pkeKeyDfr_eq_zero_msg`). Thus
  `⨆ m : T.Msg` inside `pkeKeyDfr` costs `0` bits (subject to explicit `hfail` for abstract `alg`).
- **Single-key `pkeChallengeDfr` bridge** (*proven*, conditional on `KopisCoeffTailBound` or
  `KopisDfrIndependenceAssumption` on `challengeIdx` at `m = 0`, plus explicit `hfail`): bounds
  `pkeChallengeDfr cfg ≤ 2⁻¹³⁶` (Kopis-768) and `≤ 2⁻¹⁶⁵` (Kopis-1024) for any `M` with zero
  `M`-key union loss (`kopis{768,1024}_pkeChallengeDfr_le_of_{tail_le,independence}`).
- **Multi-key `PublishedKeyDfrBound` and `UnifiedROM.hDFR` bridges** (*proven*, specialized to
  `M = 10⁶`, conditional on per-key `KopisCoeffTailBound` or `KopisDfrIndependenceAssumption` at
  `m = 0`, plus explicit `hfail`): `⨆ j : Fin (10 ^ 6)` inside `𝔼_{s, rhoOf}` yields `≤ 2⁻¹¹⁶`
  (Kopis-768) and `≤ 2⁻¹⁴⁵` (Kopis-1024) via
  `kopis{768,1024}_publishedKeyDfrBound_of_{independence,tail_le}` and
  `kopis{768,1024}_unifiedRom_hDFR_of_{independence,tail_le}`.
- **Remaining unclosed gaps and assumptions** (*open*):
  1. `KopisDfrIndependenceAssumption` is **one-sided marginal tail domination** (not literal joint
     independence across terms) against the exact `kopisCoeffSamplePMF` tail (`~2⁻¹⁴⁴·¹²` /
     `~2⁻¹⁷³·²¹`, leaving only `~0.12` / `0.21` bits slack above `2⁻¹⁴⁴` / `2⁻¹⁷³`) with zero
     additive XOF slack; it is not proved for real `pkeNoiseQ` under uniform `(A, s, s')` or under
     `genMat`/`genSecret`. The `KopisCoeffTailBound` variants (`≤ 2⁻¹⁴⁴` / `≤ 2⁻¹⁷³`) remove the
     dependence on the exact model tail while keeping the zero-XOF-slack marginal caveat.
  2. The equivalence hypothesis `hfail` (abstract `alg` fails decryption iff algebraic Kopis fails)
     is explicit in all `XiphosAlg` bridges and is not discharged for arbitrary `XiphosAlg`.
  3. The `M`-key gap (`20` bits at `M = 10⁶`: `2⁻¹¹⁶` vs `2⁻¹³⁶`, `2⁻¹⁴⁵` vs `2⁻¹⁶⁵`) is sharp
     under per-key marginals alone (`max_key_expect_sharp_counterexample`, an abstract
     disjoint-indicator toy rather than a Kopis shared-secret witness). Independence across `M` keys
     alone does not eliminate the `M · δ` order on `𝔼[⨆ j, X_j]` either; closing it requires
     either a cross-key tail-concentration bound on `Pr_r[Fail(s, pk_j, 0, r)]` or pulling `⨆ j`
     outside `𝔼_{s, rhoOf}` in `PublishedKeyDfrBound` / `UnifiedROM.hDFR`.
  4. Rounding means match `Xiphos.Kopis.PKE` exactly (`roundErrRpVal` on `[-3, 4]` has mean
     `+1/2`, `𝔼[E·S] = 0` by `CBD_μ` symmetry; `roundErrRtVal` on `[-32, 31]` / `[-8, 7]` has mean
     `-1/2`; real `pkeInnerNoiseQ` is divisible by `2 ^ shiftQP = 8`, which changes the exact DP
     DFR by only `~0.13` bits).

## Proof route (Fourier/Bahadur–Rao)

1. Exponentially tilt each single product term `X = E · S` by `r > 1` so `P(∑ X_i ≥ T) =
   M(r)ᴺ · ∑_{k ≥ T} r⁻ᵏ · Q_t(∑ X_i = k)`.
2. Bound the local tilted probability `Q_t(∑ X_i = k) ≤ (1 / π) ∫₀^π ‖φ_t(θ)‖ᴺ dθ` via Fourier
   orthogonality on `[-π, π]` and conjugate symmetry (`pmfProb_piPMF_sum_eq_le_fourier`).
3. Sum the geometric tail `∑_{k ≥ T} r⁻ᵏ ≤ r⁻ᵀ · r / (r - 1)` and condition on `Y = 2^shiftQP · e_cm`
   (`bahadur_rao_zpow_sum_add_asymm_prob_le`).
4. Bound `‖φ_t(θ)‖² ≤ 1 - ∑_{u,w} q_lo(u) q_lo(w) (1 - cos(θ(u - w)))` using `q_lo ≤ Q_t` from
   `M_exact ≤ M_hi`: on `[0, 1/16]` use 1-D moments `m₀..m₄` and `integral_gaussian_Ioi`; on
   `[1/16, 3/32]` use `m₀..m₄` (`32 · 3/32 = 3 < π`); on six intervals covering `[3/32, π]` keep
   only `(0, ±v)` pairs with `v · hi ≤ 3 < π` (or `v = 1` on `[3/2, π]`), yielding `‖φ_t‖ᴺ ≤ 2⁻²⁰`.
-/

namespace Xiphos.Kopis

open Finset MeasureTheory Xiphos.Oracle Xiphos.Security Xiphos.QROM
open scoped BigOperators ENNReal

/-! ## Elementary trigonometric and Gaussian bounds -/

private theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x :=
  Real.sin_le hx

private theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop)
      fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        have hderiv : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
            (-Real.sin t + t) t := by
          convert (Real.hasDerivAt_cos t).sub
            ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)) using 1
          ring
        rw [hderiv.deriv]
        linarith [sin_le_self_of_nonneg ht0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h0
  linarith

private theorem self_sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop)
      fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        have hderiv : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
            (Real.cos t - (1 - t ^ 2 / 2)) t := by
          have hd : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
              (Real.cos t - (1 - (3 * t ^ 2) / 6)) t :=
            (Real.hasDerivAt_sin t).sub
              ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
          convert hd using 1; ring
        rw [hderiv.deriv]
        linarith [one_sub_sq_div_two_le_cos ht0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at h0
  linarith

/-- Fourth-order upper bound on cosine: `cos x ≤ 1 - x² / 2 + x⁴ / 24` for all real `x`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div_24 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (by linarith)
      rw [Real.cos_neg] at this
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]
  intro t ht
  have hmono : MonotoneOn (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop)
      fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        have hderiv : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v)
            (Real.sin u - (u - u ^ 3 / 6)) u := by
          convert (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
            ((hasDerivAt_pow 4 u).div_const 24)).sub (Real.hasDerivAt_cos u) using 1
          ring
        rw [hderiv.deriv]
        linarith [self_sub_cube_div_six_le_sin hu0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp at h0
  linarith

/-- Fourth-order lower bound on `1 - cos x`: `x² / 2 - x⁴ / 24 ≤ 1 - cos x` for all real `x`. -/
theorem one_sub_cos_ge_sq_div_two_sub_pow_four_div_24 (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  linarith [cos_le_one_sub_sq_div_two_add_pow_four_div_24 x]

/-- Monotonicity of `1 - cos` on `[0, π]`. -/
theorem one_sub_cos_mono_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    1 - Real.cos a ≤ 1 - Real.cos b := by
  linarith [Real.strictAntiOn_cos.antitoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab]

/-- Orthogonality of integer Fourier characters on `[-π, π]`. -/
theorem intervalIntegral_exp_I_mul_int (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [two_mul]
  · simp only [hk, ↓reduceIte]
    have hck : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) θ := fun θ _ => by
      have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ) * (k : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).mul_const (k : ℂ)
      have := (hlin.cexp).div_const (Complex.I * (k : ℂ))
      convert this using 1
      field_simp [hck]
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    rw [← sub_div, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    push_cast; ring

/-- Half-line Gaussian tail bound: `(1 / π) ∫₀^{θ₀} exp(-b θ²) dθ ≤ c` when `1 ≤ 4 c² π b`. -/
theorem intervalIntegral_gauss_div_pi_le {b θ₀ c : ℝ}
    (hb : 0 < b) (hθ₀ : 0 ≤ θ₀) (hc : 0 ≤ c) (hsq : 1 ≤ 4 * c ^ 2 * Real.pi * b) :
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..θ₀, Real.exp (-b * θ ^ 2)) ≤ c := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle_ioi : ∫ θ in (0 : ℝ)..θ₀, Real.exp (-b * θ ^ 2) ≤
      ∫ θ in Set.Ioi (0 : ℝ), Real.exp (-b * θ ^ 2) := by
    rw [intervalIntegral.integral_of_le hθ₀]
    exact setIntegral_mono_set
      ((integrable_exp_neg_mul_sq hb).integrableOn)
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (Set.Ioc_subset_Ioi_self.eventuallyLE)
  rw [integral_gaussian_Ioi b] at hle_ioi
  calc (1 / Real.pi) * ∫ θ in (0 : ℝ)..θ₀, Real.exp (-b * θ ^ 2)
      ≤ (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) :=
        mul_le_mul_of_nonneg_left hle_ioi (by positivity)
    _ ≤ c := by
        have hsqrt_le : Real.sqrt (Real.pi / b) ≤ 2 * c * Real.pi := by
          rw [Real.sqrt_le_left (by positivity)]
          rw [div_le_iff₀ hb]
          nlinarith [mul_le_mul_of_nonneg_left hsq hpi.le]
        rw [show (1 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) =
            Real.sqrt (Real.pi / b) / (2 * Real.pi) by ring, div_le_iff₀ (by positivity)]
        linarith

/-! ## Generic Fourier / Bahadur–Rao tail bound for discrete i.i.d. sums -/

section FourierBR

variable {α : Type*} [Fintype α]

/-- Positivity of the single-term MGF `pmfExpect D (fun a => r ^ X a)` for `r > 0`. -/
theorem pmfExpect_zpow_pos (D : PMF α) (X : α → ℤ) {r : ℝ} (hr : 0 < r) :
    0 < pmfExpect D (fun a => r ^ X a) := by
  unfold pmfExpect
  have hsum : ∑ a : α, (D a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one D a),
      ← tsum_fintype (L := SummationFilter.unconditional α), D.tsum_coe, ENNReal.toReal_one]
  have ⟨a₀, ha₀⟩ : ∃ a : α, 0 < (D a).toReal := by
    by_contra h; push Not at h
    have hz : ∑ a : α, (D a).toReal ≤ 0 := Finset.sum_nonpos fun a _ => h a
    linarith
  exact lt_of_lt_of_le (mul_pos ha₀ (zpow_pos hr (X a₀)))
    (Finset.single_le_sum (f := fun a => (D a).toReal * r ^ X a)
      (fun a _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hr.le _)) (Finset.mem_univ a₀))

/-- Exponentially tilted PMF assigning weight `(D a * r ^ (X a)) / E[r ^ X]`. -/
noncomputable def tiltedPMF (D : PMF α) (X : α → ℤ) (r : ℝ) (hr : 0 < r) : PMF α :=
  let Z := pmfExpect D (fun a => r ^ X a)
  have hZ : 0 < Z := pmfExpect_zpow_pos D X hr
  PMF.ofFintype (fun a => ENNReal.ofReal ((D a).toReal * r ^ X a / Z)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
      div_nonneg (mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hr.le _)) hZ.le]
    rw [show ∑ a : α, (D a).toReal * r ^ X a / Z = (∑ a : α, (D a).toReal * r ^ X a) / Z by
      rw [← Finset.sum_div]]
    change ENNReal.ofReal (Z / Z) = 1
    rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Pointwise evaluation of `tiltedPMF` as a real number. -/
theorem tiltedPMF_toReal (D : PMF α) (X : α → ℤ) (r : ℝ) (hr : 0 < r) (a : α) :
    (tiltedPMF D X r hr a).toReal = (D a).toReal * r ^ X a / pmfExpect D (fun a' => r ^ X a') := by
  have hZ := pmfExpect_zpow_pos D X hr
  unfold tiltedPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hr.le _)) hZ.le)]

/-- Characteristic function of the exponentially tilted variable `X` under `tiltedPMF D X r`. -/
noncomputable def tiltCharFn (D : PMF α) (X : α → ℤ) (r : ℝ) (θ : ℝ) : ℂ :=
  let Z := pmfExpect D (fun a => r ^ X a)
  ∑ a : α, (((D a).toReal * r ^ X a / Z : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (X a : ℂ))

private theorem tiltCharFn_neg (D : PMF α) (X : α → ℤ) (r : ℝ) (θ : ℝ) :
    tiltCharFn D X r (-θ) = starRingEnd ℂ (tiltCharFn D X r θ) := by
  unfold tiltCharFn
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  simp [Complex.conj_I]

private theorem norm_tiltCharFn_neg (D : PMF α) (X : α → ℤ) (r : ℝ) (θ : ℝ) :
    ‖tiltCharFn D X r (-θ)‖ = ‖tiltCharFn D X r θ‖ := by
  rw [tiltCharFn_neg, Complex.norm_conj]

private theorem continuous_tiltCharFn (D : PMF α) (X : α → ℤ) (r : ℝ) :
    Continuous (tiltCharFn D X r) := by
  unfold tiltCharFn; fun_prop

/-- **Fourier local probability bound:** `Q_t[∑_{i:Fin N} X_i = k] ≤ (1/π) ∫₀^π ‖φ_t(θ)‖ᴺ dθ`. -/
theorem pmfProb_piPMF_sum_eq_le_fourier {N : ℕ} (D : PMF α) (X : α → ℤ)
    {r : ℝ} (hr : 0 < r) (k : ℤ) {C : ℝ}
    (hC : (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, ‖tiltCharFn D X r θ‖ ^ N) ≤ C) :
    pmfProb (piPMF fun _ : Fin N => tiltedPMF D X r hr)
        (fun x => ∑ i : Fin N, X (x i) = k) ≤ C := by
  let Q := tiltedPMF D X r hr
  let φ := tiltCharFn D X r
  have hQ_eq : ∀ a : α, (Q a).toReal = (D a).toReal * r ^ X a / pmfExpect D (fun a' => r ^ X a') :=
    tiltedPMF_toReal D X r hr
  have hφ_pow : ∀ θ : ℝ,
      φ θ ^ N = ∑ x : Fin N → α,
        ((piPMF (fun _ : Fin N => Q) x).toReal : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * ((∑ i : Fin N, X (x i) : ℤ) : ℂ)) := fun θ => by
    have hprod : φ θ ^ N = ∏ _i : Fin N, ∑ a : α,
        ((Q a).toReal : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (X a : ℂ)) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, φ, tiltCharFn, hQ_eq]
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, piPMF_apply, ENNReal.toReal_prod]
    push_cast
    congr 1; congr 1
    rw [Finset.mul_sum]
  have hint_term : ∀ x : Fin N → α, IntervalIntegrable
      (fun θ : ℝ => ((piPMF (fun _ : Fin N => Q) x).toReal : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ) * (((∑ i : Fin N, X (x i)) - k : ℤ) : ℂ)))
      volume (-Real.pi) Real.pi := fun x =>
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hrepr : ((2 * Real.pi * pmfProb (piPMF fun _ : Fin N => Q)
        (fun x => ∑ i : Fin N, X (x i) = k) : ℝ) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℂ))) * φ θ ^ N := by
    have hfun : (fun θ : ℝ => Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℂ))) * φ θ ^ N) =
        fun θ : ℝ => ∑ x : Fin N → α,
          ((piPMF (fun _ : Fin N => Q) x).toReal : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (((∑ i : Fin N, X (x i)) - k : ℤ) : ℂ)) := by
      funext θ; rw [hφ_pow θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfun, intervalIntegral.integral_finsetSum fun x _ => hint_term x]
    unfold pmfProb; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,
      show (∫ θ : ℝ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (θ : ℂ) * (∑ i : Fin N, (X (x i) : ℂ) - (k : ℂ)))) =
      ∫ θ : ℝ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (θ : ℂ) * (((∑ i : Fin N, X (x i)) - k : ℤ) : ℂ)) from
      intervalIntegral.integral_congr fun θ _ => by push_cast; rfl,
      intervalIntegral_exp_I_mul_int]
    by_cases hx : ∑ i : Fin N, X (x i) = k
    · simp [hx]; ring
    · simp [hx, sub_ne_zero.mpr hx]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnorm_le : ‖∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℂ))) * φ θ ^ N‖ ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖φ θ‖ ^ N := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun θ : ℝ => Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℂ))) * φ θ ^ N)
      (by linarith : -Real.pi ≤ Real.pi)
    refine h1.trans_eq (intervalIntegral.integral_congr fun θ _ => ?_)
    rw [norm_mul, norm_pow]
    have hunit : ‖Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (θ : ℂ) * (k : ℂ)) = ((-(θ * (k : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hunit, one_mul]
  have heven : ∫ θ in (-Real.pi)..Real.pi, ‖φ θ‖ ^ N =
      2 * ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ N := by
    have hcont : Continuous (fun θ : ℝ => ‖φ θ‖ ^ N) := (continuous_tiltCharFn D X r).norm.pow N
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
    have hneg : ∫ θ in (-Real.pi)..0, ‖φ θ‖ ^ N = ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ N := by
      have := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => ‖φ θ‖ ^ N) (a := 0) (b := Real.pi)
      simp only [neg_zero] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun θ _ => by rw [norm_tiltCharFn_neg]
    rw [hneg]; ring
  have hprob_nn : 0 ≤ pmfProb (piPMF fun _ : Fin N => Q) (fun x => ∑ i : Fin N, X (x i) = k) :=
    pmfProb_nonneg _ _
  have h2pi_prob : 2 * Real.pi * pmfProb (piPMF fun _ : Fin N => Q)
        (fun x => ∑ i : Fin N, X (x i) = k) ≤
      2 * ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ N := by
    have := congrArg norm hrepr
    rw [Complex.norm_of_nonneg (by positivity)] at this
    linarith [hnorm_le, heven]
  calc pmfProb (piPMF fun _ : Fin N => Q) (fun x => ∑ i : Fin N, X (x i) = k)
      = (2 * Real.pi * pmfProb (piPMF fun _ : Fin N => Q)
          (fun x => ∑ i : Fin N, X (x i) = k)) / (2 * Real.pi) := by field_simp
    _ ≤ (2 * ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ N) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h2pi_prob (by positivity)
    _ = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ N := by ring
    _ ≤ C := hC

/-- **Fourier/Bahadur–Rao upper-tail inequality** for `N` i.i.d. integer random variables:
`Pr[T ≤ ∑ X_i] ≤ C · (r / (r - 1)) · r⁻ᵀ · E[r ^ X]ᴺ`. -/
theorem pmfProb_piPMF_sum_ge_le_fourier {N : ℕ} (D : PMF α) (X : α → ℤ)
    {r : ℝ} (hr : 1 < r) (T : ℤ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, ‖tiltCharFn D X r θ‖ ^ N) ≤ C) :
    pmfProb (piPMF fun _ : Fin N => D) (fun x => T ≤ ∑ i : Fin N, X (x i)) ≤
      C * (r / (r - 1)) * r ^ (-T) * (pmfExpect D (fun a => r ^ X a)) ^ N := by
  have hrpos : 0 < r := by linarith
  set Z := pmfExpect D (fun a => r ^ X a) with hZdef
  have hZpos : 0 < Z := pmfExpect_zpow_pos D X hrpos
  let Q := tiltedPMF D X r hrpos
  have hchange : ∀ x : Fin N → α,
      (piPMF (fun _ : Fin N => D) x).toReal =
        Z ^ N * r ^ (-(∑ i : Fin N, X (x i))) * (piPMF (fun _ : Fin N => Q) x).toReal := fun x => by
    simp only [piPMF_apply, ENNReal.toReal_prod, Q, tiltedPMF_toReal]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : ∏ i : Fin N, r ^ X (x i) = r ^ (∑ i : Fin N, X (x i)) := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hrpos.ne', ih]
    rw [hpow, zpow_neg, ← hZdef]
    field_simp [hZpos.ne', (zpow_pos hrpos (∑ i : Fin N, X (x i))).ne']
  let vals : Finset ℤ := (Finset.univ.image (fun x : Fin N → α => ∑ i : Fin N, X (x i))).filter (T ≤ ·)
  have hgroup : pmfProb (piPMF fun _ : Fin N => D) (fun x => T ≤ ∑ i : Fin N, X (x i)) =
      ∑ k ∈ vals, Z ^ N * r ^ (-k) *
        pmfProb (piPMF fun _ : Fin N => Q) (fun x => ∑ i : Fin N, X (x i) = k) := by
    unfold pmfProb
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : T ≤ ∑ i : Fin N, X (x i)
    · have hmem : ∑ i : Fin N, X (x i) ∈ vals :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hx⟩
      rw [ite_eq_left_iff.mpr fun h => absurd hx h, Finset.sum_eq_single (∑ i : Fin N, X (x i))]
      · simp [hchange x]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd hmem h
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have hne : ∑ i : Fin N, X (x i) ≠ k := fun heq =>
        hx (heq ▸ (Finset.mem_filter.mp hk).2)
      simp [hne]
  rw [hgroup]
  have hbound_k : ∀ k ∈ vals,
      Z ^ N * r ^ (-k) * pmfProb (piPMF fun _ : Fin N => Q) (fun x => ∑ i : Fin N, X (x i) = k) ≤
        Z ^ N * C * r ^ (-k) := fun k _ => by
    have hloc := pmfProb_piPMF_sum_eq_le_fourier D X hrpos k hC
    calc Z ^ N * r ^ (-k) * pmfProb (piPMF fun _ : Fin N => Q) (fun x => ∑ i : Fin N, X (x i) = k)
        ≤ Z ^ N * r ^ (-k) * C :=
          mul_le_mul_of_nonneg_left hloc (mul_nonneg (pow_nonneg hZpos.le N) (zpow_nonneg hrpos.le _))
      _ = Z ^ N * C * r ^ (-k) := by ring
  refine (Finset.sum_le_sum hbound_k).trans ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ vals, r ^ (-k) ≤ r ^ (-T) * (r / (r - 1)) := by
    by_cases hne : vals.Nonempty
    · let K : ℤ := vals.max' hne
      have hsub : vals ⊆ (Finset.range (K - T + 1).toNat).image (fun j : ℕ => T + (j : ℤ)) := by
        intro k hk
        have hkT : T ≤ k := (Finset.mem_filter.mp hk).2
        have hkK : k ≤ K := Finset.le_max' vals k hk
        refine Finset.mem_image.mpr ⟨(k - T).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zpow_nonneg hrpos.le _).trans ?_
      rw [Finset.sum_image fun _ _ _ _ h => by omega]
      have hrew : ∑ j ∈ Finset.range (K - T + 1).toNat, r ^ (-(T + (j : ℤ))) =
          r ^ (-T) * ∑ j ∈ Finset.range (K - T + 1).toNat, (r⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show -(T + (j : ℤ)) = -T + -(j : ℤ) by ring, zpow_add₀ hrpos.ne',
          zpow_neg r (j : ℤ), zpow_natCast r j, inv_pow]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hrpos.le _)
      have hlt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
      have hne1 : r⁻¹ ≠ 1 := ne_of_lt hlt1
      rw [geom_sum_eq hne1]
      have hden_ne : r⁻¹ - 1 ≠ 0 := by linarith
      have hden_ne' : 1 - r⁻¹ ≠ 0 := by linarith
      calc ((r⁻¹) ^ (K - T + 1).toNat - 1) / (r⁻¹ - 1)
          = (1 - (r⁻¹) ^ (K - T + 1).toNat) / (1 - r⁻¹) := by
              rw [div_eq_div_iff hden_ne hden_ne']; ring
        _ ≤ 1 / (1 - r⁻¹) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (inv_nonneg.mpr hrpos.le) (K - T + 1).toNat]) (by linarith)
        _ = r / (r - 1) := by
            have hr1 : r - 1 ≠ 0 := by linarith
            field_simp [hrpos.ne', hr1, hden_ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact mul_nonneg (zpow_nonneg hrpos.le _) (div_nonneg hrpos.le (sub_pos.mpr hr).le)
  exact (mul_le_mul_of_nonneg_left hgeom (mul_nonneg (pow_nonneg hZpos.le N) hC_nn)).trans_eq (by ring)

/-- **Fourier/Bahadur–Rao asymmetric two-sided tail bound** for `∑ X_i + Y` with independent `Y`. -/
theorem bahadur_rao_zpow_sum_add_asymm_prob_le {N : ℕ} {β : Type*} [Fintype β]
    (D : PMF α) (ν : PMF β) (X : α → ℤ) (Y : β → ℤ)
    {r : ℝ} (hr : 1 < r) (T : ℤ) {C : ℝ} (hC_nn : 0 ≤ C)
    (hC_pos : (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, ‖tiltCharFn D X r θ‖ ^ N) ≤ C)
    (hC_neg : (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, ‖tiltCharFn D (fun a => -X a) r θ‖ ^ N) ≤ C)
    (hsym_mgf : pmfExpect D (fun a => r ^ (-X a)) = pmfExpect D (fun a => r ^ X a)) :
    pmfProb (prodPMF (piPMF fun _ : Fin N => D) ν)
        (fun p => (∑ i : Fin N, X (p.1 i)) + Y p.2 < -T ∨ T ≤ (∑ i : Fin N, X (p.1 i)) + Y p.2) ≤
      C * (r / (r - 1)) *
        (r ^ (-T) * (pmfExpect D (fun a => r ^ X a)) ^ N * pmfExpect ν (fun b => r ^ Y b) +
         r ^ (-(T + 1)) * (pmfExpect D (fun a => r ^ X a)) ^ N * pmfExpect ν (fun b => r ^ (-Y b))) := by
  have hrpos : 0 < r := by linarith
  have hup_generic : ∀ (X' : α → ℤ) (Y' : β → ℤ) (T' : ℤ),
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, ‖tiltCharFn D X' r θ‖ ^ N) ≤ C →
      pmfProb (prodPMF (piPMF fun _ : Fin N => D) ν)
          (fun p => T' ≤ (∑ i : Fin N, X' (p.1 i)) + Y' p.2) ≤
        C * (r / (r - 1)) *
          (r ^ (-T') * (pmfExpect D (fun a => r ^ X' a)) ^ N * pmfExpect ν (fun b => r ^ Y' b)) := by
    intro X' Y' T' hC'
    have hsplit : pmfProb (prodPMF (piPMF fun _ : Fin N => D) ν)
        (fun p => T' ≤ (∑ i : Fin N, X' (p.1 i)) + Y' p.2) =
      ∑ b : β, (ν b).toReal *
        pmfProb (piPMF fun _ : Fin N => D) (fun x => T' - Y' b ≤ ∑ i : Fin N, X' (x i)) := by
      unfold pmfProb; rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [prodPMF_apply, ENNReal.toReal_mul]
      by_cases h : T' ≤ (∑ i : Fin N, X' (x i)) + Y' b
      · rw [ite_eq_left_iff.mpr fun h' => absurd h h',
          ite_eq_left_iff.mpr fun h' => absurd (by omega) h']; ring
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h,
          ite_eq_right_iff.mpr fun h' => absurd (by omega) h]; ring
    rw [hsplit]
    calc ∑ b : β, (ν b).toReal *
            pmfProb (piPMF fun _ : Fin N => D) (fun x => T' - Y' b ≤ ∑ i : Fin N, X' (x i))
        ≤ ∑ b : β, (ν b).toReal *
            (C * (r / (r - 1)) * r ^ (-(T' - Y' b)) * (pmfExpect D (fun a => r ^ X' a)) ^ N) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (pmfProb_piPMF_sum_ge_le_fourier D X' hr (T' - Y' b) hC_nn hC') ENNReal.toReal_nonneg
      _ = C * (r / (r - 1)) *
            (r ^ (-T') * (pmfExpect D (fun a => r ^ X' a)) ^ N * pmfExpect ν (fun b => r ^ Y' b)) := by
          unfold pmfExpect
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [show -(T' - Y' b) = -T' + Y' b by ring, zpow_add₀ hrpos.ne']; ring
  have hup := hup_generic X Y T hC_pos
  have hlo : pmfProb (prodPMF (piPMF fun _ : Fin N => D) ν)
        (fun p => (∑ i : Fin N, X (p.1 i)) + Y p.2 ≤ -(T + 1)) ≤
      C * (r / (r - 1)) *
        (r ^ (-(T + 1)) * (pmfExpect D (fun a => r ^ X a)) ^ N * pmfExpect ν (fun b => r ^ (-Y b))) := by
    have h1 := pmfProb_mono (prodPMF (piPMF fun _ : Fin N => D) ν)
      (E₁ := fun p => (∑ i : Fin N, X (p.1 i)) + Y p.2 ≤ -(T + 1))
      (E₂ := fun p => T + 1 ≤ (∑ i : Fin N, -X (p.1 i)) + (-Y p.2))
      fun _ hp => by rw [Finset.sum_neg_distrib]; omega
    have h2 := hup_generic (fun a => -X a) (fun b => -Y b) (T + 1) hC_neg
    rw [hsym_mgf] at h2
    exact h1.trans h2
  refine ((pmfProb_mono (prodPMF (piPMF fun _ : Fin N => D) ν)
    (E₁ := fun p => (∑ i : Fin N, X (p.1 i)) + Y p.2 < -T ∨ T ≤ (∑ i : Fin N, X (p.1 i)) + Y p.2)
    (E₂ := fun p => T ≤ (∑ i : Fin N, X (p.1 i)) + Y p.2 ∨ (∑ i : Fin N, X (p.1 i)) + Y p.2 ≤ -(T + 1))
    fun _ hp => by rcases hp with h | h <;> [exact Or.inr (by omega); exact Or.inl h]).trans
    (pmfProb_or_le _ _ _)).trans ((add_le_add hup hlo).trans_eq (by ring))

/-- Lower-bounding probabilities in the double-sum cosine expansion yields a valid upper bound on
`‖∑ q_u exp(i θ v_u)‖²`. -/
theorem norm_sum_weighted_exp_sq_le_of_le {ι : Type*} [Fintype ι]
    (q q_lo : ι → ℝ) (v : ι → ℤ) (θ : ℝ)
    (hsum : ∑ u : ι, q u = 1) (hlo_nn : ∀ u, 0 ≤ q_lo u) (hlo : ∀ u, q_lo u ≤ q u) :
    ‖∑ u : ι, (q u : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (v u : ℂ))‖ ^ 2 ≤
      1 - ∑ u : ι, ∑ w : ι, q_lo u * q_lo w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ))) := by
  let z : ℂ := ∑ u : ι, (q u : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (v u : ℂ))
  have hnorm_eq : ‖z‖ ^ 2 = ∑ u : ι, ∑ w : ι, q u * q w * Real.cos (θ * ((v u - v w : ℤ) : ℝ)) := by
    have hz : (‖z‖ ^ 2 : ℝ) = (z * starRingEnd ℂ z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hz]
    simp only [z, map_sum, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    have hexp : Complex.exp (Complex.I * (θ : ℂ) * (v u : ℂ)) *
        Complex.exp (starRingEnd ℂ (Complex.I * (θ : ℂ) * (v w : ℂ))) =
        Complex.exp (((θ * ((v u - v w : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      simp [Complex.conj_I]; ring
    have hmul_eq : (q u : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (v u : ℂ)) *
          starRingEnd ℂ ((q w : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (v w : ℂ))) =
        ((q u * q w : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ : ℂ) * (v u : ℂ)) *
          Complex.exp (starRingEnd ℂ (Complex.I * (θ : ℂ) * (v w : ℂ)))) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; push_cast; ring
    have hre := congrArg Complex.re hmul_eq
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at hre
    exact hre
  have h1_eq : (1 : ℝ) = ∑ u : ι, ∑ w : ι, q u * q w := by
    simp_rw [← Finset.mul_sum, hsum, mul_one, hsum]
  rw [hnorm_eq, show (∑ u : ι, ∑ w : ι, q u * q w * Real.cos (θ * ((v u - v w : ℤ) : ℝ))) =
      1 - ∑ u : ι, ∑ w : ι, q u * q w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ))) from
    by
      calc ∑ u : ι, ∑ w : ι, q u * q w * Real.cos (θ * ((v u - v w : ℤ) : ℝ))
          = (∑ u : ι, ∑ w : ι, q u * q w) -
            ∑ u : ι, ∑ w : ι, q u * q w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ))) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun u _ => by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun w _ => by ring
        _ = 1 - ∑ u : ι, ∑ w : ι, q u * q w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ))) := by
              rw [← h1_eq]]
  refine sub_le_sub_left (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_) 1
  have hcos_nn : 0 ≤ 1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ)) := by linarith [Real.cos_le_one (θ * ((v u - v w : ℤ) : ℝ))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hlo u) (hlo w) (hlo_nn w) ((hlo_nn u).trans (hlo u))) hcos_nn

/-- 1-D moment identity reducing the fourth-order quadratic sum to `m₀..m₄`. -/
theorem double_sum_taylor_eq_moments {ι : Type*} [Fintype ι] (q : ι → ℝ) (v : ι → ℤ) (θ : ℝ) :
    let m0 := ∑ u : ι, q u
    let m1 := ∑ u : ι, q u * (v u : ℝ)
    let m2 := ∑ u : ι, q u * (v u : ℝ) ^ 2
    let m3 := ∑ u : ι, q u * (v u : ℝ) ^ 3
    let m4 := ∑ u : ι, q u * (v u : ℝ) ^ 4
    ∑ u : ι, ∑ w : ι, q u * q w *
        ((θ * ((v u - v w : ℤ) : ℝ)) ^ 2 / 2 - (θ * ((v u - v w : ℤ) : ℝ)) ^ 4 / 24) =
      (m2 * m0 - m1 ^ 2) * θ ^ 2 - (2 * m4 * m0 - 8 * m3 * m1 + 6 * m2 ^ 2) / 24 * θ ^ 4 := by
  intro m0 m1 m2 m3 m4
  have hrew1 : ∀ u w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 2 / 2 =
      (θ ^ 2 / 2) * ((q u * (v u : ℝ) ^ 2) * q w - 2 * ((q u * (v u : ℝ)) * (q w * (v w : ℝ))) +
        q u * (q w * (v w : ℝ) ^ 2)) := fun u w => by push_cast; ring
  have hrew2 : ∀ u w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 4 / 24 =
      (θ ^ 4 / 24) * ((q u * (v u : ℝ) ^ 4) * q w - 4 * ((q u * (v u : ℝ) ^ 3) * (q w * (v w : ℝ))) +
        6 * ((q u * (v u : ℝ) ^ 2) * (q w * (v w : ℝ) ^ 2)) -
        4 * ((q u * (v u : ℝ)) * (q w * (v w : ℝ) ^ 3)) +
        q u * (q w * (v w : ℝ) ^ 4)) := fun u w => by push_cast; ring
  have hsep : ∀ (f g : ι → ℝ), ∑ u : ι, ∑ w : ι, f u * g w = (∑ u : ι, f u) * (∑ w : ι, g w) :=
    fun f g => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hsum1 : ∑ u : ι, ∑ w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 2 / 2 =
      (m2 * m0 - m1 ^ 2) * θ ^ 2 := by
    have hsplit : ∑ u : ι, ∑ w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 2 / 2 =
        (θ ^ 2 / 2) * (∑ u : ι, ∑ w : ι, (q u * (v u : ℝ) ^ 2) * q w -
          2 * ∑ u : ι, ∑ w : ι, (q u * (v u : ℝ)) * (q w * (v w : ℝ)) +
          ∑ u : ι, ∑ w : ι, q u * (q w * (v w : ℝ) ^ 2)) := by
      simp_rw [hrew1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hsep, hsep, hsep]; change (θ ^ 2 / 2) * (m2 * m0 - 2 * (m1 * m1) + m0 * m2) = _; ring
  have hsum2 : ∑ u : ι, ∑ w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 4 / 24 =
      (2 * m4 * m0 - 8 * m3 * m1 + 6 * m2 ^ 2) / 24 * θ ^ 4 := by
    have hsplit : ∑ u : ι, ∑ w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 4 / 24 =
        (θ ^ 4 / 24) * (∑ u : ι, ∑ w : ι, (q u * (v u : ℝ) ^ 4) * q w -
          4 * ∑ u : ι, ∑ w : ι, (q u * (v u : ℝ) ^ 3) * (q w * (v w : ℝ)) +
          6 * ∑ u : ι, ∑ w : ι, (q u * (v u : ℝ) ^ 2) * (q w * (v w : ℝ) ^ 2) -
          4 * ∑ u : ι, ∑ w : ι, (q u * (v u : ℝ)) * (q w * (v w : ℝ) ^ 3) +
          ∑ u : ι, ∑ w : ι, q u * (q w * (v w : ℝ) ^ 4)) := by
      simp_rw [hrew2, ← Finset.mul_sum]; congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hsep, hsep, hsep, hsep, hsep]
    change (θ ^ 4 / 24) * (m4 * m0 - 4 * (m3 * m1) + 6 * (m2 * m2) - 4 * (m1 * m3) + m0 * m4) = _; ring
  calc ∑ u : ι, ∑ w : ι, q u * q w *
          ((θ * ((v u - v w : ℤ) : ℝ)) ^ 2 / 2 - (θ * ((v u - v w : ℤ) : ℝ)) ^ 4 / 24)
      = (∑ u : ι, ∑ w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 2 / 2) -
        (∑ u : ι, ∑ w : ι, q u * q w * (θ * ((v u - v w : ℤ) : ℝ)) ^ 4 / 24) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
    _ = (m2 * m0 - m1 ^ 2) * θ ^ 2 - (2 * m4 * m0 - 8 * m3 * m1 + 6 * m2 ^ 2) / 24 * θ ^ 4 := by
          rw [hsum1, hsum2]

end FourierBR

/-! ## Master Kopis Bahadur–Rao bound and concrete Kopis-768 / Kopis-1024 certificates -/

private theorem prodTerm_tiltCharFn_neg (P : XiphosParams) (r : ℝ) (θ : ℝ) :
    ‖tiltCharFn (prodTermSamplePMF P) (fun p => -prodTermVal P p) r θ‖ =
      ‖tiltCharFn (prodTermSamplePMF P) (prodTermVal P) r θ‖ := by
  have heq : tiltCharFn (prodTermSamplePMF P) (fun p => -prodTermVal P p) r θ =
      tiltCharFn (prodTermSamplePMF P) (prodTermVal P) r θ := by
    unfold tiltCharFn
    rw [prodTerm_mgf_neg P r]
    rw [show prodTermSamplePMF P = prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) from rfl]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
    change (((prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) (e, s)).toReal *
        r ^ (-(prodTermVal P (e, s))) / _ : ℝ) : ℂ) * _ =
      (((prodPMF (roundErrRpIndexPMF P) (cbdPMF P.μ) (e, Fin.rev s)).toReal *
        r ^ (prodTermVal P (e, Fin.rev s)) / _ : ℝ) : ℂ) * _
    have hval : prodTermVal P (e, Fin.rev s) = -prodTermVal P (e, s) := by
      unfold prodTermVal; rw [cbdVal_rev P.hμ_even s, mul_neg]
    rw [prodPMF_apply, prodPMF_apply, cbdPMF_rev, hval]
    congr 1; exact congrArg Complex.exp (by
      change Complex.I * (θ : ℂ) * ((-prodTermVal P (e, s) : ℤ) : ℂ) =
        Complex.I * (θ : ℂ) * (prodTermVal P (e, Fin.rev s) : ℂ)
      rw [hval])
  rw [heq]

/-- **Master rational Fourier/Bahadur–Rao bound for a single Kopis noise coefficient.**
Tightens `kopis_single_coeff_chernoff_prob_le` by the factor `C * (r / (r - 1))` (~`2⁻⁵` for Kopis). -/
theorem kopis_single_coeff_bahadur_rao_prob_le (P : XiphosParams) {r M C : ℚ}
    (hr : 1 < r) (hM : prodTermRatMGF P r ≤ M) (hC_nn : 0 ≤ C)
    (hmargin : 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1) ≤ P.q / 4)
    (hC : (1 / Real.pi) *
      (∫ θ in (0 : ℝ)..Real.pi, ‖tiltCharFn (prodTermSamplePMF P) (prodTermVal P) (r : ℝ) θ‖ ^
        kopisInnerTerms P) ≤ (C : ℝ)) :
    pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤
      (((C * (r / (r - 1))) *
        (M ^ kopisInnerTerms P / r ^ (P.q / 4 - 2 ^ P.shiftQP * 2 ^ (P.shiftPT - 1))) *
        ((1 + r ^ (2 ^ P.shiftQP - 1)) / ((2 ^ P.shiftPT : ℚ) * (r ^ (2 ^ P.shiftQP) - 1))) : ℚ) : ℝ) := by
  set N : ℕ := kopisInnerTerms P; set S : ℕ := 2 ^ P.shiftQP
  set L : ℕ := 2 ^ (P.shiftPT - 1); set Q : ℕ := P.q / 4
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hCR_nn : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_nn
  have hC_neg : (1 / Real.pi) *
      (∫ θ in (0 : ℝ)..Real.pi,
        ‖tiltCharFn (prodTermSamplePMF P) (fun p => -prodTermVal P p) (r : ℝ) θ‖ ^ N) ≤ (C : ℝ) := by
    simpa only [prodTerm_tiltCharFn_neg] using hC
  have hbr := bahadur_rao_zpow_sum_add_asymm_prob_le
    (prodTermSamplePMF P) (roundErrRtIndexPMF P) (prodTermVal P)
    (fun k => ((S : ℕ) : ℤ) * roundErrRtVal P k) hrR (Q : ℤ) hCR_nn hC hC_neg
    (prodTerm_mgf_neg P (r : ℝ))
  have hMnn : (0 : ℝ) ≤ (prodTermRatMGF P r : ℝ) := by
    rw [← pmfExpect_prodTerm_zpow_eq P r]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  have hMR : (prodTermRatMGF P r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpow := pow_le_pow_left₀ hMnn hMR N
  rw [pmfExpect_prodTerm_zpow_eq P r] at hbr
  have hcm_nn : ∀ f : Fin (2 ^ P.shiftPT) → ℤ,
      0 ≤ pmfExpect (roundErrRtIndexPMF P) (fun k => (r : ℝ) ^ (f k)) := fun _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (zpow_nonneg hrpos.le _)
  have hup := mul_le_mul (mul_le_mul_of_nonneg_left hMpow (zpow_nonneg hrpos.le (-(Q : ℤ))))
    (pmfExpect_roundErrRt_zpow_le P hr) (hcm_nn _)
    (mul_nonneg (zpow_nonneg hrpos.le (-(Q : ℤ))) (pow_nonneg (hMnn.trans hMR) N))
  have hlo := mul_le_mul (mul_le_mul_of_nonneg_left hMpow (zpow_nonneg hrpos.le (-((Q : ℤ) + 1))))
    (pmfExpect_roundErrRt_neg_zpow_le P hr) (hcm_nn _)
    (mul_nonneg (zpow_nonneg hrpos.le (-((Q : ℤ) + 1))) (pow_nonneg (hMnn.trans hMR) N))
  have hpref_nn : 0 ≤ (C : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) :=
    mul_nonneg hCR_nn (div_nonneg hrpos.le (sub_pos.mpr hrR).le)
  refine hbr.trans ((mul_le_mul_of_nonneg_left (add_le_add hup hlo) hpref_nn).trans_eq ?_)
  have hSpos : 1 ≤ S := Nat.two_pow_pos P.shiftQP
  have hc1 : (r : ℝ) ^ (-(Q : ℤ)) * (r : ℝ) ^ (S * L) = ((r : ℝ) ^ (Q - S * L))⁻¹ := by
    rw [← zpow_natCast (r : ℝ) (S * L), ← zpow_add₀ hrpos.ne', ← zpow_natCast (r : ℝ) (Q - S * L), ← zpow_neg]
    congr 1; omega
  have hc2 : (r : ℝ) ^ (-((Q : ℤ) + 1)) * (r : ℝ) ^ (S * L + S) =
      ((r : ℝ) ^ (Q - S * L))⁻¹ * (r : ℝ) ^ (S - 1) := by
    rw [← zpow_natCast (r : ℝ) (S * L + S), ← zpow_add₀ hrpos.ne', ← zpow_natCast (r : ℝ) (Q - S * L),
      ← zpow_neg, ← zpow_natCast (r : ℝ) (S - 1), ← zpow_add₀ hrpos.ne']
    congr 1; omega
  push_cast
  calc (C : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) *
        ((r : ℝ) ^ (-(Q : ℤ)) * (M : ℝ) ^ N * ((r : ℝ) ^ (S * L) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) +
         (r : ℝ) ^ (-((Q : ℤ) + 1)) * (M : ℝ) ^ N * ((r : ℝ) ^ (S * L + S) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))))
      = (C : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) * ((M : ℝ) ^ N / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) *
          ((r : ℝ) ^ (-(Q : ℤ)) * (r : ℝ) ^ (S * L) + (r : ℝ) ^ (-((Q : ℤ) + 1)) * (r : ℝ) ^ (S * L + S)) := by ring
    _ = (C : ℝ) * ((r : ℝ) / ((r : ℝ) - 1)) *
          ((M : ℝ) ^ N / (r : ℝ) ^ (Q - S * L)) *
          ((1 + (r : ℝ) ^ (S - 1)) / (2 ^ P.shiftPT * ((r : ℝ) ^ S - 1))) := by rw [hc1, hc2]; ring

/-- Helper converting a uniform Gaussian + tail bound on `‖φ‖ᴺ` into the integral bound. -/
private theorem charFn_integral_le_of_split {f : ℝ → ℝ} {N : ℕ} {b : ℝ}
    (hf_cont : Continuous f) (_hf_nn : ∀ θ, 0 ≤ f θ)
    (hb : 0 < b) (hsq : 1 ≤ 4 * (3 / 1000 : ℝ) ^ 2 * Real.pi * b)
    (hhead : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 16), f θ ^ N ≤ Real.exp (-b * θ ^ 2))
    (htail : ∀ θ ∈ Set.Icc (1 / 16 : ℝ) Real.pi, f θ ^ N ≤ (2 ^ 20 : ℝ)⁻¹) :
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, f θ ^ N) ≤ ((3 / 1000 + (2 ^ 20 : ℚ)⁻¹ : ℚ) : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h16_le : (1 / 16 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcontN : Continuous (fun θ => f θ ^ N) := hf_cont.pow N
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcontN.intervalIntegrable 0 (1 / 16)) (hcontN.intervalIntegrable (1 / 16) Real.pi),
    mul_add]
  have hi1 : (1 / Real.pi) * (∫ θ in (0 : ℝ)..(1 / 16), f θ ^ N) ≤ 3 / 1000 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (hcontN.intervalIntegrable 0 (1 / 16))
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-b * θ ^ 2)).intervalIntegrable (μ := volume) 0 (1 / 16))
      hhead
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans
      (intervalIntegral_gauss_div_pi_le hb (by norm_num) (by norm_num) hsq)
  have hi2 : (1 / Real.pi) * (∫ θ in (1 / 16 : ℝ)..Real.pi, f θ ^ N) ≤ (2 ^ 20 : ℝ)⁻¹ := by
    have hmono := intervalIntegral.integral_mono_on h16_le
      (hcontN.intervalIntegrable (1 / 16) Real.pi)
      (intervalIntegrable_const (μ := volume)) htail
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc (1 / Real.pi) * (∫ θ in (1 / 16 : ℝ)..Real.pi, f θ ^ N)
        ≤ (1 / Real.pi) * ((Real.pi - 1 / 16) * (2 ^ 20 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ (1 / Real.pi) * (Real.pi * (2 ^ 20 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = (2 ^ 20 : ℝ)⁻¹ := by field_simp [hpi.ne']
  push_cast
  linarith

private theorem exp_neg_twenty_le_inv_two_pow : Real.exp (-20) ≤ (2 ^ 20 : ℝ)⁻¹ := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h20 : (2 ^ 20 : ℝ) ≤ Real.exp 20 := by
    calc (2 ^ 20 : ℝ) ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by positivity) h2 20
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) h20

private theorem norm_pow_two_mul_le_exp {x lb : ℝ} {K : ℕ}
    (hx_sq : x ^ 2 ≤ 1 - lb) (hK : (20 : ℝ) ≤ (K : ℝ) * lb) :
    x ^ (2 * K) ≤ (2 ^ 20 : ℝ)⁻¹ := by
  have h1 : x ^ 2 ≤ Real.exp (-lb) := hx_sq.trans (by linarith [Real.add_one_le_exp (-lb)])
  calc x ^ (2 * K) = (x ^ 2) ^ K := by rw [pow_mul]
    _ ≤ (Real.exp (-lb)) ^ K := pow_le_pow_left₀ (sq_nonneg x) h1 K
    _ = Real.exp (-((K : ℝ) * lb)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-20) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (2 ^ 20 : ℝ)⁻¹ := exp_neg_twenty_le_inv_two_pow

private theorem double_sum_ge_u0_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q_lo : ι → ℝ) (v : ι → ℤ) (θ : ℝ) (u0 : ι) (S : Finset ι)
    (hv0 : v u0 = 0) (hu0_not : u0 ∉ S)
    (hlo_nn : ∀ u, 0 ≤ q_lo u) :
    2 * q_lo u0 * (∑ u ∈ S, q_lo u * (1 - Real.cos (θ * (v u : ℝ)))) ≤
      ∑ u : ι, ∑ w : ι, q_lo u * q_lo w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ))) := by
  let g : ι × ι → ℝ := fun p => q_lo p.1 * q_lo p.2 * (1 - Real.cos (θ * ((v p.1 - v p.2 : ℤ) : ℝ)))
  have hg_nn : ∀ p : ι × ι, 0 ≤ g p := fun p =>
    mul_nonneg (mul_nonneg (hlo_nn p.1) (hlo_nn p.2))
      (by linarith [Real.cos_le_one (θ * ((v p.1 - v p.2 : ℤ) : ℝ))])
  let T1 : Finset (ι × ι) := S.image fun u => (u, u0)
  let T2 : Finset (ι × ι) := S.image fun u => (u0, u)
  have hdisj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp hp2
    exact hu0_not ((Prod.mk.inj heq).1 ▸ hu1)
  have hsub : T1 ∪ T2 ⊆ Finset.univ := Finset.subset_univ _
  have hsum_T1 : ∑ p ∈ T1, g p = q_lo u0 * ∑ u ∈ S, q_lo u * (1 - Real.cos (θ * (v u : ℝ))) := by
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [g, hv0, sub_zero]; ring
  have hsum_T2 : ∑ p ∈ T2, g p = q_lo u0 * ∑ u ∈ S, q_lo u * (1 - Real.cos (θ * (v u : ℝ))) := by
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [g, hv0, zero_sub, Int.cast_neg, mul_neg, Real.cos_neg]; ring
  rw [show (∑ u : ι, ∑ w : ι, q_lo u * q_lo w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ)))) =
      ∑ p : ι × ι, g p from (Fintype.sum_prod_type g).symm]
  calc 2 * q_lo u0 * (∑ u ∈ S, q_lo u * (1 - Real.cos (θ * (v u : ℝ))))
      = (∑ p ∈ T1, g p) + (∑ p ∈ T2, g p) := by rw [hsum_T1, hsum_T2]; ring
    _ = ∑ p ∈ T1 ∪ T2, g p := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p : ι × ι, g p := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hg_nn p

/-- Collapse `tiltCharFn (prodTermSamplePMF P)` to a finite sum over integer values. -/
private theorem tiltCharFn_prodTerm_eq_sum (P : XiphosParams) (r : ℚ) (θ : ℝ)
    {ι : Type*} [Fintype ι] (vals : ι → ℤ) (wts : ι → ℚ)
    (hgrouped : ∀ f : ℤ → ℂ,
      (∑ e : Fin (2 ^ P.shiftQP), ∑ s : Fin (P.μ + 1),
        (((1 / (2 ^ P.shiftQP : ℚ)) * cbdWeight P.μ s *
          r ^ (roundErrRpVal P e * cbdVal P.μ s) : ℚ) : ℂ) *
          f (roundErrRpVal P e * cbdVal P.μ s)) =
      ∑ u : ι, ((wts u * r ^ vals u : ℚ) : ℂ) * f (vals u)) :
    tiltCharFn (prodTermSamplePMF P) (prodTermVal P) (r : ℝ) θ =
      ∑ u : ι, (((wts u * r ^ vals u / prodTermRatMGF P r : ℚ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (θ : ℂ) * (vals u : ℂ)) := by
  unfold tiltCharFn
  rw [pmfExpect_prodTerm_zpow_eq P r, Fintype.sum_prod_type]
  have h1 : (∑ e : Fin (2 ^ P.shiftQP), ∑ s : Fin (P.μ + 1),
        (((prodTermSamplePMF P (e, s)).toReal * (r : ℝ) ^ prodTermVal P (e, s) /
          (prodTermRatMGF P r : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (prodTermVal P (e, s) : ℂ))) =
      ((prodTermRatMGF P r : ℂ))⁻¹ *
        ∑ e : Fin (2 ^ P.shiftQP), ∑ s : Fin (P.μ + 1),
          (((1 / (2 ^ P.shiftQP : ℚ)) * cbdWeight P.μ s *
            r ^ (roundErrRpVal P e * cbdVal P.μ s) : ℚ) : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * ((roundErrRpVal P e * cbdVal P.μ s : ℤ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hwt : (prodTermSamplePMF P (e, s)).toReal =
        ((1 / (2 ^ P.shiftQP : ℚ)) * cbdWeight P.μ s : ℚ) := by
      unfold prodTermSamplePMF
      rw [prodPMF_apply, ENNReal.toReal_mul]
      simp only [roundErrRpIndexPMF, Xiphos.Oracle.uniform, PMF.ofFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, cbdPMF_apply, ENNReal.toReal_div,
        ENNReal.toReal_pow, ENNReal.toReal_ofNat, cbdWeight]
      push_cast; simp [one_div]
    rw [hwt]; unfold prodTermVal; push_cast; ring
  rw [h1, hgrouped (fun z => Complex.exp (Complex.I * (θ : ℂ) * (z : ℂ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  push_cast; ring

/-- Generic one-interval lower bound on `1 - cos(θ * v)` for `θ ∈ [a, hi]` with `|v| * hi ≤ 3`. -/
private theorem one_sub_cos_lb_of_le_three {a hi θ : ℝ} {v : ℤ}
    (ha : 0 ≤ a) (haθ : a ≤ θ) (hθhi : θ ≤ hi) (hv : |(v : ℝ)| * hi ≤ 3) :
    ((v : ℝ) * a) ^ 2 / 2 - ((v : ℝ) * a) ^ 4 / 24 ≤ 1 - Real.cos (θ * (v : ℝ)) := by
  have heq1 : Real.cos (θ * (v : ℝ)) = Real.cos (θ * |(v : ℝ)|) := by
    rcases le_total 0 (v : ℝ) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  have heq2 : ((v : ℝ) * a) ^ 2 / 2 - ((v : ℝ) * a) ^ 4 / 24 =
      (a * |(v : ℝ)|) ^ 2 / 2 - (a * |(v : ℝ)|) ^ 4 / 24 := by
    have h2 : |(v : ℝ)| ^ 2 = (v : ℝ) ^ 2 := sq_abs _
    have h4 : |(v : ℝ)| ^ 4 = (v : ℝ) ^ 4 := by
      calc |(v : ℝ)| ^ 4 = (|(v : ℝ)| ^ 2) ^ 2 := by ring
        _ = ((v : ℝ) ^ 2) ^ 2 := by rw [h2]
        _ = (v : ℝ) ^ 4 := by ring
    rw [mul_pow, mul_pow, mul_pow, mul_pow, h2, h4]; ring
  rw [heq1, heq2]
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  refine (one_sub_cos_ge_sq_div_two_sub_pow_four_div_24 (a * |(v : ℝ)|)).trans
    (one_sub_cos_mono_Icc (by positivity) (mul_le_mul_of_nonneg_right haθ (abs_nonneg _)) ?_)
  calc θ * |(v : ℝ)| ≤ hi * |(v : ℝ)| := mul_le_mul_of_nonneg_right hθhi (abs_nonneg _)
    _ = |(v : ℝ)| * hi := mul_comm _ _
    _ ≤ 3 := hv
    _ ≤ Real.pi := hpi

private theorem one_sub_cos_lb_abs_one_pi {a θ : ℝ} {v : ℤ}
    (ha : 0 ≤ a) (haθ : a ≤ θ) (hθpi : θ ≤ Real.pi) (hv : |v| = 1) :
    ((v : ℝ) * a) ^ 2 / 2 - ((v : ℝ) * a) ^ 4 / 24 ≤ 1 - Real.cos (θ * (v : ℝ)) := by
  have heq1 : Real.cos (θ * (v : ℝ)) = Real.cos θ := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hv with h | h <;> simp [h]
  have heq2 : ((v : ℝ) * a) ^ 2 / 2 - ((v : ℝ) * a) ^ 4 / 24 = a ^ 2 / 2 - a ^ 4 / 24 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hv with h | h
    · simp [h]
    · simp [h]; ring
  rw [heq1, heq2]
  exact (one_sub_cos_ge_sq_div_two_sub_pow_four_div_24 a).trans
    (one_sub_cos_mono_Icc ha haθ hθpi)

private theorem lb_sum_pair_of_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q_lo : ι → ℝ) (v : ι → ℤ) (θ a hi : ℝ) (u0 : ι) (S : Finset ι)
    (ha : 0 ≤ a) (haθ : a ≤ θ) (hθhi : θ ≤ hi)
    (hv0 : v u0 = 0) (hu0_not : u0 ∉ S) (hlo_nn : ∀ u, 0 ≤ q_lo u)
    (hS_bound : ∀ u ∈ S, |(v u : ℝ)| * hi ≤ 3) :
    2 * q_lo u0 * (∑ u ∈ S, q_lo u * (((v u : ℝ) * a) ^ 2 / 2 - ((v u : ℝ) * a) ^ 4 / 24)) ≤
      ∑ u : ι, ∑ w : ι, q_lo u * q_lo w * (1 - Real.cos (θ * ((v u - v w : ℤ) : ℝ))) :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
    mul_le_mul_of_nonneg_left (one_sub_cos_lb_of_le_three ha haθ hθhi (hS_bound u hu)) (hlo_nn u))
    (by linarith [hlo_nn u0])).trans (double_sum_ge_u0_subset q_lo v θ u0 S hv0 hu0_not hlo_nn)

private theorem dyadic_sq_le' {x a b : ℚ} {k k' : ℕ} (δ : ℕ)
    (hx0 : 0 ≤ x) (hx : x ≤ a / (2 ^ k : ℚ)) (hab : a ^ 2 * (2 ^ δ : ℚ) ≤ b) (hk : 2 * k + δ = k') :
    x ^ 2 ≤ b / (2 ^ k' : ℚ) := by
  subst hk; refine (pow_le_pow_left₀ hx0 hx 2).trans ?_
  rw [show (a / (2 ^ k : ℚ)) ^ 2 = (a ^ 2 * (2 ^ δ : ℚ)) / (2 ^ (2 * k + δ) : ℚ) by
    rw [div_pow, ← pow_mul, mul_comm k 2, pow_add, mul_div_mul_right _ _ (by positivity)]]
  exact div_le_div_of_nonneg_right hab (by positivity)

private theorem dyadic_mul_le_inv_two_pow' {x p a p_hi : ℚ} {k m : ℕ} (δ : ℕ)
    (hx0 : 0 ≤ x) (hp0 : 0 ≤ p) (hx : x ≤ a / (2 ^ k : ℚ)) (hp : p ≤ p_hi)
    (hprod : a * p_hi * (2 ^ δ : ℚ) ≤ 1) (hm : k + δ = m) : x * p ≤ (2 ^ m : ℚ)⁻¹ := by
  subst hm
  have ha0 : 0 ≤ a := (div_nonneg_iff.mp (hx0.trans hx)).resolve_right
    (fun h => by linarith [h.2, show (0 : ℚ) < 2 ^ k by positivity]) |>.1
  refine (mul_le_mul hx hp hp0 (div_nonneg ha0 (by positivity))).trans ?_
  rw [show (a / (2 ^ k : ℚ)) * p_hi = (a * p_hi * (2 ^ δ : ℚ)) / (2 ^ (k + δ) : ℚ) by
    rw [pow_add]; field_simp, ← one_div]
  exact div_le_div_of_nonneg_right hprod (by positivity)

private theorem div_pow_mul_eq' (a b : ℚ) (p q k : ℕ) :
    a ^ (p * k) / b ^ (q * k) = (a ^ p / b ^ q) ^ k := by
  rw [div_pow, ← pow_mul, ← pow_mul]

private theorem ofReal_inv_two_pow' (k : ℕ) :
    ENNReal.ofReal ((2 ^ k : ℝ)⁻¹) = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat]

private def k768Vals : Fin 19 → ℤ :=
  ![-16, -12, -9, -8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 8, 9, 12, 16]
private def k768Wts : Fin 19 → ℚ :=
  ![1/2048, 10/2048, 16/2048, 30/2048, 72/2048, 114/2048, 128/2048, 168/2048, 112/2048,
    746/2048, 112/2048, 168/2048, 128/2048, 114/2048, 72/2048, 30/2048, 16/2048, 10/2048, 1/2048]

private theorem k768_grouped (r : ℚ) (f : ℤ → ℂ) :
    (∑ e : Fin (2 ^ xiphos768Params.shiftQP), ∑ s : Fin (xiphos768Params.μ + 1),
      (((1 / (2 ^ xiphos768Params.shiftQP : ℚ)) * cbdWeight xiphos768Params.μ s *
        r ^ (roundErrRpVal xiphos768Params e * cbdVal xiphos768Params.μ s) : ℚ) : ℂ) *
        f (roundErrRpVal xiphos768Params e * cbdVal xiphos768Params.μ s)) =
    ∑ u : Fin 19, ((k768Wts u * r ^ k768Vals u : ℚ) : ℂ) * f (k768Vals u) := by
  have hinner : ∀ e : ℤ,
      (∑ s : Fin 9, (((1 / 8 : ℚ) * cbdWeight 8 s * r ^ (e * cbdVal 8 s) : ℚ) : ℂ) *
        f (e * cbdVal 8 s)) =
      ((70 / 2048 : ℚ) : ℂ) * f 0 +
      ((56 / 2048 * r ^ e : ℚ) : ℂ) * f e + ((56 / 2048 * r ^ (-e) : ℚ) : ℂ) * f (-e) +
      ((28 / 2048 * r ^ (2 * e) : ℚ) : ℂ) * f (2 * e) + ((28 / 2048 * r ^ (-(2 * e)) : ℚ) : ℂ) * f (-(2 * e)) +
      ((8 / 2048 * r ^ (3 * e) : ℚ) : ℂ) * f (3 * e) + ((8 / 2048 * r ^ (-(3 * e)) : ℚ) : ℂ) * f (-(3 * e)) +
      ((1 / 2048 * r ^ (4 * e) : ℚ) : ℂ) * f (4 * e) + ((1 / 2048 * r ^ (-(4 * e)) : ℚ) : ℂ) * f (-(4 * e)) := fun e => by
    rw [show (∑ s : Fin 9, (((1 / 8 : ℚ) * cbdWeight 8 s * r ^ (e * cbdVal 8 s) : ℚ) : ℂ) *
        f (e * cbdVal 8 s)) =
      ∑ k ∈ Finset.range 9,
        (((1 / 8 : ℚ) * ((Nat.choose 8 k : ℚ) / (2 ^ 8 : ℚ)) * r ^ (e * ((k : ℤ) - 4)) : ℚ) : ℂ) *
          f (e * ((k : ℤ) - 4)) by rw [← Fin.sum_univ_eq_sum_range]; rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    rw [show -(e * 4) = -(4 * e) by ring, show -(e * 3) = -(3 * e) by ring,
      show -(e * 2) = -(2 * e) by ring, show e * 2 = 2 * e by ring,
      show e * 3 = 3 * e by ring, show e * 4 = 4 * e by ring]
    ring
  rw [show (∑ e : Fin (2 ^ xiphos768Params.shiftQP), ∑ s : Fin (xiphos768Params.μ + 1),
        (((1 / (2 ^ xiphos768Params.shiftQP : ℚ)) * cbdWeight xiphos768Params.μ s *
          r ^ (roundErrRpVal xiphos768Params e * cbdVal xiphos768Params.μ s) : ℚ) : ℂ) *
          f (roundErrRpVal xiphos768Params e * cbdVal xiphos768Params.μ s)) =
      ∑ k ∈ Finset.range 8, ∑ s : Fin 9,
        (((1 / 8 : ℚ) * cbdWeight 8 s * r ^ (((4 : ℤ) - (k : ℤ)) * cbdVal 8 s) : ℚ) : ℂ) *
          f (((4 : ℤ) - (k : ℤ)) * cbdVal 8 s) by
    rw [← Fin.sum_univ_eq_sum_range]; change ∑ e : Fin 8, ∑ s : Fin 9, _ = _
    simp_rw [show (2 ^ xiphos768Params.shiftQP : ℚ) = 8 by norm_num [xiphos768Params, XiphosParams.shiftQP],
      roundErrRpVal, xiphos768Params_h1]; rfl]
  simp_rw [hinner]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, Int.reduceMul, Int.reduceNeg,
    zpow_zero, mul_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    k768Wts, k768Vals, Matrix.cons_val_zero, Matrix.cons_val_succ,
    zpow_zero, mul_one, Fin.isValue]
  norm_num
  ring

private theorem prodTermRatMGF_k768_le : prodTermRatMGF xiphos768Params (31 / 28) ≤ 105987 / 100000 := by
  have h := k768_grouped (31 / 28) (fun _ => 1)
  have hl : (prodTermRatMGF xiphos768Params (31 / 28) : ℂ) =
      ∑ u : Fin 19, ((k768Wts u * (31 / 28 : ℚ) ^ k768Vals u : ℚ) : ℂ) := by
    unfold prodTermRatMGF; push_cast; simpa using h
  have hq : prodTermRatMGF xiphos768Params (31 / 28) =
      ∑ u : Fin 19, k768Wts u * (31 / 28 : ℚ) ^ k768Vals u := by
    have := congrArg Complex.re hl
    simp only [Complex.re_sum, Complex.ratCast_re] at this
    exact_mod_cast this
  rw [hq]; norm_num [Fin.sum_univ_succ, k768Wts, k768Vals]

private theorem k768_moments_bounds :
    let q_lo : Fin 19 → ℝ := fun u =>
      ((k768Wts u * (31 / 28 : ℚ) ^ k768Vals u / (105987 / 100000 : ℚ) : ℚ) : ℝ)
    ((9999 / 10000 : ℝ) ≤ ∑ u : Fin 19, q_lo u ∧ ∑ u : Fin 19, q_lo u ≤ 1) ∧
    ((116 / 100 : ℝ) ≤ ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ∧
      ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ≤ 117 / 100) ∧
    ((137 / 10 : ℝ) ≤ ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2 ∧
      ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2 ≤ 1371 / 100) ∧
    ((71 : ℝ) ≤ ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 3) ∧
    (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 4 ≤ 950) := by
  intro q_lo
  -- Integer-scaled check: multiply by `2048 * 105987 * 31^16 * 28^16` via pure `ℕ`/`ℤ` arithmetic!
  have h1 : ∀ u : Fin 19,
      k768Wts u * (31 / 28 : ℚ) ^ k768Vals u / (105987 / 100000 : ℚ) =
        ((([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat : ℤ) : ℚ) *
        (100000 / (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℚ)) := fun u => by
    fin_cases u <;> norm_num [k768Wts, k768Vals]
  have hsum_eq : ∀ j : ℕ,
      ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ j =
        (((∑ u : Fin 19,
            ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
              112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
            (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
            (k768Vals u) ^ j : ℤ) : ℚ) *
          (100000 / (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℚ)) : ℝ) := fun j => by
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [q_lo]; rw [h1 u]; push_cast; ring
  have h0 : (∑ u : Fin 19, q_lo u) = ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 0 := by simp
  have h1 : (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ)) =
      ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 1 := by simp
  rw [h0, h1, hsum_eq 0, hsum_eq 1, hsum_eq 2, hsum_eq 3, hsum_eq 4]
  have hi0 :
      9999 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) ≤
        10000 * ((∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 0) * 100000) ∧
      (∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 0) * 100000 ≤ (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k768Vals]
  have hi1 :
      116 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) ≤
        100 * ((∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 1) * 100000) ∧
      100 * ((∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 1) * 100000) ≤ 117 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k768Vals]
  have hi2 :
      137 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) ≤
        10 * ((∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 2) * 100000) ∧
      100 * ((∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 2) * 100000) ≤ 1371 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k768Vals]
  have hi3 :
      71 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) ≤
        (∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 3) * 100000 := by
    norm_num [Fin.sum_univ_succ, k768Vals]
  have hi4 :
      (∑ u : Fin 19,
          ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
            112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
          (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
          (k768Vals u) ^ 4) * 100000 ≤ 950 * (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k768Vals]
  have hDpos : (0 : ℝ) < (2048 * 105987 * 31 ^ 16 * 28 ^ 16 : ℝ) := by positivity
  have hcast : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ (b : ℝ) := fun h => by exact_mod_cast h
  have hi0R : (9999 : ℝ) * (2048 * 105987 * 31 ^ 16 * 28 ^ 16) ≤ 10000 * (((∑ u : Fin 19,
      ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
        112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
      (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
      (k768Vals u) ^ 0 : ℤ) : ℝ) * 100000) ∧
    (((∑ u : Fin 19,
      ([1, 10, 16, 30, 72, 114, 128, 168, 112, 746,
        112, 168, 128, 114, 72, 30, 16, 10, 1][u.val]! : ℤ) *
      (31 : ℤ) ^ (k768Vals u + 16).toNat * (28 : ℤ) ^ (16 - k768Vals u).toNat *
      (k768Vals u) ^ 0 : ℤ) : ℝ) * 100000) ≤ (2048 * 105987 * 31 ^ 16 * 28 ^ 16) := by
    exact ⟨by exact_mod_cast hi0.1, by exact_mod_cast hi0.2⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    (push_cast; rw [show ∀ s d : ℝ, s * (100000 / d) = (s * 100000) / d from fun _ _ => by ring])
  · rw [le_div_iff₀ hDpos]; have := hcast hi0.1; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi0.2; push_cast at this; linarith
  · rw [le_div_iff₀ hDpos]; have := hcast hi1.1; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi1.2; push_cast at this; linarith
  · rw [le_div_iff₀ hDpos]; have := hcast hi2.1; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi2.2; push_cast at this; linarith
  · rw [le_div_iff₀ hDpos]; have := hcast hi3; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi4; push_cast at this; linarith

private theorem k768_vals_abs_le (u : Fin 19) : |(k768Vals u : ℝ)| ≤ 16 := by
  fin_cases u <;> norm_num [k768Vals]

private theorem k768_charFn_integral_le :
    (1 / Real.pi) *
      (∫ θ in (0 : ℝ)..Real.pi,
        ‖tiltCharFn (prodTermSamplePMF xiphos768Params) (prodTermVal xiphos768Params)
          ((31 / 28 : ℚ) : ℝ) θ‖ ^ kopisInnerTerms xiphos768Params) ≤
      ((3 / 1000 + (2 ^ 20 : ℚ)⁻¹ : ℚ) : ℝ) := by
  let r : ℚ := 31 / 28; let M : ℚ := 105987 / 100000
  have hM : prodTermRatMGF xiphos768Params r ≤ M := prodTermRatMGF_k768_le
  have hMpos : (0 : ℚ) < prodTermRatMGF xiphos768Params r := by
    have := pmfExpect_zpow_pos (prodTermSamplePMF xiphos768Params) (prodTermVal xiphos768Params)
      (by norm_num : (0 : ℝ) < (r : ℝ))
    rw [pmfExpect_prodTerm_zpow_eq] at this; exact_mod_cast this
  let q : Fin 19 → ℝ := fun u => ((k768Wts u * r ^ k768Vals u / prodTermRatMGF xiphos768Params r : ℚ) : ℝ)
  let q_lo : Fin 19 → ℝ := fun u => ((k768Wts u * r ^ k768Vals u / M : ℚ) : ℝ)
  have hq_sum : ∑ u : Fin 19, q u = 1 := by
    have h1 := k768_grouped r (fun _ => 1)
    have hnum : prodTermRatMGF xiphos768Params r = ∑ u : Fin 19, k768Wts u * r ^ k768Vals u := by
      have := congrArg Complex.re (show (prodTermRatMGF xiphos768Params r : ℂ) =
          ∑ u : Fin 19, ((k768Wts u * r ^ k768Vals u : ℚ) : ℂ) by
        unfold prodTermRatMGF; push_cast; simpa using h1)
      simp only [Complex.re_sum, Complex.ratCast_re] at this
      exact_mod_cast this
    have hsumQ : ∑ u : Fin 19, k768Wts u * r ^ k768Vals u / prodTermRatMGF xiphos768Params r = 1 := by
      rw [← Finset.sum_div, ← hnum, div_self hMpos.ne']
    simpa only [q, Rat.cast_sum, Rat.cast_one] using congrArg (Rat.cast (K := ℝ)) hsumQ
  have hlo_nn : ∀ u : Fin 19, 0 ≤ q_lo u := fun u => by
    dsimp only [q_lo]
    have hw : (0 : ℚ) ≤ k768Wts u := by fin_cases u <;> norm_num [k768Wts]
    have hq : (0 : ℚ) ≤ k768Wts u * r ^ k768Vals u / M :=
      div_nonneg (mul_nonneg hw (zpow_nonneg (by norm_num : (0 : ℚ) ≤ r) _)) (by norm_num [M])
    exact_mod_cast hq
  have hlo_le : ∀ u : Fin 19, q_lo u ≤ q u := fun u => by
    dsimp only [q_lo, q]
    have hw : (0 : ℚ) ≤ k768Wts u := by fin_cases u <;> norm_num [k768Wts]
    have hq : k768Wts u * r ^ k768Vals u / M ≤
        k768Wts u * r ^ k768Vals u / prodTermRatMGF xiphos768Params r :=
      div_le_div_of_nonneg_left
        (mul_nonneg hw (zpow_nonneg (by norm_num : (0 : ℚ) ≤ r) _)) hMpos hM
    exact_mod_cast hq
  have hφ_sq : ∀ θ : ℝ,
      ‖tiltCharFn (prodTermSamplePMF xiphos768Params) (prodTermVal xiphos768Params) (r : ℝ) θ‖ ^ 2 ≤
        1 - ∑ u : Fin 19, ∑ w : Fin 19,
          q_lo u * q_lo w * (1 - Real.cos (θ * ((k768Vals u - k768Vals w : ℤ) : ℝ))) := fun θ => by
    rw [tiltCharFn_prodTerm_eq_sum xiphos768Params r θ k768Vals k768Wts (k768_grouped r)]
    exact norm_sum_weighted_exp_sq_le_of_le q q_lo k768Vals θ hq_sum hlo_nn hlo_le
  have hm0 : (9999 / 10000 : ℝ) ≤ ∑ u : Fin 19, q_lo u ∧ ∑ u : Fin 19, q_lo u ≤ 1 :=
    k768_moments_bounds.1
  have hm1 : (116 / 100 : ℝ) ≤ ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ∧
      ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ≤ 117 / 100 := k768_moments_bounds.2.1
  have hm2 : (137 / 10 : ℝ) ≤ ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2 ∧
      ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2 ≤ 1371 / 100 := k768_moments_bounds.2.2.1
  have hm3 : (71 : ℝ) ≤ ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 3 := k768_moments_bounds.2.2.2.1
  have hm4 : ∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 4 ≤ 950 := k768_moments_bounds.2.2.2.2
  have hs2 : (1230 / 100 : ℝ) ≤
      (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2) * (∑ u : Fin 19, q_lo u) -
        (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ)) ^ 2 := by
    nlinarith [hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2]
  have hs4 : (2 * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 4) * (∑ u : Fin 19, q_lo u) -
        8 * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 3) * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ)) +
        6 * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2) ^ 2) / 24 ≤ 100 := by
    nlinarith [hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2, hm3, hm4]
  have hmom : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 16),
      1190 / 100 * θ ^ 2 ≤
        ∑ u : Fin 19, ∑ w : Fin 19,
          q_lo u * q_lo w * (1 - Real.cos (θ * ((k768Vals u - k768Vals w : ℤ) : ℝ))) := fun θ hθ => by
    refine le_trans ?_ (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left
        (one_sub_cos_ge_sq_div_two_sub_pow_four_div_24 _) (mul_nonneg (hlo_nn u) (hlo_nn w)))
    rw [double_sum_taylor_eq_moments q_lo k768Vals θ]
    have hθ2 : θ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [hθ.1, hθ.2]
    have hcoeff : (1190 / 100 : ℝ) ≤
        ((∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2) * (∑ u : Fin 19, q_lo u) -
          (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ)) ^ 2) -
        (2 * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 4) * (∑ u : Fin 19, q_lo u) -
          8 * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 3) * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ)) +
          6 * (∑ u : Fin 19, q_lo u * (k768Vals u : ℝ) ^ 2) ^ 2) / 24 * θ ^ 2 := by
      have hsub := mul_le_mul_of_nonneg_right hs4 (sq_nonneg θ)
      have h100 : (100 : ℝ) * θ ^ 2 ≤ 100 * (1 / 16 : ℝ) ^ 2 := by linarith
      linarith
    have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg θ)
    linarith
  refine charFn_integral_le_of_split
    (continuous_tiltCharFn _ _ _).norm (fun _ => norm_nonneg _)
    (b := 768 * (1190 / 100)) (by norm_num)
    (by have := Real.pi_gt_d4; linarith) ?_ ?_
  · intro θ hθ
    have hle :
        ‖tiltCharFn (prodTermSamplePMF xiphos768Params) (prodTermVal xiphos768Params) (r : ℝ) θ‖ ^ 2 ≤
          1 - 1190 / 100 * θ ^ 2 :=
      (hφ_sq θ).trans (by linarith [hmom θ hθ])
    have hle' :
        ‖tiltCharFn (prodTermSamplePMF xiphos768Params) (prodTermVal xiphos768Params) (r : ℝ) θ‖ ^ 2 ≤
          Real.exp (-(1190 / 100 * θ ^ 2)) :=
      hle.trans (by linarith only [Real.add_one_le_exp (-(1190 / 100 * θ ^ 2))])
    rw [kopis768_innerTerms_eq, show (1536 : ℕ) = 2 * 768 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hle' 768).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  · intro θ hθ
    rw [kopis768_innerTerms_eq, show (1536 : ℕ) = 2 * 768 from rfl]
    by_cases h1 : θ ≤ 3 / 32
    · have hmom_lo : (3 / 100 : ℝ) ≤
          ∑ u : Fin 19, ∑ w : Fin 19,
            q_lo u * q_lo w * (1 - Real.cos (θ * ((k768Vals u - k768Vals w : ℤ) : ℝ))) := by
        refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left
            (one_sub_cos_lb_of_le_three (a := 1 / 16) (hi := 3 / 32) (by norm_num) hθ.1 h1 (by
              have hdiff : |((k768Vals u - k768Vals w : ℤ) : ℝ)| ≤ 32 := by
                push_cast
                linarith [abs_sub (k768Vals u : ℝ) (k768Vals w : ℝ),
                  k768_vals_abs_le u, k768_vals_abs_le w]
              linarith))
            (mul_nonneg (hlo_nn u) (hlo_nn w))).trans' ?_
        have := double_sum_taylor_eq_moments q_lo k768Vals (1 / 16)
        have hrew : ∑ u : Fin 19, ∑ w : Fin 19,
              q_lo u * q_lo w * (((k768Vals u - k768Vals w : ℤ) : ℝ) * (1 / 16)) ^ 2 / 2 -
            ∑ u : Fin 19, ∑ w : Fin 19,
              q_lo u * q_lo w * (((k768Vals u - k768Vals w : ℤ) : ℝ) * (1 / 16)) ^ 4 / 24 =
            ∑ u : Fin 19, ∑ w : Fin 19,
              q_lo u * q_lo w *
                (((1 / 16 : ℝ) * ((k768Vals u - k768Vals w : ℤ) : ℝ)) ^ 2 / 2 -
                  ((1 / 16 : ℝ) * ((k768Vals u - k768Vals w : ℤ) : ℝ)) ^ 4 / 24) := by
          simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
        calc (3 / 100 : ℝ) ≤ (1190 / 100 : ℝ) * (1 / 16) ^ 2 := by norm_num
          _ ≤ ∑ u : Fin 19, ∑ w : Fin 19,
                q_lo u * q_lo w *
                  (((1 / 16 : ℝ) * ((k768Vals u - k768Vals w : ℤ) : ℝ)) ^ 2 / 2 -
                    ((1 / 16 : ℝ) * ((k768Vals u - k768Vals w : ℤ) : ℝ)) ^ 4 / 24) := by
              rw [this]; nlinarith [hs2, hs4]
          _ = ∑ u : Fin 19, ∑ w : Fin 19,
                q_lo u * q_lo w *
                  ((((k768Vals u - k768Vals w : ℤ) : ℝ) * (1 / 16)) ^ 2 / 2 -
                    (((k768Vals u - k768Vals w : ℤ) : ℝ) * (1 / 16)) ^ 4 / 24) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
      exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (by linarith only [hmom_lo])) (by norm_num)
    · by_cases h2 : θ ≤ 1 / 8
      · let S : Finset (Fin 19) := Finset.univ.erase 9
        have hlb := lb_sum_pair_of_tail q_lo k768Vals θ (3 / 32) (1 / 8) 9 S
          (by norm_num) (by linarith) h2 rfl (Finset.notMem_erase 9 _) hlo_nn
          (fun u _ => by fin_cases u <;> norm_num [k768Vals])
        have hnum : (3 / 100 : ℝ) ≤
            2 * q_lo 9 * ∑ u ∈ S, q_lo u * (((k768Vals u : ℝ) * (3 / 32)) ^ 2 / 2 - ((k768Vals u : ℝ) * (3 / 32)) ^ 4 / 24) := by
          let q_loQ : Fin 19 → ℚ := fun u => k768Wts u * r ^ k768Vals u / M
          have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 9 *
              ∑ u ∈ S, q_loQ u * (((k768Vals u : ℚ) * (3 / 32)) ^ 2 / 2 - ((k768Vals u : ℚ) * (3 / 32)) ^ 4 / 24) := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ (9 : Fin 19))]
            simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
              q_loQ, k768Wts, k768Vals, r, M, Matrix.cons_val_zero, Matrix.cons_val_succ]
            norm_num
          exact by
            simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
              Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
              (Rat.cast_le (K := ℝ)).mpr hq
        exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
      · by_cases h3 : θ ≤ 1 / 4
        · let S : Finset (Fin 19) := {1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17}
          have hlb := lb_sum_pair_of_tail q_lo k768Vals θ (1 / 8) (1 / 4) 9 S
            (by norm_num) (by linarith) h3 rfl (by simp [S]) hlo_nn
            (fun u hu => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [k768Vals])
          have hnum : (3 / 100 : ℝ) ≤
              2 * q_lo 9 * ∑ u ∈ S, q_lo u * (((k768Vals u : ℝ) * (1 / 8)) ^ 2 / 2 - ((k768Vals u : ℝ) * (1 / 8)) ^ 4 / 24) := by
            let q_loQ : Fin 19 → ℚ := fun u => k768Wts u * r ^ k768Vals u / M
            have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 9 *
                ∑ u ∈ S, q_loQ u * (((k768Vals u : ℚ) * (1 / 8)) ^ 2 / 2 - ((k768Vals u : ℚ) * (1 / 8)) ^ 4 / 24) := by
              simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                Fin.reduceEq, or_self, not_false_eq_true, q_loQ, k768Wts, k768Vals, r, M]
              norm_num
            simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
              Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
              (Rat.cast_le (K := ℝ)).mpr hq
          exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
        · by_cases h4 : θ ≤ 1 / 2
          · let S : Finset (Fin 19) := {4, 5, 6, 7, 8, 10, 11, 12, 13, 14}
            have hlb := lb_sum_pair_of_tail q_lo k768Vals θ (1 / 4) (1 / 2) 9 S
              (by norm_num) (by linarith) h4 rfl (by simp [S]) hlo_nn
              (fun u hu => by
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  norm_num [k768Vals])
            have hnum : (3 / 100 : ℝ) ≤
                2 * q_lo 9 * ∑ u ∈ S, q_lo u * (((k768Vals u : ℝ) * (1 / 4)) ^ 2 / 2 - ((k768Vals u : ℝ) * (1 / 4)) ^ 4 / 24) := by
              let q_loQ : Fin 19 → ℚ := fun u => k768Wts u * r ^ k768Vals u / M
              have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 9 *
                  ∑ u ∈ S, q_loQ u * (((k768Vals u : ℚ) * (1 / 4)) ^ 2 / 2 - ((k768Vals u : ℚ) * (1 / 4)) ^ 4 / 24) := by
                simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                  Fin.reduceEq, or_self, not_false_eq_true, q_loQ, k768Wts, k768Vals, r, M]
                norm_num
              simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                (Rat.cast_le (K := ℝ)).mpr hq
            exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
          · by_cases h5 : θ ≤ 1
            · let S : Finset (Fin 19) := {6, 7, 8, 10, 11, 12}
              have hlb := lb_sum_pair_of_tail q_lo k768Vals θ (1 / 2) 1 9 S
                (by norm_num) (by linarith) h5 rfl (by simp [S]) hlo_nn
                (fun u hu => by
                  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [k768Vals])
              have hnum : (3 / 100 : ℝ) ≤
                  2 * q_lo 9 * ∑ u ∈ S, q_lo u * (((k768Vals u : ℝ) * (1 / 2)) ^ 2 / 2 - ((k768Vals u : ℝ) * (1 / 2)) ^ 4 / 24) := by
                let q_loQ : Fin 19 → ℚ := fun u => k768Wts u * r ^ k768Vals u / M
                have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 9 *
                    ∑ u ∈ S, q_loQ u * (((k768Vals u : ℚ) * (1 / 2)) ^ 2 / 2 - ((k768Vals u : ℚ) * (1 / 2)) ^ 4 / 24) := by
                  simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                    Fin.reduceEq, or_self, not_false_eq_true, q_loQ, k768Wts, k768Vals, r, M]
                  norm_num
                simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                  Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                  (Rat.cast_le (K := ℝ)).mpr hq
              exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
            · by_cases h6 : θ ≤ 3 / 2
              · let S : Finset (Fin 19) := {7, 8, 10, 11}
                have hlb := lb_sum_pair_of_tail q_lo k768Vals θ 1 (3 / 2) 9 S
                  (by norm_num) (by linarith) h6 rfl (by simp [S]) hlo_nn
                  (fun u hu => by
                    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl | rfl | rfl <;> norm_num [k768Vals])
                have hnum : (3 / 100 : ℝ) ≤
                    2 * q_lo 9 * ∑ u ∈ S, q_lo u * (((k768Vals u : ℝ) * 1) ^ 2 / 2 - ((k768Vals u : ℝ) * 1) ^ 4 / 24) := by
                  let q_loQ : Fin 19 → ℚ := fun u => k768Wts u * r ^ k768Vals u / M
                  have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 9 *
                      ∑ u ∈ S, q_loQ u * (((k768Vals u : ℚ) * 1) ^ 2 / 2 - ((k768Vals u : ℚ) * 1) ^ 4 / 24) := by
                    simp only [S, q_loQ, k768Wts, k768Vals, r, M]
                    norm_num
                  simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                    Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                    (Rat.cast_le (K := ℝ)).mpr hq
                exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
              · let S : Finset (Fin 19) := {8, 10}
                have hlb := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
                  mul_le_mul_of_nonneg_left
                    (one_sub_cos_lb_abs_one_pi (a := 3 / 2) (by norm_num) (by linarith only [h6]) hθ.2
                      (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                          rcases hu with rfl | rfl <;> norm_num [k768Vals])) (hlo_nn u))
                  (by linarith only [hlo_nn 9])).trans
                  (double_sum_ge_u0_subset q_lo k768Vals θ 9 S rfl (by simp [S]) hlo_nn)
                have hnum : (3 / 100 : ℝ) ≤
                    2 * q_lo 9 * ∑ u ∈ S, q_lo u * (((k768Vals u : ℝ) * (3 / 2)) ^ 2 / 2 - ((k768Vals u : ℝ) * (3 / 2)) ^ 4 / 24) := by
                  let q_loQ : Fin 19 → ℚ := fun u => k768Wts u * r ^ k768Vals u / M
                  have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 9 *
                      ∑ u ∈ S, q_loQ u * (((k768Vals u : ℚ) * (3 / 2)) ^ 2 / 2 - ((k768Vals u : ℚ) * (3 / 2)) ^ 4 / 24) := by
                    simp only [S, q_loQ, k768Wts, k768Vals, r, M]
                    norm_num
                  simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                    Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                    (Rat.cast_le (K := ℝ)).mpr hq
                exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)

private def k1024Vals : Fin 17 → ℤ :=
  ![-12, -9, -8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 8, 9, 12]
private def k1024Wts : Fin 17 → ℚ :=
  ![1/512, 2/512, 6/512, 14/512, 27/512, 32/512, 42/512, 30/512,
    204/512, 30/512, 42/512, 32/512, 27/512, 14/512, 6/512, 2/512, 1/512]

private theorem k1024_grouped (r : ℚ) (f : ℤ → ℂ) :
    (∑ e : Fin (2 ^ xiphos1024Params.shiftQP), ∑ s : Fin (xiphos1024Params.μ + 1),
      (((1 / (2 ^ xiphos1024Params.shiftQP : ℚ)) * cbdWeight xiphos1024Params.μ s *
        r ^ (roundErrRpVal xiphos1024Params e * cbdVal xiphos1024Params.μ s) : ℚ) : ℂ) *
        f (roundErrRpVal xiphos1024Params e * cbdVal xiphos1024Params.μ s)) =
    ∑ u : Fin 17, ((k1024Wts u * r ^ k1024Vals u : ℚ) : ℂ) * f (k1024Vals u) := by
  have hinner : ∀ e : ℤ,
      (∑ s : Fin 7, (((1 / 8 : ℚ) * cbdWeight 6 s * r ^ (e * cbdVal 6 s) : ℚ) : ℂ) *
        f (e * cbdVal 6 s)) =
      ((20 / 512 : ℚ) : ℂ) * f 0 +
      ((15 / 512 * r ^ e : ℚ) : ℂ) * f e + ((15 / 512 * r ^ (-e) : ℚ) : ℂ) * f (-e) +
      ((6 / 512 * r ^ (2 * e) : ℚ) : ℂ) * f (2 * e) + ((6 / 512 * r ^ (-(2 * e)) : ℚ) : ℂ) * f (-(2 * e)) +
      ((1 / 512 * r ^ (3 * e) : ℚ) : ℂ) * f (3 * e) + ((1 / 512 * r ^ (-(3 * e)) : ℚ) : ℂ) * f (-(3 * e)) := fun e => by
    rw [show (∑ s : Fin 7, (((1 / 8 : ℚ) * cbdWeight 6 s * r ^ (e * cbdVal 6 s) : ℚ) : ℂ) *
        f (e * cbdVal 6 s)) =
      ∑ k ∈ Finset.range 7,
        (((1 / 8 : ℚ) * ((Nat.choose 6 k : ℚ) / (2 ^ 6 : ℚ)) * r ^ (e * ((k : ℤ) - 3)) : ℚ) : ℂ) *
          f (e * ((k : ℤ) - 3)) by rw [← Fin.sum_univ_eq_sum_range]; rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    rw [show -(e * 3) = -(3 * e) by ring, show -(e * 2) = -(2 * e) by ring,
      show e * 2 = 2 * e by ring, show e * 3 = 3 * e by ring]
    ring
  rw [show (∑ e : Fin (2 ^ xiphos1024Params.shiftQP), ∑ s : Fin (xiphos1024Params.μ + 1),
        (((1 / (2 ^ xiphos1024Params.shiftQP : ℚ)) * cbdWeight xiphos1024Params.μ s *
          r ^ (roundErrRpVal xiphos1024Params e * cbdVal xiphos1024Params.μ s) : ℚ) : ℂ) *
          f (roundErrRpVal xiphos1024Params e * cbdVal xiphos1024Params.μ s)) =
      ∑ k ∈ Finset.range 8, ∑ s : Fin 7,
        (((1 / 8 : ℚ) * cbdWeight 6 s * r ^ (((4 : ℤ) - (k : ℤ)) * cbdVal 6 s) : ℚ) : ℂ) *
          f (((4 : ℤ) - (k : ℤ)) * cbdVal 6 s) by
    rw [← Fin.sum_univ_eq_sum_range]; change ∑ e : Fin 8, ∑ s : Fin 7, _ = _
    simp_rw [show (2 ^ xiphos1024Params.shiftQP : ℚ) = 8 by norm_num [xiphos1024Params, XiphosParams.shiftQP],
      roundErrRpVal, xiphos1024Params_h1]; rfl]
  simp_rw [hinner]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.reduceSub, Int.reduceMul, Int.reduceNeg,
    zpow_zero, mul_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    k1024Wts, k1024Vals, Matrix.cons_val_zero, Matrix.cons_val_succ,
    zpow_zero, mul_one, Fin.isValue]
  norm_num
  ring

private theorem prodTermRatMGF_k1024_le : prodTermRatMGF xiphos1024Params (28 / 25) ≤ 105539 / 100000 := by
  have h := k1024_grouped (28 / 25) (fun _ => 1)
  have hl : (prodTermRatMGF xiphos1024Params (28 / 25) : ℂ) =
      ∑ u : Fin 17, ((k1024Wts u * (28 / 25 : ℚ) ^ k1024Vals u : ℚ) : ℂ) := by
    unfold prodTermRatMGF; push_cast; simpa using h
  have hq : prodTermRatMGF xiphos1024Params (28 / 25) =
      ∑ u : Fin 17, k1024Wts u * (28 / 25 : ℚ) ^ k1024Vals u := by
    have := congrArg Complex.re hl
    simp only [Complex.re_sum, Complex.ratCast_re] at this
    exact_mod_cast this
  rw [hq]; norm_num [Fin.sum_univ_succ, k1024Wts, k1024Vals]

private theorem k1024_moments_bounds :
    let q_lo : Fin 17 → ℝ := fun u =>
      ((k1024Wts u * (28 / 25 : ℚ) ^ k1024Vals u / (105539 / 100000 : ℚ) : ℚ) : ℝ)
    ((9999 / 10000 : ℝ) ≤ ∑ u : Fin 17, q_lo u ∧ ∑ u : Fin 17, q_lo u ≤ 1) ∧
    ((96 / 100 : ℝ) ≤ ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ∧
      ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ≤ 97 / 100) ∧
    ((1004 / 100 : ℝ) ≤ ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2 ∧
      ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2 ≤ 1006 / 100) ∧
    ((42 : ℝ) ≤ ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 3) ∧
    (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 4 ≤ 492) := by
  intro q_lo
  have h1 : ∀ u : Fin 17,
      k1024Wts u * (28 / 25 : ℚ) ^ k1024Vals u / (105539 / 100000 : ℚ) =
        ((([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat : ℤ) : ℚ) *
        (100000 / (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℚ)) := fun u => by
    fin_cases u <;> norm_num [k1024Wts, k1024Vals]
  have hsum_eq : ∀ j : ℕ,
      ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ j =
        (((∑ u : Fin 17,
            ([1, 2, 6, 14, 27, 32, 42, 30, 204,
              30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
            (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
            (k1024Vals u) ^ j : ℤ) : ℚ) *
          (100000 / (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℚ)) : ℝ) := fun j => by
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [q_lo]; rw [h1 u]; push_cast; ring
  have h0 : (∑ u : Fin 17, q_lo u) = ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 0 := by simp
  have h1 : (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ)) =
      ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 1 := by simp
  rw [h0, h1, hsum_eq 0, hsum_eq 1, hsum_eq 2, hsum_eq 3, hsum_eq 4]
  have hi0 :
      9999 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) ≤
        10000 * ((∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 0) * 100000) ∧
      (∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 0) * 100000 ≤ (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k1024Vals]
  have hi1 :
      96 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) ≤
        100 * ((∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 1) * 100000) ∧
      100 * ((∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 1) * 100000) ≤ 97 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k1024Vals]
  have hi2 :
      1004 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) ≤
        100 * ((∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 2) * 100000) ∧
      100 * ((∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 2) * 100000) ≤ 1006 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k1024Vals]
  have hi3 :
      42 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) ≤
        (∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 3) * 100000 := by
    norm_num [Fin.sum_univ_succ, k1024Vals]
  have hi4 :
      (∑ u : Fin 17,
          ([1, 2, 6, 14, 27, 32, 42, 30, 204,
            30, 42, 32, 27, 14, 6, 2, 1][u.val]! : ℤ) *
          (28 : ℤ) ^ (k1024Vals u + 12).toNat * (25 : ℤ) ^ (12 - k1024Vals u).toNat *
          (k1024Vals u) ^ 4) * 100000 ≤ 492 * (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℤ) := by
    norm_num [Fin.sum_univ_succ, k1024Vals]
  have hDpos : (0 : ℝ) < (512 * 105539 * 28 ^ 12 * 25 ^ 12 : ℝ) := by positivity
  have hcast : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ (b : ℝ) := fun h => by exact_mod_cast h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    (push_cast; rw [show ∀ s d : ℝ, s * (100000 / d) = (s * 100000) / d from fun _ _ => by ring])
  · rw [le_div_iff₀ hDpos]; have := hcast hi0.1; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi0.2; push_cast at this; linarith
  · rw [le_div_iff₀ hDpos]; have := hcast hi1.1; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi1.2; push_cast at this; linarith
  · rw [le_div_iff₀ hDpos]; have := hcast hi2.1; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi2.2; push_cast at this; linarith
  · rw [le_div_iff₀ hDpos]; have := hcast hi3; push_cast at this; linarith
  · rw [div_le_iff₀ hDpos]; have := hcast hi4; push_cast at this; linarith

private theorem k1024_vals_abs_le (u : Fin 17) : |(k1024Vals u : ℝ)| ≤ 12 := by
  fin_cases u <;> norm_num [k1024Vals]

private theorem k1024_charFn_integral_le :
    (1 / Real.pi) *
      (∫ θ in (0 : ℝ)..Real.pi,
        ‖tiltCharFn (prodTermSamplePMF xiphos1024Params) (prodTermVal xiphos1024Params)
          ((28 / 25 : ℚ) : ℝ) θ‖ ^ kopisInnerTerms xiphos1024Params) ≤
      ((3 / 1000 + (2 ^ 20 : ℚ)⁻¹ : ℚ) : ℝ) := by
  let r : ℚ := 28 / 25; let M : ℚ := 105539 / 100000
  have hM : prodTermRatMGF xiphos1024Params r ≤ M := prodTermRatMGF_k1024_le
  have hMpos : (0 : ℚ) < prodTermRatMGF xiphos1024Params r := by
    have := pmfExpect_zpow_pos (prodTermSamplePMF xiphos1024Params) (prodTermVal xiphos1024Params)
      (by norm_num : (0 : ℝ) < (r : ℝ))
    rw [pmfExpect_prodTerm_zpow_eq] at this; exact_mod_cast this
  let q : Fin 17 → ℝ := fun u => ((k1024Wts u * r ^ k1024Vals u / prodTermRatMGF xiphos1024Params r : ℚ) : ℝ)
  let q_lo : Fin 17 → ℝ := fun u => ((k1024Wts u * r ^ k1024Vals u / M : ℚ) : ℝ)
  have hq_sum : ∑ u : Fin 17, q u = 1 := by
    have h1 := k1024_grouped r (fun _ => 1)
    have hnum : prodTermRatMGF xiphos1024Params r = ∑ u : Fin 17, k1024Wts u * r ^ k1024Vals u := by
      have := congrArg Complex.re (show (prodTermRatMGF xiphos1024Params r : ℂ) =
          ∑ u : Fin 17, ((k1024Wts u * r ^ k1024Vals u : ℚ) : ℂ) by
        unfold prodTermRatMGF; push_cast; simpa using h1)
      simp only [Complex.re_sum, Complex.ratCast_re] at this
      exact_mod_cast this
    have hsumQ : ∑ u : Fin 17, k1024Wts u * r ^ k1024Vals u / prodTermRatMGF xiphos1024Params r = 1 := by
      rw [← Finset.sum_div, ← hnum, div_self hMpos.ne']
    simpa only [q, Rat.cast_sum, Rat.cast_one] using congrArg (Rat.cast (K := ℝ)) hsumQ
  have hlo_nn : ∀ u : Fin 17, 0 ≤ q_lo u := fun u => by
    dsimp only [q_lo]
    have hw : (0 : ℚ) ≤ k1024Wts u := by fin_cases u <;> norm_num [k1024Wts]
    have hq : (0 : ℚ) ≤ k1024Wts u * r ^ k1024Vals u / M :=
      div_nonneg (mul_nonneg hw (zpow_nonneg (by norm_num : (0 : ℚ) ≤ r) _)) (by norm_num [M])
    exact_mod_cast hq
  have hlo_le : ∀ u : Fin 17, q_lo u ≤ q u := fun u => by
    dsimp only [q_lo, q]
    have hw : (0 : ℚ) ≤ k1024Wts u := by fin_cases u <;> norm_num [k1024Wts]
    have hq : k1024Wts u * r ^ k1024Vals u / M ≤
        k1024Wts u * r ^ k1024Vals u / prodTermRatMGF xiphos1024Params r :=
      div_le_div_of_nonneg_left
        (mul_nonneg hw (zpow_nonneg (by norm_num : (0 : ℚ) ≤ r) _)) hMpos hM
    exact_mod_cast hq
  have hφ_sq : ∀ θ : ℝ,
      ‖tiltCharFn (prodTermSamplePMF xiphos1024Params) (prodTermVal xiphos1024Params) (r : ℝ) θ‖ ^ 2 ≤
        1 - ∑ u : Fin 17, ∑ w : Fin 17,
          q_lo u * q_lo w * (1 - Real.cos (θ * ((k1024Vals u - k1024Vals w : ℤ) : ℝ))) := fun θ => by
    rw [tiltCharFn_prodTerm_eq_sum xiphos1024Params r θ k1024Vals k1024Wts (k1024_grouped r)]
    exact norm_sum_weighted_exp_sq_le_of_le q q_lo k1024Vals θ hq_sum hlo_nn hlo_le
  have hm0 : (9999 / 10000 : ℝ) ≤ ∑ u : Fin 17, q_lo u ∧ ∑ u : Fin 17, q_lo u ≤ 1 :=
    k1024_moments_bounds.1
  have hm1 : (96 / 100 : ℝ) ≤ ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ∧
      ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ≤ 97 / 100 := k1024_moments_bounds.2.1
  have hm2 : (1004 / 100 : ℝ) ≤ ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2 ∧
      ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2 ≤ 1006 / 100 := k1024_moments_bounds.2.2.1
  have hm3 : (42 : ℝ) ≤ ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 3 := k1024_moments_bounds.2.2.2.1
  have hm4 : ∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 4 ≤ 492 := k1024_moments_bounds.2.2.2.2
  have hs2 : (909 / 100 : ℝ) ≤
      (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2) * (∑ u : Fin 17, q_lo u) -
        (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ)) ^ 2 := by
    nlinarith [hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2]
  have hs4 : (2 * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 4) * (∑ u : Fin 17, q_lo u) -
        8 * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 3) * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ)) +
        6 * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2) ^ 2) / 24 ≤ 53 := by
    nlinarith [hm0.1, hm0.2, hm1.1, hm1.2, hm2.1, hm2.2, hm3, hm4]
  have hmom : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 16),
      888 / 100 * θ ^ 2 ≤
        ∑ u : Fin 17, ∑ w : Fin 17,
          q_lo u * q_lo w * (1 - Real.cos (θ * ((k1024Vals u - k1024Vals w : ℤ) : ℝ))) := fun θ hθ => by
    refine le_trans ?_ (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left
        (one_sub_cos_ge_sq_div_two_sub_pow_four_div_24 _) (mul_nonneg (hlo_nn u) (hlo_nn w)))
    rw [double_sum_taylor_eq_moments q_lo k1024Vals θ]
    have hθ2 : θ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [hθ.1, hθ.2]
    have hcoeff : (888 / 100 : ℝ) ≤
        ((∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2) * (∑ u : Fin 17, q_lo u) -
          (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ)) ^ 2) -
        (2 * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 4) * (∑ u : Fin 17, q_lo u) -
          8 * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 3) * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ)) +
          6 * (∑ u : Fin 17, q_lo u * (k1024Vals u : ℝ) ^ 2) ^ 2) / 24 * θ ^ 2 := by
      have hsub := mul_le_mul_of_nonneg_right hs4 (sq_nonneg θ)
      have h53 : (53 : ℝ) * θ ^ 2 ≤ 53 * (1 / 16 : ℝ) ^ 2 := by linarith
      linarith
    have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg θ)
    linarith
  refine charFn_integral_le_of_split
    (continuous_tiltCharFn _ _ _).norm (fun _ => norm_nonneg _)
    (b := 1024 * (888 / 100)) (by norm_num)
    (by have := Real.pi_gt_d4; linarith) ?_ ?_
  · intro θ hθ
    have hle :
        ‖tiltCharFn (prodTermSamplePMF xiphos1024Params) (prodTermVal xiphos1024Params) (r : ℝ) θ‖ ^ 2 ≤
          1 - 888 / 100 * θ ^ 2 :=
      (hφ_sq θ).trans (by linarith [hmom θ hθ])
    have hle' :
        ‖tiltCharFn (prodTermSamplePMF xiphos1024Params) (prodTermVal xiphos1024Params) (r : ℝ) θ‖ ^ 2 ≤
          Real.exp (-(888 / 100 * θ ^ 2)) :=
      hle.trans (by linarith only [Real.add_one_le_exp (-(888 / 100 * θ ^ 2))])
    rw [kopis1024_innerTerms_eq, show (2048 : ℕ) = 2 * 1024 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hle' 1024).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  · intro θ hθ
    rw [kopis1024_innerTerms_eq, show (2048 : ℕ) = 2 * 1024 from rfl]
    by_cases h1 : θ ≤ 1 / 8
    · have hmom_lo : (3 / 100 : ℝ) ≤
          ∑ u : Fin 17, ∑ w : Fin 17,
            q_lo u * q_lo w * (1 - Real.cos (θ * ((k1024Vals u - k1024Vals w : ℤ) : ℝ))) := by
        refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left
            (one_sub_cos_lb_of_le_three (a := 1 / 16) (hi := 1 / 8) (by norm_num) hθ.1 h1 (by
              have hdiff : |((k1024Vals u - k1024Vals w : ℤ) : ℝ)| ≤ 24 := by
                push_cast
                linarith [abs_sub (k1024Vals u : ℝ) (k1024Vals w : ℝ),
                  k1024_vals_abs_le u, k1024_vals_abs_le w]
              linarith))
            (mul_nonneg (hlo_nn u) (hlo_nn w))).trans' ?_
        have := double_sum_taylor_eq_moments q_lo k1024Vals (1 / 16)
        calc (3 / 100 : ℝ) ≤ (888 / 100 : ℝ) * (1 / 16) ^ 2 := by norm_num
          _ ≤ ∑ u : Fin 17, ∑ w : Fin 17,
                q_lo u * q_lo w *
                  (((1 / 16 : ℝ) * ((k1024Vals u - k1024Vals w : ℤ) : ℝ)) ^ 2 / 2 -
                    ((1 / 16 : ℝ) * ((k1024Vals u - k1024Vals w : ℤ) : ℝ)) ^ 4 / 24) := by
              rw [this]; nlinarith [hs2, hs4]
          _ = ∑ u : Fin 17, ∑ w : Fin 17,
                q_lo u * q_lo w *
                  ((((k1024Vals u - k1024Vals w : ℤ) : ℝ) * (1 / 16)) ^ 2 / 2 -
                    (((k1024Vals u - k1024Vals w : ℤ) : ℝ) * (1 / 16)) ^ 4 / 24) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
      exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (by linarith only [hmom_lo])) (by norm_num)
    · by_cases h2 : θ ≤ 1 / 4
      · let S : Finset (Fin 17) := Finset.univ.erase 8
        have hlb := lb_sum_pair_of_tail q_lo k1024Vals θ (1 / 8) (1 / 4) 8 S
          (by norm_num) (by linarith) h2 rfl (Finset.notMem_erase 8 _) hlo_nn
          (fun u _ => by fin_cases u <;> norm_num [k1024Vals])
        have hnum : (3 / 100 : ℝ) ≤
            2 * q_lo 8 * ∑ u ∈ S, q_lo u * (((k1024Vals u : ℝ) * (1 / 8)) ^ 2 / 2 - ((k1024Vals u : ℝ) * (1 / 8)) ^ 4 / 24) := by
          let q_loQ : Fin 17 → ℚ := fun u => k1024Wts u * r ^ k1024Vals u / M
          have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 8 *
              ∑ u ∈ S, q_loQ u * (((k1024Vals u : ℚ) * (1 / 8)) ^ 2 / 2 - ((k1024Vals u : ℚ) * (1 / 8)) ^ 4 / 24) := by
            rw [Finset.sum_erase_eq_sub (Finset.mem_univ (8 : Fin 17))]
            simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
              q_loQ, k1024Wts, k1024Vals, r, M, Matrix.cons_val_zero, Matrix.cons_val_succ]
            norm_num
          exact by
            simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
              Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
              (Rat.cast_le (K := ℝ)).mpr hq
        exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
      · by_cases h3 : θ ≤ 1 / 2
        · let S : Finset (Fin 17) := {3, 4, 5, 6, 7, 9, 10, 11, 12, 13}
          have hlb := lb_sum_pair_of_tail q_lo k1024Vals θ (1 / 4) (1 / 2) 8 S
            (by norm_num) (by linarith) h3 rfl (by simp [S]) hlo_nn
            (fun u hu => by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                norm_num [k1024Vals])
          have hnum : (3 / 100 : ℝ) ≤
              2 * q_lo 8 * ∑ u ∈ S, q_lo u * (((k1024Vals u : ℝ) * (1 / 4)) ^ 2 / 2 - ((k1024Vals u : ℝ) * (1 / 4)) ^ 4 / 24) := by
            let q_loQ : Fin 17 → ℚ := fun u => k1024Wts u * r ^ k1024Vals u / M
            have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 8 *
                ∑ u ∈ S, q_loQ u * (((k1024Vals u : ℚ) * (1 / 4)) ^ 2 / 2 - ((k1024Vals u : ℚ) * (1 / 4)) ^ 4 / 24) := by
              simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                Fin.reduceEq, or_self, not_false_eq_true, q_loQ, k1024Wts, k1024Vals, r, M]
              norm_num
            simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
              Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
              (Rat.cast_le (K := ℝ)).mpr hq
          exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
        · by_cases h4 : θ ≤ 1
          · let S : Finset (Fin 17) := {5, 6, 7, 9, 10, 11}
            have hlb := lb_sum_pair_of_tail q_lo k1024Vals θ (1 / 2) 1 8 S
              (by norm_num) (by linarith) h4 rfl (by simp [S]) hlo_nn
              (fun u hu => by
                simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [k1024Vals])
            have hnum : (3 / 100 : ℝ) ≤
                2 * q_lo 8 * ∑ u ∈ S, q_lo u * (((k1024Vals u : ℝ) * (1 / 2)) ^ 2 / 2 - ((k1024Vals u : ℝ) * (1 / 2)) ^ 4 / 24) := by
              let q_loQ : Fin 17 → ℚ := fun u => k1024Wts u * r ^ k1024Vals u / M
              have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 8 *
                  ∑ u ∈ S, q_loQ u * (((k1024Vals u : ℚ) * (1 / 2)) ^ 2 / 2 - ((k1024Vals u : ℚ) * (1 / 2)) ^ 4 / 24) := by
                simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                  Fin.reduceEq, or_self, not_false_eq_true, q_loQ, k1024Wts, k1024Vals, r, M]
                norm_num
              simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                (Rat.cast_le (K := ℝ)).mpr hq
            exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
          · by_cases h5 : θ ≤ 3 / 2
            · let S : Finset (Fin 17) := {6, 7, 9, 10}
              have hlb := lb_sum_pair_of_tail q_lo k1024Vals θ 1 (3 / 2) 8 S
                (by norm_num) (by linarith) h5 rfl (by simp [S]) hlo_nn
                (fun u hu => by
                  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with rfl | rfl | rfl | rfl <;> norm_num [k1024Vals])
              have hnum : (3 / 100 : ℝ) ≤
                  2 * q_lo 8 * ∑ u ∈ S, q_lo u * (((k1024Vals u : ℝ) * 1) ^ 2 / 2 - ((k1024Vals u : ℝ) * 1) ^ 4 / 24) := by
                let q_loQ : Fin 17 → ℚ := fun u => k1024Wts u * r ^ k1024Vals u / M
                have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 8 *
                    ∑ u ∈ S, q_loQ u * (((k1024Vals u : ℚ) * 1) ^ 2 / 2 - ((k1024Vals u : ℚ) * 1) ^ 4 / 24) := by
                  simp only [S, q_loQ, k1024Wts, k1024Vals, r, M]
                  norm_num
                simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                  Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                  (Rat.cast_le (K := ℝ)).mpr hq
              exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)
            · let S : Finset (Fin 17) := {7, 9}
              have hlb := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu =>
                mul_le_mul_of_nonneg_left
                  (one_sub_cos_lb_abs_one_pi (a := 3 / 2) (by norm_num) (by linarith only [h5]) hθ.2
                    (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
                        rcases hu with rfl | rfl <;> norm_num [k1024Vals])) (hlo_nn u))
                (by linarith only [hlo_nn 8])).trans
                (double_sum_ge_u0_subset q_lo k1024Vals θ 8 S rfl (by simp [S]) hlo_nn)
              have hnum : (3 / 100 : ℝ) ≤
                  2 * q_lo 8 * ∑ u ∈ S, q_lo u * (((k1024Vals u : ℝ) * (3 / 2)) ^ 2 / 2 - ((k1024Vals u : ℝ) * (3 / 2)) ^ 4 / 24) := by
                let q_loQ : Fin 17 → ℚ := fun u => k1024Wts u * r ^ k1024Vals u / M
                have hq : (3 / 100 : ℚ) ≤ 2 * q_loQ 8 *
                    ∑ u ∈ S, q_loQ u * (((k1024Vals u : ℚ) * (3 / 2)) ^ 2 / 2 - ((k1024Vals u : ℚ) * (3 / 2)) ^ 4 / 24) := by
                  simp only [S, q_loQ, k1024Wts, k1024Vals, r, M]
                  norm_num
                simpa only [q_lo, q_loQ, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow,
                  Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using
                  (Rat.cast_le (K := ℝ)).mpr hq
              exact norm_pow_two_mul_le_exp (lb := 3 / 100) ((hφ_sq θ).trans (sub_le_sub_left (hnum.trans hlb) 1)) (by norm_num)

/-- **Kopis-768 tightened single-coefficient DFR bound (`≤ 2⁻¹⁴⁴`).**
Improves `kopis768_single_coeff_dfr_error_bound` (`2⁻¹³⁹`) by `5` bits via Fourier/Bahadur–Rao. -/
theorem kopis768_single_coeff_dfr_tight_bound :
    pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
      (2 ^ 144 : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF xiphos768Params).toOuterMeasure
        {ω | kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)} ≤
      ((2 : ℝ≥0∞) ^ 144)⁻¹ := by
  let r : ℚ := 31 / 28; let M : ℚ := 105987 / 100000; let C : ℚ := 3 / 1000 + (2 ^ 20 : ℚ)⁻¹
  have hreal : pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
      (2 ^ 144 : ℝ)⁻¹ := by
    refine (kopis_single_coeff_bahadur_rao_prob_le xiphos768Params (r := r) (M := M) (C := C)
      (by norm_num) prodTermRatMGF_k768_le (by norm_num) (by decide) k768_charFn_integral_le).trans ?_
    have hrat : (C * (r / (r - 1))) *
        (M ^ kopisInnerTerms xiphos768Params /
          r ^ (xiphos768Params.q / 4 - 2 ^ xiphos768Params.shiftQP * 2 ^ (xiphos768Params.shiftPT - 1))) *
        ((1 + r ^ (2 ^ xiphos768Params.shiftQP - 1)) /
          ((2 ^ xiphos768Params.shiftPT : ℚ) * (r ^ (2 ^ xiphos768Params.shiftQP) - 1))) ≤
        (2 ^ 144 : ℚ)⁻¹ := by
      rw [kopis768_innerTerms_eq,
        show xiphos768Params.q / 4 - 2 ^ xiphos768Params.shiftQP * 2 ^ (xiphos768Params.shiftPT - 1) = 1792 from rfl,
        show 2 ^ xiphos768Params.shiftQP - 1 = 7 from rfl,
        show (2 ^ xiphos768Params.shiftPT : ℚ) = 64 by norm_num [xiphos768Params, XiphosParams.shiftPT],
        show 2 ^ xiphos768Params.shiftQP = 8 from rfl,
        show (1536 : ℕ) = 6 * 256 from rfl, show (1792 : ℕ) = 7 * 256 from rfl, div_pow_mul_eq']
      rw [show C * (r / (r - 1)) * (M ^ 6 / r ^ 7) ^ 256 * ((1 + r ^ 7) / (64 * (r ^ 8 - 1))) =
          (M ^ 6 / r ^ 7) ^ 256 * (C * (r / (r - 1)) * ((1 + r ^ 7) / (64 * (r ^ 8 - 1)))) by ring]
      generalize hxdef : M ^ 6 / r ^ 7 = x
      have hx0 : 0 ≤ x := by rw [← hxdef]; positivity
      have h1 := dyadic_sq_le' 1 hx0 (by rw [← hxdef]; norm_num [M, r] : x ≤ (695169 / 1000000 : ℚ) / (2 ^ 0 : ℚ))
        (b := 966520 / 1000000) (by norm_num) (k' := 1) rfl
      have h2 := dyadic_sq_le' 0 (sq_nonneg _) h1 (b := 934161 / 1000000) (by norm_num) (k' := 2) rfl
      have h3 := dyadic_sq_le' 0 (sq_nonneg _) h2 (b := 872657 / 1000000) (by norm_num) (k' := 4) rfl
      have h4 := dyadic_sq_le' 0 (sq_nonneg _) h3 (b := 761531 / 1000000) (by norm_num) (k' := 8) rfl
      have h5 := dyadic_sq_le' 0 (sq_nonneg _) h4 (b := 579930 / 1000000) (by norm_num) (k' := 16) rfl
      have h6 := dyadic_sq_le' 1 (sq_nonneg _) h5 (b := 672638 / 1000000) (by norm_num) (k' := 33) rfl
      have h7 := dyadic_sq_le' 1 (sq_nonneg _) h6 (b := 904884 / 1000000) (by norm_num) (k' := 67) rfl
      have h8 := dyadic_sq_le' 0 (sq_nonneg _) h7 (b := 818816 / 1000000) (by norm_num) (k' := 134) rfl
      exact dyadic_mul_le_inv_two_pow' 10 (pow_nonneg hx0 256) (by norm_num [C, r])
        ((by ring : (((((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 256) ▸ h8)
        (p_hi := 1171 / 1000000) (by norm_num [C, r]) (by norm_num) rfl
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  exact ⟨hreal, ofReal_inv_two_pow' 144 ▸ toOuterMeasure_le_of_pmfProb_le _ _ hreal⟩

/-- **Kopis-1024 tightened single-coefficient DFR bound (`≤ 2⁻¹⁷³`).**
Improves `kopis1024_single_coeff_dfr_error_bound` (`2⁻¹⁶⁷`) by `6` bits via Fourier/Bahadur–Rao. -/
theorem kopis1024_single_coeff_dfr_tight_bound :
    pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
      (2 ^ 173 : ℝ)⁻¹ ∧
    (kopisCoeffSamplePMF xiphos1024Params).toOuterMeasure
        {ω | kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)} ≤
      ((2 : ℝ≥0∞) ^ 173)⁻¹ := by
  let r : ℚ := 28 / 25; let M : ℚ := 105539 / 100000; let C : ℚ := 3 / 1000 + (2 ^ 20 : ℚ)⁻¹
  have hreal : pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
      (2 ^ 173 : ℝ)⁻¹ := by
    refine (kopis_single_coeff_bahadur_rao_prob_le xiphos1024Params (r := r) (M := M) (C := C)
      (by norm_num) prodTermRatMGF_k1024_le (by norm_num) (by decide) k1024_charFn_integral_le).trans ?_
    have hrat : (C * (r / (r - 1))) *
        (M ^ kopisInnerTerms xiphos1024Params /
          r ^ (xiphos1024Params.q / 4 - 2 ^ xiphos1024Params.shiftQP * 2 ^ (xiphos1024Params.shiftPT - 1))) *
        ((1 + r ^ (2 ^ xiphos1024Params.shiftQP - 1)) /
          ((2 ^ xiphos1024Params.shiftPT : ℚ) * (r ^ (2 ^ xiphos1024Params.shiftQP) - 1))) ≤
        (2 ^ 173 : ℚ)⁻¹ := by
      rw [kopis1024_innerTerms_eq,
        show xiphos1024Params.q / 4 - 2 ^ xiphos1024Params.shiftQP * 2 ^ (xiphos1024Params.shiftPT - 1) = 1984 from rfl,
        show 2 ^ xiphos1024Params.shiftQP - 1 = 7 from rfl,
        show (2 ^ xiphos1024Params.shiftPT : ℚ) = 16 by norm_num [xiphos1024Params, XiphosParams.shiftPT],
        show 2 ^ xiphos1024Params.shiftQP = 8 from rfl,
        show (2048 : ℕ) = 32 * 64 from rfl, show (1984 : ℕ) = 31 * 64 from rfl, div_pow_mul_eq']
      rw [show C * (r / (r - 1)) * (M ^ 32 / r ^ 31) ^ 64 * ((1 + r ^ 7) / (16 * (r ^ 8 - 1))) =
          (M ^ 32 / r ^ 31) ^ 64 * (C * (r / (r - 1)) * ((1 + r ^ 7) / (16 * (r ^ 8 - 1)))) by ring]
      generalize hxdef : M ^ 32 / r ^ 31 = x
      have hx0 : 0 ≤ x := by rw [← hxdef]; positivity
      have h0 : x ≤ (669141 / 1000000 : ℚ) / (2 ^ 2 : ℚ) := by
        have hfac : M ^ 32 / r ^ 31 = (M ^ 8 / r ^ 8) ^ 3 * (M ^ 8 / r ^ 7) := by
          have hr0 : r ≠ 0 := by norm_num [r]
          field_simp [hr0]
        rw [← hxdef, hfac]
        exact (mul_le_mul (pow_le_pow_left₀ (by norm_num [M, r])
            (by norm_num [M, r] : M ^ 8 / r ^ 8 ≤ 621670 / 1000000) 3)
          (by norm_num [M, r] : M ^ 8 / r ^ 7 ≤ 696270 / 1000000)
          (by norm_num [M, r]) (by norm_num [M, r])).trans (by norm_num)
      have h1 := dyadic_sq_le' 1 hx0 h0 (b := 895500 / 1000000) (by norm_num) (k' := 5) rfl
      have h2 := dyadic_sq_le' 0 (sq_nonneg _) h1 (b := 801921 / 1000000) (by norm_num) (k' := 10) rfl
      have h3 := dyadic_sq_le' 0 (sq_nonneg _) h2 (b := 643078 / 1000000) (by norm_num) (k' := 20) rfl
      have h4 := dyadic_sq_le' 1 (sq_nonneg _) h3 (b := 827099 / 1000000) (by norm_num) (k' := 41) rfl
      have h5 := dyadic_sq_le' 0 (sq_nonneg _) h4 (b := 684093 / 1000000) (by norm_num) (k' := 82) rfl
      have h6 := dyadic_sq_le' 1 (sq_nonneg _) h5 (b := 935967 / 1000000) (by norm_num) (k' := 165) rfl
      exact dyadic_mul_le_inv_two_pow' 8 (pow_nonneg hx0 64) (by norm_num [C, r])
        ((by ring : (((((x ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = x ^ 64) ▸ h6)
        (p_hi := 3809 / 1000000) (by norm_num [C, r]) (by norm_num) rfl
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  exact ⟨hreal, ofReal_inv_two_pow' 173 ▸ toOuterMeasure_le_of_pmfProb_le _ _ hreal⟩

/-- **Kopis-768 tightened 256-coordinate CBD DFR bound (`≤ 2⁻¹³⁶`).** -/
theorem kopis768_cbd_dfr_tight_bound :
    (256 : ℝ) * pmfProb (kopisCoeffSamplePMF xiphos768Params)
        (fun ω => kopisNoiseQExceeds xiphos768Params (kopisCoeffNoiseQ xiphos768Params ω)) ≤
      (2 ^ 136 : ℝ)⁻¹ :=
  (mul_le_mul_of_nonneg_left kopis768_single_coeff_dfr_tight_bound.1 (by positivity)).trans_eq
    (by rw [show (144 : ℕ) = 136 + 8 from rfl, pow_add, mul_inv]; norm_num)

/-- **Kopis-1024 tightened 256-coordinate CBD DFR bound (`≤ 2⁻¹⁶⁵`).** -/
theorem kopis1024_cbd_dfr_tight_bound :
    (256 : ℝ) * pmfProb (kopisCoeffSamplePMF xiphos1024Params)
        (fun ω => kopisNoiseQExceeds xiphos1024Params (kopisCoeffNoiseQ xiphos1024Params ω)) ≤
      (2 ^ 165 : ℝ)⁻¹ :=
  (mul_le_mul_of_nonneg_left kopis1024_single_coeff_dfr_tight_bound.1 (by positivity)).trans_eq
    (by rw [show (173 : ℕ) = 165 + 8 from rfl, pow_add, mul_inv]; norm_num)

/-- **Kopis-768 tightened single-key PKE decryption-failure bound (`≤ 2⁻¹³⁶`).**
Closes the `5`-bit Chernoff gap relative to `kopis768_pke_decrypt_fail_prob_le_of_independence`
(`2⁻¹³¹`). Conditional on `KopisDfrIndependenceAssumption` (one-sided marginal tail domination
against exact `kopisCoeffSamplePMF` with zero additive XOF slack); see
`kopis768_pke_decrypt_fail_prob_le_of_tail_le` for the relaxed `2⁻¹⁴⁴` threshold. Does not remove
the `M`-key gap to `pkeMaxKeyDfr`. -/
theorem kopis768_pke_decrypt_fail_prob_le_of_independence_tight {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hInd : KopisDfrIndependenceAssumption xiphos768Params ν matA secS secS' m) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos768Params (secS ω)
          (pkeEncryptFromNonce xiphos768Params
            (pkeKeyGenFromSamples xiphos768Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 136)⁻¹ :=
  (kopis_pke_decrypt_fail_prob_le_of_independence xiphos768Params ν matA secS secS' m hInd).trans <|
    (ENNReal.ofReal_le_ofReal kopis768_cbd_dfr_tight_bound).trans_eq (ofReal_inv_two_pow' 136)

/-- **Kopis-1024 tightened single-key PKE decryption-failure bound (`≤ 2⁻¹⁶⁵`).**
Closes the `6`-bit Chernoff gap relative to `kopis1024_pke_decrypt_fail_prob_le_of_independence`
(`2⁻¹⁵⁹`). Conditional on `KopisDfrIndependenceAssumption` (one-sided marginal tail domination
against exact `kopisCoeffSamplePMF` with zero additive XOF slack); see
`kopis1024_pke_decrypt_fail_prob_le_of_tail_le` for the relaxed `2⁻¹⁷³` threshold. Does not remove
the `M`-key gap to `pkeMaxKeyDfr`. -/
theorem kopis1024_pke_decrypt_fail_prob_le_of_independence_tight {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hInd : KopisDfrIndependenceAssumption xiphos1024Params ν matA secS secS' m) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos1024Params (secS ω)
          (pkeEncryptFromNonce xiphos1024Params
            (pkeKeyGenFromSamples xiphos1024Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 165)⁻¹ :=
  (kopis_pke_decrypt_fail_prob_le_of_independence xiphos1024Params ν matA secS secS' m hInd).trans <|
    (ENNReal.ofReal_le_ofReal kopis1024_cbd_dfr_tight_bound).trans_eq (ofReal_inv_two_pow' 165)

/-! ## Weakened marginal tail-bound endpoints (`≤ 2⁻¹⁴⁴` / `≤ 2⁻¹⁷³`) -/

/-- Assumption: each coordinate of the exact rounding-residual linear form `dfrLinearForm`
matching `(pkeNoiseQ P A s s' m).coeff k` exceeds `[-q/4, q/4)` with probability at most
`ε_coeff` under `ν`. Relaxes `KopisDfrIndependenceAssumption` from the exact model tail to an
explicit upper threshold `ε_coeff`. -/
structure KopisCoeffTailBound (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ)
    (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) (ε_coeff : ℝ) : Prop where
  /-- One-sided marginal tail cap on `dfrLinearForm` evaluated on the real rounding residuals. -/
  hmarg : ∀ k : Fin P.n,
    pmfProb ν (fun ω => kopisNoiseQExceeds P
      (dfrLinearForm P
        (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P (matA ω) (secS ω) (secS' ω) idx),
                     pkeNoiseSignSecret P (secS ω) (secS' ω) k idx))
        (roundErrRtVal P (pkeNoiseRtIndex P (matA ω) (secS ω) (secS' ω) m k)))) ≤ ε_coeff

/-- `KopisDfrIndependenceAssumption` implies `KopisCoeffTailBound` whenever the model tail is at
most `ε_coeff`. -/
theorem kopisCoeffTailBound_of_independence (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) {ε_coeff : ℝ}
    (hInd : KopisDfrIndependenceAssumption P ν matA secS secS' m)
    (hε : pmfProb (kopisCoeffSamplePMF P) (fun ω => kopisNoiseQExceeds P (kopisCoeffNoiseQ P ω)) ≤
      ε_coeff) :
    KopisCoeffTailBound P ν matA secS secS' m ε_coeff :=
  ⟨fun k => (hInd.hmarg k).trans hε⟩

/-- Kopis-768 specialization of `kopisCoeffTailBound_of_independence` at `ε_coeff = 2⁻¹⁴⁴`. -/
theorem kopis768_coeffTailBound_of_independence
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hInd : KopisDfrIndependenceAssumption xiphos768Params ν matA secS secS' m) :
    KopisCoeffTailBound xiphos768Params ν matA secS secS' m (2 ^ 144 : ℝ)⁻¹ :=
  kopisCoeffTailBound_of_independence xiphos768Params ν matA secS secS' m hInd
    kopis768_single_coeff_dfr_tight_bound.1

/-- Kopis-1024 specialization of `kopisCoeffTailBound_of_independence` at `ε_coeff = 2⁻¹⁷³`. -/
theorem kopis1024_coeffTailBound_of_independence
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hInd : KopisDfrIndependenceAssumption xiphos1024Params ν matA secS secS' m) :
    KopisCoeffTailBound xiphos1024Params ν matA secS secS' m (2 ^ 173 : ℝ)⁻¹ :=
  kopisCoeffTailBound_of_independence xiphos1024Params ν matA secS secS' m hInd
    kopis1024_single_coeff_dfr_tight_bound.1

/-- **Generic PKE-to-DFR bridge from `KopisCoeffTailBound`.** Rewrites each coefficient of
`pkeNoiseQ` via `pkeNoiseQ_coeff_eq_dfrLinearForm` and applies a `P.n`-coordinate union bound. -/
theorem kopis_pke_decrypt_fail_prob_le_of_tail_le (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (m : Poly2 P) {ε_coeff : ℝ}
    (hTail : KopisCoeffTailBound P ν matA secS secS' m ε_coeff) :
    ν.toOuterMeasure
        {ω | pkeDecrypt P (secS ω)
          (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ENNReal.ofReal ((P.n : ℝ) * ε_coeff) :=
  kopis_pke_decrypt_fail_prob_le_of_noise_model P ν matA secS secS' m fun k => by
    have h := hTail.hmarg k
    have heq : (fun ω => kopisNoiseQExceeds P ((pkeNoiseQ P (matA ω) (secS ω) (secS' ω) m).coeff k)) =
      (fun ω => kopisNoiseQExceeds P
        (dfrLinearForm P
          (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P (matA ω) (secS ω) (secS' ω) idx),
                       pkeNoiseSignSecret P (secS ω) (secS' ω) k idx))
          (roundErrRtVal P (pkeNoiseRtIndex P (matA ω) (secS ω) (secS' ω) m k)))) :=
      funext fun ω => congrArg (kopisNoiseQExceeds P)
        (pkeNoiseQ_coeff_eq_dfrLinearForm P (matA ω) (secS ω) (secS' ω) m k)
    simpa only [heq] using h

/-- **Kopis-768 single-key PKE decryption-failure bound (`≤ 2⁻¹³⁶`) from `2⁻¹⁴⁴` tail cap.**
Weakens `kopis768_pke_decrypt_fail_prob_le_of_independence_tight` by requiring only
`KopisCoeffTailBound` at `2⁻¹⁴⁴` instead of domination by the exact `kopisCoeffSamplePMF` tail.
Still conditional on one-sided marginal tail domination with zero additive XOF slack, and does not
remove the `M`-key gap to `pkeMaxKeyDfr`. -/
theorem kopis768_pke_decrypt_fail_prob_le_of_tail_le {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (m : Poly2 xiphos768Params)
    (hTail : KopisCoeffTailBound xiphos768Params ν matA secS secS' m (2 ^ 144 : ℝ)⁻¹) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos768Params (secS ω)
          (pkeEncryptFromNonce xiphos768Params
            (pkeKeyGenFromSamples xiphos768Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 136)⁻¹ := by
  have h := kopis_pke_decrypt_fail_prob_le_of_tail_le xiphos768Params ν matA secS secS' m hTail
  have hmul : (xiphos768Params.n : ℝ) * (2 ^ 144 : ℝ)⁻¹ = (2 ^ 136 : ℝ)⁻¹ := by
    rw [show xiphos768Params.n = 256 from rfl, show (144 : ℕ) = 136 + 8 from rfl, pow_add, mul_inv]
    norm_num
  rwa [hmul, ofReal_inv_two_pow' 136] at h

/-- **Kopis-1024 single-key PKE decryption-failure bound (`≤ 2⁻¹⁶⁵`) from `2⁻¹⁷³` tail cap.**
Weakens `kopis1024_pke_decrypt_fail_prob_le_of_independence_tight` by requiring only
`KopisCoeffTailBound` at `2⁻¹⁷³` instead of domination by the exact `kopisCoeffSamplePMF` tail.
Still conditional on one-sided marginal tail domination with zero additive XOF slack, and does not
remove the `M`-key gap to `pkeMaxKeyDfr`. -/
theorem kopis1024_pke_decrypt_fail_prob_le_of_tail_le {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (m : Poly2 xiphos1024Params)
    (hTail : KopisCoeffTailBound xiphos1024Params ν matA secS secS' m (2 ^ 173 : ℝ)⁻¹) :
    ν.toOuterMeasure
        {ω | pkeDecrypt xiphos1024Params (secS ω)
          (pkeEncryptFromNonce xiphos1024Params
            (pkeKeyGenFromSamples xiphos1024Params (matA ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 165)⁻¹ := by
  have h := kopis_pke_decrypt_fail_prob_le_of_tail_le xiphos1024Params ν matA secS secS' m hTail
  have hmul : (xiphos1024Params.n : ℝ) * (2 ^ 173 : ℝ)⁻¹ = (2 ^ 165 : ℝ)⁻¹ := by
    rw [show xiphos1024Params.n = 256 from rfl, show (173 : ℕ) = 165 + 8 from rfl, pow_add, mul_inv]
    norm_num
  rwa [hmul, ofReal_inv_two_pow' 165] at h

/-! ## Message independence of Kopis PKE noise and decryption failure -/

private theorem two_pow_shiftPT_dvd_half_p (P : XiphosParams) :
    2 ^ P.shiftPT ∣ 2 ^ (P.logP - 1) :=
  Nat.pow_dvd_pow 2 (by unfold XiphosParams.shiftPT; have := P.hlogT_pos; omega)

private theorem zmod_p_mod_shiftPT_sub_encode (P : XiphosParams) (x : ZMod P.p) (m : ZMod 2) :
    (x - encodeMsgCoeff P m + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT =
      (x + (P.h1 : ZMod P.p)).val % 2 ^ P.shiftPT := by
  have hdvd : 2 ^ P.shiftPT ∣ P.p := ⟨P.T, P.p_eq_shift_mul_T⟩
  have hcast : ZMod.castHom hdvd (ZMod (2 ^ P.shiftPT)) (encodeMsgCoeff P m) = 0 := by
    unfold encodeMsgCoeff
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right (two_pow_shiftPT_dvd_half_p P) m.val
  have heq : ZMod.castHom hdvd (ZMod (2 ^ P.shiftPT)) (x - encodeMsgCoeff P m + (P.h1 : ZMod P.p)) =
      ZMod.castHom hdvd (ZMod (2 ^ P.shiftPT)) (x + (P.h1 : ZMod P.p)) := by
    simp [map_add, map_sub, hcast]
  have hval := congrArg ZMod.val heq
  have hcast_val : ∀ z : ZMod P.p, (ZMod.castHom hdvd (ZMod (2 ^ P.shiftPT)) z).val =
      z.val % 2 ^ P.shiftPT := fun z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.val_natCast]
  simpa only [hcast_val] using hval

/-- `pkeNoiseRtIndex` does not depend on the message `m` because `2 ^ shiftPT ∣ 2 ^ (logP - 1)`. -/
theorem pkeNoiseRtIndex_eq_zero_msg (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P)
    (k : Fin P.n) :
    pkeNoiseRtIndex P A s s' m k = pkeNoiseRtIndex P A s s' 0 k := by
  apply Fin.ext; dsimp only [pkeNoiseRtIndex]
  simp only [Poly.sub_coeff, encodeMsgPoly, Poly.map_coeff, Poly.zero_coeff,
    show encodeMsgCoeff P 0 = 0 by simp [encodeMsgCoeff], sub_zero]
  exact zmod_p_mod_shiftPT_sub_encode P _ _

/-- `pkeCiphertextNoiseP` is identically equal to its value at `m = 0`. -/
theorem pkeCiphertextNoiseP_eq_zero_msg (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeCiphertextNoiseP P A s s' m = pkeCiphertextNoiseP P A s s' 0 := by
  ext k
  have h1 : (pkeCiphertextNoiseP P A s s' m).coeff k =
      roundErrRtVal P (pkeNoiseRtIndex P A s s' m k) := compressToRTErr_eq_roundErrRtVal P _
  have h2 : (pkeCiphertextNoiseP P A s s' 0).coeff k =
      roundErrRtVal P (pkeNoiseRtIndex P A s s' 0 k) := compressToRTErr_eq_roundErrRtVal P _
  rw [h1, h2, pkeNoiseRtIndex_eq_zero_msg]

/-- `pkeNoiseQ` is identically equal to its value at `m = 0`. -/
theorem pkeNoiseQ_eq_zero_msg (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeNoiseQ P A s s' m = pkeNoiseQ P A s s' 0 := by
  ext k; simp only [pkeNoiseQ, pkeCiphertextNoiseP_eq_zero_msg]

/-- `KopisDfrIndependenceAssumption` at `m = 0` implies it for every message `m : Poly2 P`. -/
theorem kopisDfrIndependenceAssumption_of_zero_msg (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    (hInd0 : KopisDfrIndependenceAssumption P ν matA secS secS' 0) (m : Poly2 P) :
    KopisDfrIndependenceAssumption P ν matA secS secS' m :=
  ⟨fun k => by simpa only [pkeNoiseRtIndex_eq_zero_msg] using hInd0.hmarg k⟩

/-- `KopisCoeffTailBound` at `m = 0` implies it for every message `m : Poly2 P`. -/
theorem kopisCoeffTailBound_of_zero_msg (P : XiphosParams)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Ω → MatR (ZMod P.q) P.n P.ℓ) (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ)
    {ε_coeff : ℝ}
    (hTail0 : KopisCoeffTailBound P ν matA secS secS' 0 ε_coeff) (m : Poly2 P) :
    KopisCoeffTailBound P ν matA secS secS' m ε_coeff :=
  ⟨fun k => by simpa only [pkeNoiseRtIndex_eq_zero_msg] using hTail0.hmarg k⟩

private theorem decodeMsgCoeff_sub_encodeMsgCoeff (P : XiphosParams) (x : ZMod P.p) (m : ZMod 2) :
    decodeMsgCoeff P (x - encodeMsgCoeff P m) = decodeMsgCoeff P x + m := by
  have hhalf : 2 ^ (P.logP - 1) = P.p / 2 := by
    rw [P.p_eq_two_mul_half, Nat.mul_div_right _ (by omega)]
  have h2 : P.p = 2 * 2 ^ (P.logP - 1) := P.p_eq_two_mul_half
  have hm : m.val = 0 ∨ m.val = 1 := by have := m.val_lt; omega
  rcases hm with h0 | h1
  · have hm0 : m = 0 := ZMod.val_injective 2 (by simpa using h0)
    subst hm0; simp [encodeMsgCoeff]
  · have hm1 : m = 1 := ZMod.val_injective 2 (by rw [ZMod.val_one]; exact h1)
    subst hm1
    unfold decodeMsgCoeff encodeMsgCoeff
    rw [ZMod.val_one, one_mul]
    set H := 2 ^ (P.logP - 1)
    set y := x + (P.h2 : ZMod P.p)
    have hsub : x - (H : ZMod P.p) + (P.h2 : ZMod P.p) = y + (H : ZMod P.p) := by
      have h2H : (H : ZMod P.p) + (H : ZMod P.p) = 0 := by
        rw [← Nat.cast_add, show H + H = P.p by omega, ZMod.natCast_self]
      have hneg : -(H : ZMod P.p) = (H : ZMod P.p) := neg_eq_iff_add_eq_zero.mpr h2H
      rw [show x - (H : ZMod P.p) + (P.h2 : ZMod P.p) = x + (P.h2 : ZMod P.p) + -(H : ZMod P.p) by ring, hneg]
    rw [hsub]
    have hHpos : 0 < H := Nat.two_pow_pos _
    have hylt : y.val < 2 * H := h2 ▸ y.val_lt
    by_cases hlow : y.val < H
    · have hval : (y + (H : ZMod P.p)).val = y.val + H := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hval, Nat.div_eq_of_lt hlow,
        show (y.val + H) / H = 1 by rw [Nat.add_div_right _ hHpos, Nat.div_eq_of_lt hlow]]
      simp
    · have hval : (y + (H : ZMod P.p)).val = y.val - H := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega),
          show y.val + H = (y.val - H) + P.p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hq1 : y.val / H = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hHpos).mpr (by omega)))
          ((Nat.le_div_iff_mul_le hHpos).mpr (by omega))
      rw [hval, Nat.div_eq_of_lt (by omega), hq1]
      decide

/-- **Exact message invariance of Kopis decryption:** decrypting an encryption of `m` equals
decrypting an encryption of `0` plus `m` in `R₂`. -/
theorem pkeDecrypt_pkeEncrypt_eq_zero_add (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') =
      pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) 0 s') + m := by
  ext k
  have hcm : (shiftLeftFromTPoly P (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s').cm).coeff k =
      (shiftLeftFromTPoly P (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) 0 s').cm).coeff k -
        encodeMsgCoeff P (m.coeff k) := by
    have hm_id := shiftLeftFromT_compressToRTCoeff P
      ((vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s') -
        encodeMsgPoly P m).coeff k)
    have h0_id := shiftLeftFromT_compressToRTCoeff P
      ((vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s') -
        encodeMsgPoly P 0).coeff k)
    have herr_eq : compressToRTErr P
        ((vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s') -
          encodeMsgPoly P m).coeff k) =
      compressToRTErr P
        ((vecDot (compressToR10 P (matVecMul (matTranspose A) s)) (vecMap (castQP P) s') -
          encodeMsgPoly P 0).coeff k) :=
      congrArg (fun f : PolyZ P.n => f.coeff k) (pkeCiphertextNoiseP_eq_zero_msg P A s s' m)
    change shiftLeftFromT P (compressToRTCoeff P _) = shiftLeftFromT P (compressToRTCoeff P _) - _
    dsimp only [pkeKeyGenFromSamples]
    rw [hm_id, h0_id, herr_eq]
    simp only [Poly.sub_coeff, encodeMsgPoly, Poly.map_coeff, Poly.zero_coeff,
      show encodeMsgCoeff P 0 = 0 by simp [encodeMsgCoeff], sub_zero]
    ring
  change decodeMsgCoeff P ((vecDot _ _ - shiftLeftFromTPoly P _).coeff k) =
    decodeMsgCoeff P ((vecDot _ _ - shiftLeftFromTPoly P _).coeff k) + m.coeff k
  simp only [Poly.sub_coeff, hcm]
  have hneg_enc : -encodeMsgCoeff P (m.coeff k) = encodeMsgCoeff P (m.coeff k) := by
    unfold encodeMsgCoeff
    have hm : (m.coeff k).val = 0 ∨ (m.coeff k).val = 1 := by have := (m.coeff k).val_lt; omega
    rcases hm with h0 | h1
    · simp [h0]
    · rw [h1, one_mul]
      refine neg_eq_iff_add_eq_zero.mpr ?_
      rw [← Nat.cast_add, show 2 ^ (P.logP - 1) + 2 ^ (P.logP - 1) = P.p by
        have := P.p_eq_two_mul_half; omega, ZMod.natCast_self]
  rw [show ∀ a b : ZMod P.p, a - (b - encodeMsgCoeff P (m.coeff k)) =
      a - b - encodeMsgCoeff P (m.coeff k) from fun a b => by
    calc a - (b - encodeMsgCoeff P (m.coeff k))
        = a - b + encodeMsgCoeff P (m.coeff k) := by ring
      _ = a - b + -encodeMsgCoeff P (m.coeff k) := by rw [hneg_enc]
      _ = a - b - encodeMsgCoeff P (m.coeff k) := by ring]
  exact decodeMsgCoeff_sub_encodeMsgCoeff P _ _

/-- **Exact message independence of Kopis decryption failure** (0 bits lost over all `2²⁵⁶` messages). -/
theorem pkeDecrypt_pkeEncrypt_eq_iff_zero_msg (P : XiphosParams)
    (A : MatR (ZMod P.q) P.n P.ℓ) (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) m s') ≠ m ↔
      pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P A s) 0 s') ≠ 0 := by
  rw [pkeDecrypt_pkeEncrypt_eq_zero_add]
  constructor <;> intro h heq <;> exact h (by simpa using congrArg (· + m) heq)

/-! ## Honest bridge to `pkeMaxKeyDfr`, `PublishedKeyDfrBound`, and `UnifiedROM.hDFR` -/

/-- Under message-independent failure, `pkeKeyDfr` collapses with `0` bits loss to `m₀`. -/
theorem pkeKeyDfr_eq_msg_of_msg_indep {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (pk : T.Pk) (m₀ : T.Msg)
    (hmsg : ∀ m r, alg.pkeDecrypt s (alg.pkeEncrypt r pk m) ≠ m ↔
      alg.pkeDecrypt s (alg.pkeEncrypt r pk m₀) ≠ m₀) :
    pkeKeyDfr alg s pk =
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r pk m₀) ≠ m₀} := by
  unfold pkeKeyDfr
  refine le_antisymm (iSup_le fun m => ?_) (le_iSup_of_le m₀ le_rfl)
  exact le_of_eq (congrArg (uniform T.FoRand).toOuterMeasure (Set.ext fun r => hmsg m r))

/-- For abstract `alg` satisfying the explicit equivalence `hfail` with algebraic Kopis PKE,
`pkeKeyDfr` equals the single-message `eMsg.symm 0` failure probability (`0` bits lost over all
`2²⁵⁶` messages). `hfail` is an explicit hypothesis and is not discharged for arbitrary
`XiphosAlg`. -/
theorem kopis_pkeKeyDfr_eq_zero_msg {T : XiphosTypes} (P : XiphosParams)
    (alg : XiphosAlg T)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ)
    (eSec : T.SecretVec → VecR (ZMod P.q) P.n P.ℓ)
    (eMsg : T.Msg ≃ Poly2 P)
    (s : T.SecretVec) (matSeed : T.Seed)
    (hfail : ∀ m r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) m) ≠ m ↔
      pkeDecrypt P (eSec s)
        (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (genMat matSeed) (eSec s))
          (eMsg m) (genEncSecret r)) ≠ eMsg m) :
    pkeKeyDfr alg s (alg.derivePk s matSeed) =
      (uniform T.FoRand).toOuterMeasure
        {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) (eMsg.symm 0)) ≠
          eMsg.symm 0} := by
  refine pkeKeyDfr_eq_msg_of_msg_indep alg s (alg.derivePk s matSeed) (eMsg.symm 0) fun m r => ?_
  rw [hfail m r, hfail (eMsg.symm 0) r, Equiv.apply_symm_apply]
  exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg P (genMat matSeed) (eSec s) (genEncSecret r) (eMsg m)

/-- **Generic `M`-key `UnifiedROM.hDFR` bridge from per-key message-`m₀` marginals.**
Uses `⨆ j ≤ ∑ j` inside `𝔼_{s, rho}` (losing `log₂ M` bits). -/
theorem unifiedRom_hDFR_of_key_marginal {T : XiphosTypes} {M : ℕ}
    (alg : XiphosAlg T) (secretDist : PMF T.SecretVec) (diversifiers : Fin M → T.Div)
    (m₀ : T.Msg) {δ : ℝ≥0∞}
    (hmsg : ∀ s rho m r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s rho) m) ≠ m ↔
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s rho) m₀) ≠ m₀)
    (hmarg : ∀ j : Fin M,
      ∑' s : T.SecretVec, secretDist s *
        ∑' rho : Fin M → T.Seed, uniform (Fin M → T.Seed) rho *
          (uniform T.FoRand).toOuterMeasure
            {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀} ≤ δ) :
    ∑' s : T.SecretVec, secretDist s *
      ∑' rho : Fin M → T.Seed, uniform (Fin M → T.Seed) rho *
        pkeMaxKeyDfr alg s (fun j => (diversifiers j, alg.derivePk s (rho j))) ≤
      (M : ℝ≥0∞) * δ := by
  have hpt : ∀ (s : T.SecretVec) (rho : Fin M → T.Seed),
      pkeMaxKeyDfr alg s (fun j => (diversifiers j, alg.derivePk s (rho j))) ≤
        ∑ j : Fin M, (uniform T.FoRand).toOuterMeasure
          {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀} := by
    intro s rho; unfold pkeMaxKeyDfr
    refine iSup_le fun j => ?_
    rw [pkeKeyDfr_eq_msg_of_msg_indep alg s (alg.derivePk s (rho j)) m₀ (hmsg s (rho j))]
    exact Finset.single_le_sum (f := fun j : Fin M => (uniform T.FoRand).toOuterMeasure
      {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀})
      (fun _ _ => bot_le) (Finset.mem_univ j)
  refine (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (ENNReal.tsum_le_tsum fun rho =>
    mul_le_mul_right (hpt s rho) _) _).trans ?_
  have hswap : (∑' s : T.SecretVec, secretDist s *
        ∑' rho : Fin M → T.Seed, uniform (Fin M → T.Seed) rho *
          ∑ j : Fin M, (uniform T.FoRand).toOuterMeasure
            {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀}) =
      ∑ j : Fin M, ∑' s : T.SecretVec, secretDist s *
        ∑' rho : Fin M → T.Seed, uniform (Fin M → T.Seed) rho *
          (uniform T.FoRand).toOuterMeasure
            {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀} := by
    calc (∑' s : T.SecretVec, secretDist s *
            ∑' rho : Fin M → T.Seed, uniform (Fin M → T.Seed) rho *
              ∑ j : Fin M, (uniform T.FoRand).toOuterMeasure
                {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀})
        = ∑' s : T.SecretVec, ∑ j : Fin M, secretDist s *
            ∑' rho : Fin M → T.Seed, uniform (Fin M → T.Seed) rho *
              (uniform T.FoRand).toOuterMeasure
                {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rho j)) m₀) ≠ m₀} :=
          tsum_congr fun s => by
            simp_rw [Finset.mul_sum]
            rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Finset.mul_sum]
      _ = _ := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  rw [hswap]
  exact (Finset.sum_le_sum fun j _ => hmarg j).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])

/-- **Generic `M`-key `PublishedKeyDfrBound` bridge from per-key message-`m₀` marginals.**
Expands `PublishedKeyDfrBound` via `publishedKeyDfrAvg_eq` and applies `⨆ j ≤ ∑ j`, yielding
`PublishedKeyDfrBound cfg (M * δ)`. -/
theorem publishedKeyDfrBound_of_key_marginal {T : XiphosTypes} [Fintype T.Div]
    [Fintype T.ClassicalSS] [Fintype T.Epk] {M m : ℕ}
    (cfg : HonestQromConfig T M m) (m₀ : T.Msg) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmsg : ∀ s rho msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg) ≠ msg ↔
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) m₀) ≠ m₀)
    (hmarg : ∀ j : Fin M,
      ∑' s : T.SecretVec, cfg.secretDist s *
        ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
          (uniform T.FoRand).toOuterMeasure
            {r | cfg.alg.pkeDecrypt s
              (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))) m₀) ≠ m₀} ≤
        ENNReal.ofReal δ) :
    PublishedKeyDfrBound cfg ((M : ℝ) * δ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  refine ⟨mul_nonneg (Nat.cast_nonneg M) hδ, ?_⟩
  rw [publishedKeyDfrAvg_eq cfg]
  let failP (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (j : Fin M) : ℝ≥0∞ :=
    (uniform T.FoRand).toOuterMeasure
      {r | cfg.alg.pkeDecrypt s
        (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))) m₀) ≠ m₀}
  have hsum_enn : (∑' s : T.SecretVec, cfg.secretDist s *
        ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
          pkeMaxKeyDfr cfg.alg s
            (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))) ≤
      ENNReal.ofReal ((M : ℝ) * δ) := by
    have hptE : ∀ s rhoOf,
        pkeMaxKeyDfr cfg.alg s
          (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))) ≤
        ∑ j : Fin M, failP s rhoOf j := fun s rhoOf =>
      iSup_le fun j => by
        rw [pkeKeyDfr_eq_msg_of_msg_indep cfg.alg s _ m₀ (hmsg s (rhoOf (cfg.diversifiers j)))]
        exact Finset.single_le_sum (f := failP s rhoOf) (fun _ _ => bot_le) (Finset.mem_univ j)
    refine (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (ENNReal.tsum_le_tsum fun rhoOf =>
      mul_le_mul_right (hptE s rhoOf) _) _).trans ?_
    have hswap : (∑' s : T.SecretVec, cfg.secretDist s *
          ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf * ∑ j : Fin M, failP s rhoOf j) =
        ∑ j : Fin M, ∑' s : T.SecretVec, cfg.secretDist s *
          ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf * failP s rhoOf j := by
      calc (∑' s : T.SecretVec, cfg.secretDist s *
              ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
                ∑ j : Fin M, failP s rhoOf j)
          = ∑' s : T.SecretVec, ∑ j : Fin M, cfg.secretDist s *
              ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf * failP s rhoOf j :=
            tsum_congr fun s => by
              simp_rw [Finset.mul_sum]
              rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Finset.mul_sum]
        _ = _ := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    rw [hswap]
    exact (Finset.sum_le_sum fun j _ => hmarg j).trans_eq <| by
      simp [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have hconv : (∑' s : T.SecretVec, (cfg.secretDist s).toReal *
        ∑' rhoOf : T.Div → T.Seed, (uniform (T.Div → T.Seed) rhoOf).toReal *
          (pkeMaxKeyDfr cfg.alg s
            (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))).toReal) =
      (∑' s : T.SecretVec, cfg.secretDist s *
        ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
          pkeMaxKeyDfr cfg.alg s
            (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))).toReal := by
    have hmax_le1 : ∀ (s : T.SecretVec) (rhoOf : T.Div → T.Seed),
        pkeMaxKeyDfr cfg.alg s
          (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))) ≤ 1 :=
      fun s rhoOf => iSup_le fun j => iSup_le fun msg => by
        rw [PMF.toOuterMeasure_apply]
        exact (ENNReal.tsum_le_tsum fun r => Set.indicator_le_self _ _ r).trans_eq
          (uniform T.FoRand).tsum_coe
    have hinner_ne : ∀ s, (∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
        pkeMaxKeyDfr cfg.alg s
          (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))) ≠ ⊤ :=
      fun s => ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (ENNReal.tsum_le_tsum fun rhoOf => mul_le_mul_right (hmax_le1 s rhoOf) _).trans_eq
          (by simpa using (uniform (T.Div → T.Seed)).tsum_coe)
    rw [ENNReal.tsum_toReal_eq fun s => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (hinner_ne s)]
    refine tsum_congr fun s => ?_
    rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq fun rhoOf => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hmax_le1 s rhoOf))]
    congr 1; exact tsum_congr fun rhoOf => ENNReal.toReal_mul.symm
  rw [hconv]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg M) hδ))

/-- **Kopis-768 all-message multi-key union bound (`M = 10⁶`, `≤ 2⁻¹¹⁶`).**
Specialized to `M = 10⁶`; improves `kopis768_pke_multi_key_fixed_msg_union_bound` (`2⁻¹¹¹`) by `5`
bits and covers all `m : Poly2` via `pkeDecrypt_pkeEncrypt_eq_iff_zero_msg`. Conditional on
`KopisDfrIndependenceAssumption` (one-sided marginal tail domination with zero additive XOF
slack) on each key `j` at `m = 0`. -/
theorem kopis768_pke_multi_key_all_msg_union_bound_tight {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Fin (10 ^ 6) → Ω → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (hInd0 : ∀ j : Fin (10 ^ 6),
      KopisDfrIndependenceAssumption xiphos768Params ν (matA j) secS secS' 0) :
    ν.toOuterMeasure {ω | ∃ (j : Fin (10 ^ 6)) (m : Poly2 xiphos768Params),
      pkeDecrypt xiphos768Params (secS ω)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (matA j ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 116)⁻¹ := by
  have hsub : {ω | ∃ (j : Fin (10 ^ 6)) (m : Poly2 xiphos768Params),
      pkeDecrypt xiphos768Params (secS ω)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (matA j ω) (secS ω)) m (secS' ω)) ≠ m} =
    {ω | ∃ j : Fin (10 ^ 6),
      pkeDecrypt xiphos768Params (secS ω)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (matA j ω) (secS ω)) 0 (secS' ω)) ≠ 0} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, m, hm⟩
      exact ⟨j, (pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos768Params _ _ _ m).mp hm⟩
    · rintro ⟨j, h0⟩; exact ⟨j, 0, h0⟩
  rw [hsub]
  refine (kopis_pke_union_bound_over_keys_fixed_msg xiphos768Params (10 ^ 6) ν matA secS secS' 0
    fun j => kopis768_pke_decrypt_fail_prob_le_of_independence_tight ν (matA j) secS secS' 0 (hInd0 j)).trans ?_
  have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 20 := by exact_mod_cast (by norm_num : 10 ^ 6 ≤ 2 ^ 20)
  calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹
      ≤ (2 : ℝ≥0∞) ^ 20 * ((2 : ℝ≥0∞) ^ 136)⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 116)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 136 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 116 by rw [← pow_add],
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]

/-- **Kopis-1024 all-message multi-key union bound (`M = 10⁶`, `≤ 2⁻¹⁴⁵`).**
Specialized to `M = 10⁶`; improves `kopis1024_pke_multi_key_fixed_msg_union_bound` (`2⁻¹³⁹`) by `6`
bits and covers all `m : Poly2` via `pkeDecrypt_pkeEncrypt_eq_iff_zero_msg`. Conditional on
`KopisDfrIndependenceAssumption` (one-sided marginal tail domination with zero additive XOF
slack) on each key `j` at `m = 0`. -/
theorem kopis1024_pke_multi_key_all_msg_union_bound_tight {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (matA : Fin (10 ^ 6) → Ω → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (secS secS' : Ω → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (hInd0 : ∀ j : Fin (10 ^ 6),
      KopisDfrIndependenceAssumption xiphos1024Params ν (matA j) secS secS' 0) :
    ν.toOuterMeasure {ω | ∃ (j : Fin (10 ^ 6)) (m : Poly2 xiphos1024Params),
      pkeDecrypt xiphos1024Params (secS ω)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (matA j ω) (secS ω)) m (secS' ω)) ≠ m} ≤
      ((2 : ℝ≥0∞) ^ 145)⁻¹ := by
  have hsub : {ω | ∃ (j : Fin (10 ^ 6)) (m : Poly2 xiphos1024Params),
      pkeDecrypt xiphos1024Params (secS ω)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (matA j ω) (secS ω)) m (secS' ω)) ≠ m} =
    {ω | ∃ j : Fin (10 ^ 6),
      pkeDecrypt xiphos1024Params (secS ω)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (matA j ω) (secS ω)) 0 (secS' ω)) ≠ 0} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, m, hm⟩
      exact ⟨j, (pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos1024Params _ _ _ m).mp hm⟩
    · rintro ⟨j, h0⟩; exact ⟨j, 0, h0⟩
  rw [hsub]
  refine (kopis_pke_union_bound_over_keys_fixed_msg xiphos1024Params (10 ^ 6) ν matA secS secS' 0
    fun j => kopis1024_pke_decrypt_fail_prob_le_of_independence_tight ν (matA j) secS secS' 0 (hInd0 j)).trans ?_
  have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 20 := by exact_mod_cast (by norm_num : 10 ^ 6 ≤ 2 ^ 20)
  calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹
      ≤ (2 : ℝ≥0∞) ^ 20 * ((2 : ℝ≥0∞) ^ 165)⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 145)⁻¹ := by
        rw [show (2 : ℝ≥0∞) ^ 165 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 145 by rw [← pow_add],
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]

/-- **Sharpness of the `M`-factor under per-key marginals (abstract toy witness).**
For any `M ≥ 1` and `δ ∈ [0, 1]` with `M * δ ≤ 1`, disjoint indicator events on `Option (Fin M)`
each of probability `δ` satisfy `E[X_j] = δ` for every `j` yet `E[⨆ j, X_j] = M * δ`. This is an
abstract disjoint-indicator toy (not a Kopis shared-secret witness): it shows single-key marginals
alone cannot eliminate the `M · δ` factor in `PublishedKeyDfrBound` / `UnifiedROM.hDFR`.
Independence across `M` keys alone does not eliminate the `M · δ` order on `E[⨆ j, X_j]` either;
closing the `20`-bit gap at `M = 10⁶` requires a stronger cross-key tail-concentration bound on
`Pr_r[Fail(s, pk_j, 0, r)]` or pulling `⨆ j` outside `E_{s, rhoOf}`. -/
theorem max_key_expect_sharp_counterexample {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hMδ : (M : ℝ) * δ ≤ 1) :
    ∃ (μ : PMF (Option (Fin M))) (X : Fin M → Option (Fin M) → ℝ),
      (∀ j ω, 0 ≤ X j ω ∧ X j ω ≤ 1) ∧
      (∀ j : Fin M, pmfExpect μ (X j) = δ) ∧
      pmfExpect μ (fun ω => ⨆ j : Fin M, X j ω) = (M : ℝ) * δ := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let w : Option (Fin M) → ℝ≥0∞ := fun o =>
    match o with
    | some _ => ENNReal.ofReal δ
    | none => ENNReal.ofReal (1 - (M : ℝ) * δ)
  have hsum : ∑ o : Option (Fin M), w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
      ← ENNReal.ofReal_add (by linarith) (mul_nonneg (Nat.cast_nonneg M) hδ0)]
    simp
  let μ : PMF (Option (Fin M)) := PMF.ofFintype w hsum
  let X : Fin M → Option (Fin M) → ℝ := fun j o => if o = some j then 1 else 0
  refine ⟨μ, X, ?_, ?_, ?_⟩
  · intro j o; dsimp only [X]; split_ifs <;> norm_num
  · intro j
    unfold pmfExpect
    rw [Finset.sum_eq_single (some j)]
    · simp only [X, ↓reduceIte, mul_one, μ, PMF.ofFintype_apply, w, ENNReal.toReal_ofReal hδ0]
    · intro o _ ho; simp [X, ho]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold pmfExpect
    have hsup : ∀ o : Option (Fin M), (⨆ j : Fin M, X j o) = if o.isSome then 1 else 0 := by
      intro o
      cases o with
      | none =>
        have : ∀ j : Fin M, X j none = 0 := fun j => by simp [X]
        simp [this]
      | some j₀ =>
        simp only [Option.isSome_some, ↓reduceIte]
        have hbdd : BddAbove (Set.range fun j : Fin M => X j (some j₀)) :=
          ⟨1, by rintro _ ⟨j, rfl⟩; dsimp only [X]; split_ifs <;> norm_num⟩
        refine le_antisymm (ciSup_le fun j => by dsimp only [X]; split_ifs <;> norm_num) ?_
        exact le_ciSup_of_le hbdd j₀ (by simp [X])
    simp_rw [hsup]
    rw [Fintype.sum_option]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
      Option.isSome_some, mul_one, μ, PMF.ofFintype_apply, w, ENNReal.toReal_ofReal hδ0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem key_fail_iter_tsum_eq {T : XiphosTypes} {I : Type*} [Fintype I] [DecidableEq I]
    [Fintype T.SecretVec] [Fintype T.Seed] [Nonempty T.Seed] (P : XiphosParams)
    (alg : XiphosAlg T) (secretDist : PMF T.SecretVec)
    (genMat : T.Seed → MatR (ZMod P.q) P.n P.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod P.q) P.n P.ℓ)
    (eSec : T.SecretVec → VecR (ZMod P.q) P.n P.ℓ)
    (eMsg : T.Msg ≃ Poly2 P)
    (hfail : ∀ s matSeed msg r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt P (eSec s)
        (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (idx : I) :
    (∑' s : T.SecretVec, secretDist s *
      ∑' rhoOf : I → T.Seed, uniform (I → T.Seed) rhoOf *
        (uniform T.FoRand).toOuterMeasure
          {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (rhoOf idx)) (eMsg.symm 0)) ≠
            eMsg.symm 0}) =
    (prodPMF secretDist (prodPMF (uniform (I → T.Seed)) (uniform T.FoRand))).toOuterMeasure
      {ω | pkeDecrypt P (eSec ω.1)
        (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (genMat (ω.2.1 idx)) (eSec ω.1))
          0 (genEncSecret ω.2.2)) ≠ 0} := by
  rw [tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rhoOf _ => ?_
  rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := hfail s (rhoOf idx) (eMsg.symm 0) r
  rw [Equiv.apply_symm_apply] at h
  by_cases hc : alg.pkeDecrypt s
      (alg.pkeEncrypt r (alg.derivePk s (rhoOf idx)) (eMsg.symm 0)) ≠ eMsg.symm 0
  · simp [Set.indicator, hc, h.mp hc, prodPMF_apply]
  · simp [Set.indicator, hc, mt h.mpr hc]

/-- **Generic single-key `pkeChallengeDfr` bridge from message-`m₀` failure marginal.**
Evaluates `honestSampleAvg` on `challengeIdx` (no `M`-key union loss) and transfers the `rStarBits`
marginal from `uniform (BitVec m)` to `uniform T.FoRand` via `cfg.codec.toFoRandEquiv`. -/
theorem pkeChallengeDfr_le_of_key_marginal {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] {M m : ℕ}
    (cfg : HonestQromConfig T M m) (m₀ : T.Msg) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmsg : ∀ s rho msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg) ≠ msg ↔
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) m₀) ≠ m₀)
    (hmarg : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      (∑' s : T.SecretVec, cfg.secretDist s *
        ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
          (uniform T.FoRand).toOuterMeasure
            {r | cfg.alg.pkeDecrypt s
              (cfg.alg.pkeEncrypt r
                (cfg.alg.derivePk s (rhoOf (cfg.diversifiers cfg.challengeIdx))) m₀) ≠ m₀}) ≤
        ENNReal.ofReal δ) :
    pkeChallengeDfr cfg ≤ δ := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let failEv (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (rBits : BitVec m) : Prop :=
    cfg.alg.pkeDecrypt s
      (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits)
        (cfg.alg.derivePk s (rhoOf (cfg.diversifiers cfg.challengeIdx))) m₀) ≠ m₀
  let _ : DecidablePred fun t : T.SecretVec × (T.Div → T.Seed) × BitVec m => failEv t.1 t.2.1 t.2.2 :=
    fun _ => Classical.propDecidable _
  have hpure : ∀ (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (rBits : BitVec m),
      (if failEv s rhoOf rBits then (1 : ℝ) else 0) =
        ((PMF.pure (decide (failEv s rhoOf rBits)) true : ℝ≥0∞)).toReal := fun s rhoOf rBits => by
    by_cases h : failEv s rhoOf rBits <;> simp [h]
  have hrew : pkeChallengeDfr cfg =
      (((honestSampleDist cfg).bind fun smp =>
        PMF.pure (decide (failEv smp.secretVec smp.rhoOf smp.rStarBits))) true).toReal := by
    unfold pkeChallengeDfr honestSampleAvg
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    refine tsum_congr fun smp => ?_
    rw [ENNReal.toReal_mul, ← hpure]
    congr 1
    have hiff := hmsg smp.secretVec (smp.rhoOf (cfg.diversifiers cfg.challengeIdx))
      smp.mStar (smp.rStar cfg)
    change (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) =
      if failEv smp.secretVec smp.rhoOf smp.rStarBits then 1 else 0
    by_cases hc : failEv smp.secretVec smp.rhoOf smp.rStarBits
    · simp [hc, show cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar from
        hiff.mpr hc]
    · simp [hc, show ¬ (cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar) from
        mt hiff.mp hc]
  have hcollapse : ((honestSampleDist cfg).bind fun smp =>
        PMF.pure (decide (failEv smp.secretVec smp.rhoOf smp.rStarBits))) true =
      ∑' s : T.SecretVec, cfg.secretDist s *
        ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
          (uniform T.FoRand).toOuterMeasure
            {r | cfg.alg.pkeDecrypt s
              (cfg.alg.pkeEncrypt r
                (cfg.alg.derivePk s (rhoOf (cfg.diversifiers cfg.challengeIdx))) m₀) ≠ m₀} := by
    unfold honestSampleDist
    simp only [PMF.bind_bind, PMF.map, Function.comp_apply, PMF.pure_bind]
    have htail_const : ∀ s rhoOf rBits,
        ((uniform (BitVec m)).bind fun _ =>
          (uniform (BitVec m)).bind fun _ =>
          (uniform (T.Seed × T.Div → BitVec m)).bind fun _ =>
          (uniform (T.Msg × T.CtHash → BitVec m)).bind fun _ =>
          (uniform (T.Seed × T.CtHash → BitVec m)).bind fun _ =>
          (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun _ =>
            PMF.pure (decide (failEv s rhoOf rBits))) =
        PMF.pure (decide (failEv s rhoOf rBits)) := fun _ _ _ => by simp only [PMF.bind_const]
    simp_rw [htail_const, PMF.bind_const]
    simp only [PMF.bind_apply]
    refine tsum_congr fun s => ?_
    congr 1; refine tsum_congr fun rhoOf => ?_
    congr 1
    have hr_eq : (∑' rBits : BitVec m, uniform (BitVec m) rBits *
          PMF.pure (decide (failEv s rhoOf rBits)) true) =
        (uniform (BitVec m)).toOuterMeasure {rBits | failEv s rhoOf rBits} := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun rBits => ?_
      by_cases h : failEv s rhoOf rBits <;> simp [Set.indicator, h]
    rw [hr_eq, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
    have hcard : Fintype.card (BitVec m) = Fintype.card T.FoRand :=
      Fintype.card_congr cfg.codec.toFoRandEquiv
    refine Fintype.sum_equiv cfg.codec.toFoRandEquiv _ _ fun rBits => ?_
    by_cases h : failEv s rhoOf rBits
    · simp [Set.indicator, h, failEv, uniform, PMF.ofFintype_apply, hcard]
    · simp [Set.indicator, h, failEv]
  rw [hrew, hcollapse]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarg).trans_eq (ENNReal.toReal_ofReal hδ)

/-- **Kopis-768 single-key `pkeChallengeDfr` bridge (`≤ 2⁻¹³⁶`, no `M`-key union loss).**
Bounds `pkeChallengeDfr cfg` directly on `cfg.challengeIdx` for any `M`. Conditional on
`KopisCoeffTailBound` at `2⁻¹⁴⁴` (one-sided marginal tail domination with zero additive XOF slack)
at `m = 0`, and explicit equivalence `hfail` (not discharged for arbitrary `XiphosAlg`). -/
theorem kopis768_pkeChallengeDfr_le_of_tail_le {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] {M m : ℕ}
    (cfg : HonestQromConfig T M m)
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      KopisCoeffTailBound xiphos768Params
        (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
        (fun ω => genMat (ω.2.1 (cfg.diversifiers cfg.challengeIdx)))
        (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2)
        0 (2 ^ 144 : ℝ)⁻¹) :
    pkeChallengeDfr cfg ≤ (2 ^ 136 : ℝ)⁻¹ := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  refine pkeChallengeDfr_le_of_key_marginal cfg (eMsg.symm 0) (by positivity)
    (fun s rho msg r => ?_) ?_
  · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
    exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos768Params
      (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
  · let ν := prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand))
    rw [key_fail_iter_tsum_eq xiphos768Params cfg.alg cfg.secretDist
        genMat genEncSecret eSec eMsg hfail (cfg.diversifiers cfg.challengeIdx),
      ofReal_inv_two_pow' 136]
    exact kopis768_pke_decrypt_fail_prob_le_of_tail_le ν
      (fun ω => genMat (ω.2.1 (cfg.diversifiers cfg.challengeIdx)))
      (fun ω => eSec ω.1) (fun ω => genEncSecret ω.2.2) 0 hTail0

/-- **Kopis-1024 single-key `pkeChallengeDfr` bridge (`≤ 2⁻¹⁶⁵`, no `M`-key union loss).**
Bounds `pkeChallengeDfr cfg` directly on `cfg.challengeIdx` for any `M`. Conditional on
`KopisCoeffTailBound` at `2⁻¹⁷³` (one-sided marginal tail domination with zero additive XOF slack)
at `m = 0`, and explicit equivalence `hfail` (not discharged for arbitrary `XiphosAlg`). -/
theorem kopis1024_pkeChallengeDfr_le_of_tail_le {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] {M m : ℕ}
    (cfg : HonestQromConfig T M m)
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      KopisCoeffTailBound xiphos1024Params
        (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
        (fun ω => genMat (ω.2.1 (cfg.diversifiers cfg.challengeIdx)))
        (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2)
        0 (2 ^ 173 : ℝ)⁻¹) :
    pkeChallengeDfr cfg ≤ (2 ^ 165 : ℝ)⁻¹ := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  refine pkeChallengeDfr_le_of_key_marginal cfg (eMsg.symm 0) (by positivity)
    (fun s rho msg r => ?_) ?_
  · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
    exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos1024Params
      (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
  · let ν := prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand))
    rw [key_fail_iter_tsum_eq xiphos1024Params cfg.alg cfg.secretDist
        genMat genEncSecret eSec eMsg hfail (cfg.diversifiers cfg.challengeIdx),
      ofReal_inv_two_pow' 165]
    exact kopis1024_pke_decrypt_fail_prob_le_of_tail_le ν
      (fun ω => genMat (ω.2.1 (cfg.diversifiers cfg.challengeIdx)))
      (fun ω => eSec ω.1) (fun ω => genEncSecret ω.2.2) 0 hTail0

/-- **Kopis-768 single-key `pkeChallengeDfr` bridge (`≤ 2⁻¹³⁶`, no `M`-key union loss).**
Corollary of `kopis768_pkeChallengeDfr_le_of_tail_le` from `KopisDfrIndependenceAssumption`
(one-sided marginal tail domination with zero additive XOF slack) on `cfg.challengeIdx` at `m = 0`,
plus explicit `hfail` (not discharged for arbitrary `XiphosAlg`). -/
theorem kopis768_pkeChallengeDfr_le_of_independence {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] {M m : ℕ}
    (cfg : HonestQromConfig T M m)
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hInd0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      KopisDfrIndependenceAssumption xiphos768Params
        (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
        (fun ω => genMat (ω.2.1 (cfg.diversifiers cfg.challengeIdx)))
        (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2)
        0) :
    pkeChallengeDfr cfg ≤ (2 ^ 136 : ℝ)⁻¹ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  kopis768_pkeChallengeDfr_le_of_tail_le cfg genMat genEncSecret eSec eMsg hfail
    (kopis768_coeffTailBound_of_independence _ _ _ _ 0 hInd0)

/-- **Kopis-1024 single-key `pkeChallengeDfr` bridge (`≤ 2⁻¹⁶⁵`, no `M`-key union loss).**
Corollary of `kopis1024_pkeChallengeDfr_le_of_tail_le` from `KopisDfrIndependenceAssumption`
(one-sided marginal tail domination with zero additive XOF slack) on `cfg.challengeIdx` at `m = 0`,
plus explicit `hfail` (not discharged for arbitrary `XiphosAlg`). -/
theorem kopis1024_pkeChallengeDfr_le_of_independence {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] {M m : ℕ}
    (cfg : HonestQromConfig T M m)
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hInd0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      KopisDfrIndependenceAssumption xiphos1024Params
        (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
        (fun ω => genMat (ω.2.1 (cfg.diversifiers cfg.challengeIdx)))
        (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2)
        0) :
    pkeChallengeDfr cfg ≤ (2 ^ 165 : ℝ)⁻¹ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  kopis1024_pkeChallengeDfr_le_of_tail_le cfg genMat genEncSecret eSec eMsg hfail
    (kopis1024_coeffTailBound_of_independence _ _ _ _ 0 hInd0)

/-- **Kopis-768 `PublishedKeyDfrBound` bridge (`M = 10⁶`, `εDfr = 2⁻¹¹⁶`) from `2⁻¹⁴⁴` tail cap.**
Specialized to `M = 10⁶`. Conditional on `KopisCoeffTailBound` at `2⁻¹⁴⁴` (one-sided marginal tail
domination with zero additive XOF slack) on each key `j : Fin (10 ^ 6)` at `m = 0`, and explicit
`hfail` (not discharged for arbitrary `XiphosAlg`). Does not yield `2⁻¹³⁶` because `⨆ j` sits inside
`𝔼_{s, rhoOf}`. -/
theorem kopis768_publishedKeyDfrBound_of_tail_le {T : XiphosTypes} [Fintype T.Div]
    [Fintype T.SecretVec] [Fintype T.ClassicalSS] [Fintype T.Epk] {m : ℕ}
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisCoeffTailBound xiphos768Params
          (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 (cfg.diversifiers j)))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0 (2 ^ 144 : ℝ)⁻¹) :
    PublishedKeyDfrBound cfg ((2 ^ 116 : ℝ)⁻¹) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  have hbound : PublishedKeyDfrBound cfg (((10 ^ 6 : ℕ) : ℝ) * (2 ^ 136 : ℝ)⁻¹) := by
    refine publishedKeyDfrBound_of_key_marginal cfg (eMsg.symm 0) (by positivity)
      (fun s rho msg r => ?_) (fun j => ?_)
    · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
      exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos768Params
        (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
    · let ν := prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand))
      rw [key_fail_iter_tsum_eq xiphos768Params cfg.alg cfg.secretDist
          genMat genEncSecret eSec eMsg hfail (cfg.diversifiers j),
        ofReal_inv_two_pow' 136]
      exact kopis768_pke_decrypt_fail_prob_le_of_tail_le ν
        (fun ω => genMat (ω.2.1 (cfg.diversifiers j))) (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2) 0 (hTail0 j)
  refine ⟨by positivity, hbound.2.trans ?_⟩
  have h10 : ((10 ^ 6 : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := by norm_num
  calc ((10 ^ 6 : ℕ) : ℝ) * (2 ^ 136 : ℝ)⁻¹
      ≤ (2 ^ 20 : ℝ) * (2 ^ 136 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = (2 ^ 116 : ℝ)⁻¹ := by norm_num

/-- **Kopis-1024 `PublishedKeyDfrBound` bridge (`M = 10⁶`, `εDfr = 2⁻¹⁴⁵`) from `2⁻¹⁷³` tail cap.**
Specialized to `M = 10⁶`. Conditional on `KopisCoeffTailBound` at `2⁻¹⁷³` (one-sided marginal tail
domination with zero additive XOF slack) on each key `j : Fin (10 ^ 6)` at `m = 0`, and explicit
`hfail` (not discharged for arbitrary `XiphosAlg`). Does not yield `2⁻¹⁶⁵` because `⨆ j` sits inside
`𝔼_{s, rhoOf}`. -/
theorem kopis1024_publishedKeyDfrBound_of_tail_le {T : XiphosTypes} [Fintype T.Div]
    [Fintype T.SecretVec] [Fintype T.ClassicalSS] [Fintype T.Epk] {m : ℕ}
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisCoeffTailBound xiphos1024Params
          (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 (cfg.diversifiers j)))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0 (2 ^ 173 : ℝ)⁻¹) :
    PublishedKeyDfrBound cfg ((2 ^ 145 : ℝ)⁻¹) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  have hbound : PublishedKeyDfrBound cfg (((10 ^ 6 : ℕ) : ℝ) * (2 ^ 165 : ℝ)⁻¹) := by
    refine publishedKeyDfrBound_of_key_marginal cfg (eMsg.symm 0) (by positivity)
      (fun s rho msg r => ?_) (fun j => ?_)
    · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
      exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos1024Params
        (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
    · let ν := prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand))
      rw [key_fail_iter_tsum_eq xiphos1024Params cfg.alg cfg.secretDist
          genMat genEncSecret eSec eMsg hfail (cfg.diversifiers j),
        ofReal_inv_two_pow' 165]
      exact kopis1024_pke_decrypt_fail_prob_le_of_tail_le ν
        (fun ω => genMat (ω.2.1 (cfg.diversifiers j))) (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2) 0 (hTail0 j)
  refine ⟨by positivity, hbound.2.trans ?_⟩
  have h10 : ((10 ^ 6 : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := by norm_num
  calc ((10 ^ 6 : ℕ) : ℝ) * (2 ^ 165 : ℝ)⁻¹
      ≤ (2 ^ 20 : ℝ) * (2 ^ 165 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = (2 ^ 145 : ℝ)⁻¹ := by norm_num

/-- **Kopis-768 `PublishedKeyDfrBound` bridge (`M = 10⁶`, `εDfr = 2⁻¹¹⁶`).**
Specialized to `M = 10⁶`. Conditional on `KopisDfrIndependenceAssumption` (one-sided marginal tail
domination against exact `kopisCoeffSamplePMF` with zero additive XOF slack) on each key
`j : Fin (10 ^ 6)` at `m = 0`, and explicit `hfail` (not discharged for arbitrary `XiphosAlg`).
See `kopis768_publishedKeyDfrBound_of_tail_le` for the relaxed `2⁻¹⁴⁴` threshold. Does not yield
`2⁻¹³⁶` because `⨆ j` sits inside `𝔼_{s, rhoOf}`. -/
theorem kopis768_publishedKeyDfrBound_of_independence {T : XiphosTypes} [Fintype T.Div]
    [Fintype T.SecretVec] [Fintype T.ClassicalSS] [Fintype T.Epk] {m : ℕ}
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hInd0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisDfrIndependenceAssumption xiphos768Params
          (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 (cfg.diversifiers j)))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0) :
    PublishedKeyDfrBound cfg ((2 ^ 116 : ℝ)⁻¹) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  have hbound : PublishedKeyDfrBound cfg (((10 ^ 6 : ℕ) : ℝ) * (2 ^ 136 : ℝ)⁻¹) := by
    refine publishedKeyDfrBound_of_key_marginal cfg (eMsg.symm 0) (by positivity)
      (fun s rho msg r => ?_) (fun j => ?_)
    · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
      exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos768Params
        (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
    · let ν := prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand))
      have heq_prob : (∑' s : T.SecretVec, cfg.secretDist s *
          ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
            (uniform T.FoRand).toOuterMeasure
              {r | cfg.alg.pkeDecrypt s
                (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
                  (eMsg.symm 0)) ≠ eMsg.symm 0}) =
        ν.toOuterMeasure {ω | pkeDecrypt xiphos768Params (eSec ω.1)
          (pkeEncryptFromNonce xiphos768Params
            (pkeKeyGenFromSamples xiphos768Params (genMat (ω.2.1 (cfg.diversifiers j))) (eSec ω.1))
            0 (genEncSecret ω.2.2)) ≠ 0} := by
        rw [tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rhoOf _ => ?_
        rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h := hfail s (rhoOf (cfg.diversifiers j)) (eMsg.symm 0) r
        rw [Equiv.apply_symm_apply] at h
        by_cases hc : cfg.alg.pkeDecrypt s
            (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
              (eMsg.symm 0)) ≠ eMsg.symm 0
        · simp [Set.indicator, hc, h.mp hc, ν, prodPMF_apply]
        · simp [Set.indicator, hc, mt h.mpr hc]
      rw [heq_prob, ofReal_inv_two_pow' 136]
      exact kopis768_pke_decrypt_fail_prob_le_of_independence_tight ν
        (fun ω => genMat (ω.2.1 (cfg.diversifiers j))) (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2) 0 (hInd0 j)
  refine ⟨by positivity, hbound.2.trans ?_⟩
  have h10 : ((10 ^ 6 : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := by norm_num
  calc ((10 ^ 6 : ℕ) : ℝ) * (2 ^ 136 : ℝ)⁻¹
      ≤ (2 ^ 20 : ℝ) * (2 ^ 136 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = (2 ^ 116 : ℝ)⁻¹ := by norm_num

/-- **Kopis-1024 `PublishedKeyDfrBound` bridge (`M = 10⁶`, `εDfr = 2⁻¹⁴⁵`).**
Specialized to `M = 10⁶`. Conditional on `KopisDfrIndependenceAssumption` (one-sided marginal tail
domination against exact `kopisCoeffSamplePMF` with zero additive XOF slack) on each key
`j : Fin (10 ^ 6)` at `m = 0`, and explicit `hfail` (not discharged for arbitrary `XiphosAlg`).
See `kopis1024_publishedKeyDfrBound_of_tail_le` for the relaxed `2⁻¹⁷³` threshold. Does not yield
`2⁻¹⁶⁵` because `⨆ j` sits inside `𝔼_{s, rhoOf}`. -/
theorem kopis1024_publishedKeyDfrBound_of_independence {T : XiphosTypes} [Fintype T.Div]
    [Fintype T.SecretVec] [Fintype T.ClassicalSS] [Fintype T.Epk] {m : ℕ}
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hInd0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisDfrIndependenceAssumption xiphos1024Params
          (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 (cfg.diversifiers j)))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0) :
    PublishedKeyDfrBound cfg ((2 ^ 145 : ℝ)⁻¹) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  have hbound : PublishedKeyDfrBound cfg (((10 ^ 6 : ℕ) : ℝ) * (2 ^ 165 : ℝ)⁻¹) := by
    refine publishedKeyDfrBound_of_key_marginal cfg (eMsg.symm 0) (by positivity)
      (fun s rho msg r => ?_) (fun j => ?_)
    · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
      exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos1024Params
        (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
    · let ν := prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand))
      have heq_prob : (∑' s : T.SecretVec, cfg.secretDist s *
          ∑' rhoOf : T.Div → T.Seed, uniform (T.Div → T.Seed) rhoOf *
            (uniform T.FoRand).toOuterMeasure
              {r | cfg.alg.pkeDecrypt s
                (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
                  (eMsg.symm 0)) ≠ eMsg.symm 0}) =
        ν.toOuterMeasure {ω | pkeDecrypt xiphos1024Params (eSec ω.1)
          (pkeEncryptFromNonce xiphos1024Params
            (pkeKeyGenFromSamples xiphos1024Params (genMat (ω.2.1 (cfg.diversifiers j))) (eSec ω.1))
            0 (genEncSecret ω.2.2)) ≠ 0} := by
        rw [tsum_fintype, PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun rhoOf _ => ?_
        rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h := hfail s (rhoOf (cfg.diversifiers j)) (eMsg.symm 0) r
        rw [Equiv.apply_symm_apply] at h
        by_cases hc : cfg.alg.pkeDecrypt s
            (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
              (eMsg.symm 0)) ≠ eMsg.symm 0
        · simp [Set.indicator, hc, h.mp hc, ν, prodPMF_apply]
        · simp [Set.indicator, hc, mt h.mpr hc]
      rw [heq_prob, ofReal_inv_two_pow' 165]
      exact kopis1024_pke_decrypt_fail_prob_le_of_independence_tight ν
        (fun ω => genMat (ω.2.1 (cfg.diversifiers j))) (fun ω => eSec ω.1)
        (fun ω => genEncSecret ω.2.2) 0 (hInd0 j)
  refine ⟨by positivity, hbound.2.trans ?_⟩
  have h10 : ((10 ^ 6 : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := by norm_num
  calc ((10 ^ 6 : ℕ) : ℝ) * (2 ^ 165 : ℝ)⁻¹
      ≤ (2 ^ 20 : ℝ) * (2 ^ 165 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = (2 ^ 145 : ℝ)⁻¹ := by norm_num

/-- **Kopis-768 `UnifiedROM.hDFR` bridge (`M = 10⁶`, `≤ 2⁻¹¹⁶`) from `2⁻¹⁴⁴` tail cap.**
Produces the exact `hDFR` hypothesis consumed by `unified_rom_capstone_of` when instantiated with
`ucfg.cfg.alg`, `ucfg.cfg.pke.keyCfg.secretDist`, and `ucfg.cfg.diversifiers`. Conditional on
per-key `KopisCoeffTailBound` at `2⁻¹⁴⁴` (one-sided marginal tail domination with zero additive
XOF slack) at `m = 0`, and explicit `hfail` (not discharged for arbitrary `XiphosAlg`). Does not
yield `2⁻¹³⁶` because `⨆ j` sits inside `𝔼_{s, rho}`. -/
theorem kopis768_unifiedRom_hDFR_of_tail_le {T : XiphosTypes} [Fintype T.SecretVec]
    (alg : XiphosAlg T) (secretDist : PMF T.SecretVec) (diversifiers : Fin (10 ^ 6) → T.Div)
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (hfail : ∀ s matSeed msg r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisCoeffTailBound xiphos768Params
          (prodPMF secretDist (prodPMF (uniform (Fin (10 ^ 6) → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 j))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0 (2 ^ 144 : ℝ)⁻¹) :
    ∑' s : T.SecretVec, secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, uniform (Fin (10 ^ 6) → T.Seed) rho *
        pkeMaxKeyDfr alg s (fun j => (diversifiers j, alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 116)⁻¹ := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  refine (unifiedRom_hDFR_of_key_marginal alg secretDist diversifiers (eMsg.symm 0)
    (δ := ((2 : ℝ≥0∞) ^ 136)⁻¹) (fun s rho msg r => ?_) (fun j => ?_)).trans ?_
  · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
    exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos768Params
      (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
  · let ν := prodPMF secretDist (prodPMF (uniform (Fin (10 ^ 6) → T.Seed)) (uniform T.FoRand))
    rw [key_fail_iter_tsum_eq xiphos768Params alg secretDist genMat genEncSecret eSec eMsg hfail j]
    exact kopis768_pke_decrypt_fail_prob_le_of_tail_le ν
      (fun ω => genMat (ω.2.1 j)) (fun ω => eSec ω.1) (fun ω => genEncSecret ω.2.2) 0 (hTail0 j)
  · have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 20 := by
      exact_mod_cast (by norm_num : 10 ^ 6 ≤ 2 ^ 20)
    calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹
        ≤ (2 : ℝ≥0∞) ^ 20 * ((2 : ℝ≥0∞) ^ 136)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 116)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 136 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 116 by rw [← pow_add],
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
            ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)),
            one_mul]

/-- **Kopis-1024 `UnifiedROM.hDFR` bridge (`M = 10⁶`, `≤ 2⁻¹⁴⁵`) from `2⁻¹⁷³` tail cap.**
Produces the exact `hDFR` hypothesis consumed by `unified_rom_capstone_of` when instantiated with
`ucfg.cfg.alg`, `ucfg.cfg.pke.keyCfg.secretDist`, and `ucfg.cfg.diversifiers`. Conditional on
per-key `KopisCoeffTailBound` at `2⁻¹⁷³` (one-sided marginal tail domination with zero additive
XOF slack) at `m = 0`, and explicit `hfail` (not discharged for arbitrary `XiphosAlg`). Does not
yield `2⁻¹⁶⁵` because `⨆ j` sits inside `𝔼_{s, rho}`. -/
theorem kopis1024_unifiedRom_hDFR_of_tail_le {T : XiphosTypes} [Fintype T.SecretVec]
    (alg : XiphosAlg T) (secretDist : PMF T.SecretVec) (diversifiers : Fin (10 ^ 6) → T.Div)
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (hfail : ∀ s matSeed msg r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisCoeffTailBound xiphos1024Params
          (prodPMF secretDist (prodPMF (uniform (Fin (10 ^ 6) → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 j))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0 (2 ^ 173 : ℝ)⁻¹) :
    ∑' s : T.SecretVec, secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, uniform (Fin (10 ^ 6) → T.Seed) rho *
        pkeMaxKeyDfr alg s (fun j => (diversifiers j, alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 145)⁻¹ := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  refine (unifiedRom_hDFR_of_key_marginal alg secretDist diversifiers (eMsg.symm 0)
    (δ := ((2 : ℝ≥0∞) ^ 165)⁻¹) (fun s rho msg r => ?_) (fun j => ?_)).trans ?_
  · rw [hfail s rho msg r, hfail s rho (eMsg.symm 0) r, Equiv.apply_symm_apply]
    exact pkeDecrypt_pkeEncrypt_eq_iff_zero_msg xiphos1024Params
      (genMat rho) (eSec s) (genEncSecret r) (eMsg msg)
  · let ν := prodPMF secretDist (prodPMF (uniform (Fin (10 ^ 6) → T.Seed)) (uniform T.FoRand))
    rw [key_fail_iter_tsum_eq xiphos1024Params alg secretDist genMat genEncSecret eSec eMsg hfail j]
    exact kopis1024_pke_decrypt_fail_prob_le_of_tail_le ν
      (fun ω => genMat (ω.2.1 j)) (fun ω => eSec ω.1) (fun ω => genEncSecret ω.2.2) 0 (hTail0 j)
  · have h10 : ((10 ^ 6 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 20 := by
      exact_mod_cast (by norm_num : 10 ^ 6 ≤ 2 ^ 20)
    calc ((10 ^ 6 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹
        ≤ (2 : ℝ≥0∞) ^ 20 * ((2 : ℝ≥0∞) ^ 165)⁻¹ := by gcongr
      _ = ((2 : ℝ≥0∞) ^ 145)⁻¹ := by
          rw [show (2 : ℝ≥0∞) ^ 165 = (2 : ℝ≥0∞) ^ 20 * (2 : ℝ≥0∞) ^ 145 by rw [← pow_add],
            ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.pow_ne_top (by norm_num))),
            ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)),
            one_mul]

/-- **Kopis-768 `UnifiedROM.hDFR` bridge (`M = 10⁶`, `≤ 2⁻¹¹⁶`).**
Corollary of `kopis768_unifiedRom_hDFR_of_tail_le` from per-key `KopisDfrIndependenceAssumption`
(one-sided marginal tail domination with zero additive XOF slack) at `m = 0`, plus explicit `hfail`
(not discharged for arbitrary `XiphosAlg`). Does not yield `2⁻¹³⁶` because `⨆ j` sits inside
`𝔼_{s, rho}`. -/
theorem kopis768_unifiedRom_hDFR_of_independence {T : XiphosTypes} [Fintype T.SecretVec]
    (alg : XiphosAlg T) (secretDist : PMF T.SecretVec) (diversifiers : Fin (10 ^ 6) → T.Div)
    (genMat : T.Seed → MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (hfail : ∀ s matSeed msg r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hInd0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisDfrIndependenceAssumption xiphos768Params
          (prodPMF secretDist (prodPMF (uniform (Fin (10 ^ 6) → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 j))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0) :
    ∑' s : T.SecretVec, secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, uniform (Fin (10 ^ 6) → T.Seed) rho *
        pkeMaxKeyDfr alg s (fun j => (diversifiers j, alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 116)⁻¹ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  kopis768_unifiedRom_hDFR_of_tail_le alg secretDist diversifiers genMat genEncSecret eSec eMsg
    hfail fun j => kopis768_coeffTailBound_of_independence _ _ _ _ 0 (hInd0 j)

/-- **Kopis-1024 `UnifiedROM.hDFR` bridge (`M = 10⁶`, `≤ 2⁻¹⁴⁵`).**
Corollary of `kopis1024_unifiedRom_hDFR_of_tail_le` from per-key `KopisDfrIndependenceAssumption`
(one-sided marginal tail domination with zero additive XOF slack) at `m = 0`, plus explicit `hfail`
(not discharged for arbitrary `XiphosAlg`). Does not yield `2⁻¹⁶⁵` because `⨆ j` sits inside
`𝔼_{s, rho}`. -/
theorem kopis1024_unifiedRom_hDFR_of_independence {T : XiphosTypes} [Fintype T.SecretVec]
    (alg : XiphosAlg T) (secretDist : PMF T.SecretVec) (diversifiers : Fin (10 ^ 6) → T.Div)
    (genMat : T.Seed → MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (genEncSecret : T.FoRand → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (hfail : ∀ s matSeed msg r,
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (genMat matSeed) (eSec s))
          (eMsg msg) (genEncSecret r)) ≠ eMsg msg)
    (hInd0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisDfrIndependenceAssumption xiphos1024Params
          (prodPMF secretDist (prodPMF (uniform (Fin (10 ^ 6) → T.Seed)) (uniform T.FoRand)))
          (fun ω => genMat (ω.2.1 j))
          (fun ω => eSec ω.1)
          (fun ω => genEncSecret ω.2.2)
          0) :
    ∑' s : T.SecretVec, secretDist s *
      ∑' rho : Fin (10 ^ 6) → T.Seed, uniform (Fin (10 ^ 6) → T.Seed) rho *
        pkeMaxKeyDfr alg s (fun j => (diversifiers j, alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 145)⁻¹ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  kopis1024_unifiedRom_hDFR_of_tail_le alg secretDist diversifiers genMat genEncSecret eSec eMsg
    hfail fun j => kopis1024_coeffTailBound_of_independence _ _ _ _ 0 (hInd0 j)

/-! ## Classical-ROM and QROM (`implicitHqGoodCoinsPerBitBound`) arithmetic at proved exponents -/

/-- **Kopis-768 classical-ROM arithmetic** at the proved single-key (`2⁻¹³⁶`) and `M = 10⁶`
`pkeMaxKeyDfr` (`2⁻¹¹⁶`) exponents, using `Xiphos.Security.unifiedRomTailNum`. -/
theorem kopis768_dfr_bridge_rom_arith :
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 82)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 66)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 116)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 62)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 116)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 46)⁻¹) :=
  ⟨unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

/-- **Kopis-1024 classical-ROM arithmetic** at the proved single-key (`2⁻¹⁶⁵`) and `M = 10⁶`
`pkeMaxKeyDfr` (`2⁻¹⁴⁵`) exponents, using `Xiphos.Security.unifiedRomTailNum`. -/
theorem kopis1024_dfr_bridge_rom_arith :
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 111)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 95)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 145)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 91)⁻¹) ∧
    (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 145)⁻¹ +
        (Xiphos.Security.unifiedRomTailNum (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
      ((2 : ℝ≥0∞) ^ 75)⁻¹) :=
  ⟨unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num),
   unified_rom_plus_dfr_le (by norm_num) (by norm_num)⟩

/-- **Kopis-768 QROM `goodCoins` DFR-term arithmetic** (`48 · M · (q_FO + q_ss)² · εDfr` from
`implicitHqGoodCoinsPerBitBound`, at `q_FO = q_ss = q` and `M = 10⁶`).
Shows `εDfr = 2⁻¹¹⁶` (`pkeMaxKeyDfr` bound) is `< 2⁻²⁴` at `q = 2³²`, `< 2⁻⁸` at `q = 2⁴⁰`, `< 1` at
`q = 2⁴⁴`, and `> 1` at `q = 2⁴⁸`; hypothetical `εDfr = 2⁻¹³⁶` is `< 2⁻¹²` at `q = 2⁴⁸` and
`> 1` at `q = 2⁶⁴`. -/
theorem kopis768_dfr_bridge_qrom_goodCoins_arith :
    (48 * (10 ^ 6 : ℝ) * (2 ^ 32 + 2 ^ 32 : ℝ) ^ 2 * (2 ^ 116 : ℝ)⁻¹ ≤ (2 ^ 24 : ℝ)⁻¹) ∧
    (48 * (10 ^ 6 : ℝ) * (2 ^ 40 + 2 ^ 40 : ℝ) ^ 2 * (2 ^ 116 : ℝ)⁻¹ ≤ (2 ^ 8 : ℝ)⁻¹) ∧
    (48 * (10 ^ 6 : ℝ) * (2 ^ 44 + 2 ^ 44 : ℝ) ^ 2 * (2 ^ 116 : ℝ)⁻¹ < 1) ∧
    (1 < 48 * (10 ^ 6 : ℝ) * (2 ^ 48 + 2 ^ 48 : ℝ) ^ 2 * (2 ^ 116 : ℝ)⁻¹) ∧
    (48 * (10 ^ 6 : ℝ) * (2 ^ 48 + 2 ^ 48 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹ ≤ (2 ^ 12 : ℝ)⁻¹) ∧
    (1 < 48 * (10 ^ 6 : ℝ) * (2 ^ 64 + 2 ^ 64 : ℝ) ^ 2 * (2 ^ 136 : ℝ)⁻¹) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Kopis-1024 QROM `goodCoins` DFR-term arithmetic** (`48 · M · (q_FO + q_ss)² · εDfr` from
`implicitHqGoodCoinsPerBitBound`, at `q_FO = q_ss = q` and `M = 10⁶`).
Shows `εDfr = 2⁻¹⁴⁵` (`pkeMaxKeyDfr` bound) is `< 2⁻²¹` at `q = 2⁴⁸`, `< 2⁻¹` at `q = 2⁵⁸`, and
`> 1` at `q = 2⁶⁴`; hypothetical `εDfr = 2⁻¹⁶⁵` is `< 2⁻⁴¹` at `q = 2⁴⁸` and `< 2⁻⁹` at `q = 2⁶⁴`. -/
theorem kopis1024_dfr_bridge_qrom_goodCoins_arith :
    (48 * (10 ^ 6 : ℝ) * (2 ^ 48 + 2 ^ 48 : ℝ) ^ 2 * (2 ^ 145 : ℝ)⁻¹ ≤ (2 ^ 21 : ℝ)⁻¹) ∧
    (48 * (10 ^ 6 : ℝ) * (2 ^ 58 + 2 ^ 58 : ℝ) ^ 2 * (2 ^ 145 : ℝ)⁻¹ ≤ (2 ^ 1 : ℝ)⁻¹) ∧
    (1 < 48 * (10 ^ 6 : ℝ) * (2 ^ 64 + 2 ^ 64 : ℝ) ^ 2 * (2 ^ 145 : ℝ)⁻¹) ∧
    (48 * (10 ^ 6 : ℝ) * (2 ^ 48 + 2 ^ 48 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 41 : ℝ)⁻¹) ∧
    (48 * (10 ^ 6 : ℝ) * (2 ^ 64 + 2 ^ 64 : ℝ) ^ 2 * (2 ^ 165 : ℝ)⁻¹ ≤ (2 ^ 9 : ℝ)⁻¹) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Xiphos.Kopis
