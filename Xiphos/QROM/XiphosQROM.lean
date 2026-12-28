module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Xiphos.Security.MLWR
public import Xiphos.Security.Unlinkability

@[expose] public section

/-!
# `ℝ≥0∞` to `ℝ` Probability-Bridge Helpers for QROM Reductions

Thin real-valued bridges from `PMF Bool` advantages (`mlwrAdvantage`, `aeadIndCpaAdvantage`, and
`diversified_pk_unlinkability_prob_le`) to `ℝ`, shared by `InteractiveQROM` and `LiveCapstone`.

The orphaned Wave 2 free-real chain (`QromGame01Data`, `QromGame23Data`, `QromGame34Data`,
`QromIndCcaU12Game`, `QromUnlinkabilityGame`, and their wrapper theorems) has been deleted; the
end-to-end live QROM proof lives in `Xiphos.QROM.LiveCapstone`.
-/

namespace Xiphos.QROM

open Xiphos.Security
open scoped ENNReal

/-- For any `μ : PMF Bool`, `μ b ≠ ⊤` because `μ b ≤ 1`. -/
theorem pmf_apply_ne_top (μ : PMF Bool) (b : Bool) : μ b ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ b)

/-- Every `pmfDist μ ν` is finite. -/
theorem pmfDist_ne_top (μ ν : PMF Bool) : pmfDist μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmfDist_le_one μ ν)

/-- Exact bridge: `|(μ true).toReal - (ν true).toReal| = (pmfDist μ ν).toReal`. -/
theorem pmfDist_toReal_eq_abs (μ ν : PMF Bool) :
    |(μ true).toReal - (ν true).toReal| = (pmfDist μ ν).toReal := by
  rcases le_total (μ true) (ν true) with hle | hle
  · have hmax : pmfDist μ ν = ν true - μ true := by
      unfold pmfDist; rw [tsub_eq_zero_of_le hle, max_eq_right zero_le]
    rw [hmax, ENNReal.toReal_sub_of_le hle (pmf_apply_ne_top ν true),
      abs_of_nonpos (sub_nonpos.mpr (ENNReal.toReal_mono (pmf_apply_ne_top ν true) hle))]
    ring
  · have hmax : pmfDist μ ν = μ true - ν true := by
      unfold pmfDist; rw [tsub_eq_zero_of_le hle, max_eq_left zero_le]
    rw [hmax, ENNReal.toReal_sub_of_le hle (pmf_apply_ne_top μ true),
      abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (pmf_apply_ne_top μ true) hle))]

/-- Real-valued Decision-MLWR distinguishing bound from `Xiphos.Security.mlwrAdvantage`. -/
theorem mlwr_real_sub_uniform_toReal_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) (D : MLWRDistinguisher Matrix Sample M) :
    |(((mlwrRealDist cfg M).bind D.run) true).toReal -
      (((mlwrUniformDist Matrix Sample M).bind D.run) true).toReal| ≤
      (mlwrAdvantage cfg M D).toReal := by
  rw [pmfDist_toReal_eq_abs]; rfl

/-- Real-valued AEAD IND-CPA distinguishing bound from `Xiphos.Security.aeadIndCpaAdvantage`. -/
theorem aead_false_sub_true_toReal_le {Key State Plaintext Ciphertext : Type*}
    [Fintype Key] [Nonempty Key] (scheme : AeadScheme Key Plaintext Ciphertext)
    (A : AeadIndCpaAdversary State Plaintext Ciphertext) :
    |((aeadIndCpaGame scheme A false) true).toReal -
      ((aeadIndCpaGame scheme A true) true).toReal| ≤
      (aeadIndCpaAdvantage scheme A).toReal := by
  rw [pmfDist_toReal_eq_abs]; rfl

/-- Real-valued `M`-key unlinkability bound from `diversified_pk_unlinkability_prob_le`. -/
theorem unlinkGuessGame_toReal_le {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ) (A : UnlinkabilityAdversary Matrix Sample M) :
    ((unlinkGuessGame cfg M A) true).toReal ≤
      (1 / 2 : ℝ) +
        (mlwrAdvantage cfg (M + 1) (unlinkDist0 cfg M A)).toReal +
        (mlwrAdvantage cfg (M + 1) (unlinkDist1 Matrix Sample M A)).toReal := by
  have h1 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have h2 := pmfDist_ne_top ((mlwrRealDist cfg (M + 1)).bind (unlinkDist0 cfg M A).run)
    ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist0 cfg M A).run)
  have h3 := pmfDist_ne_top ((mlwrRealDist cfg (M + 1)).bind (unlinkDist1 Matrix Sample M A).run)
    ((mlwrUniformDist Matrix Sample (M + 1)).bind (unlinkDist1 Matrix Sample M A).run)
  have hmono := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩)
    (diversified_pk_unlinkability_prob_le cfg M A)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) h3, ENNReal.toReal_add h1 h2] at hmono
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by rw [ENNReal.toReal_inv]; norm_num
  rwa [hhalf] at hmono

end Xiphos.QROM
