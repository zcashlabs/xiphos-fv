module

public import Xiphos.QROM.Oracle
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# One-Way to Hiding (O2H) lemmas in the QROM

Standard O2H (Unruh, ePrint 2013/606, Thm 3), semi-classical O2H (Ambainis–Hamburg–Unruh,
ePrint 2018/904, Thm 3), and quantum hidden-fiber / hidden-point / hidden-prefix bounds.
-/

namespace Xiphos.QROM

private theorem sum_le_sqrt_card_mul_sum_sq {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a) :
    ∑ a : α, f a ≤ Real.sqrt ((Fintype.card α : ℝ) * ∑ a : α, f a ^ 2) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
  rw [Finset.card_univ] at hcs
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun a _ => hf a)]
  exact Real.sqrt_le_sqrt hcs

private theorem val_le_sum_of_step {q : ℕ} (f : Fin (q + 1) → ℝ) (g : Fin q → ℝ)
    (h0 : f 0 ≤ 0) (hstep : ∀ k : Fin q, f k.succ ≤ f k.castSucc + g k) :
    f (Fin.last q) ≤ ∑ k : Fin q, g k := by
  have aux : ∀ n (hn : n ≤ q),
      f ⟨n, Nat.lt_succ_of_le hn⟩ ≤ ∑ k : Fin n, g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ := by
    intro n; induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn; rw [Fin.sum_univ_castSucc]
      exact (hstep ⟨n, hn⟩).trans (add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl)
  exact aux q le_rfl

private theorem val_eq_sum_of_step {q : ℕ} (f : Fin (q + 1) → ℝ) (g : Fin q → ℝ)
    (h0 : f 0 = 0) (hstep : ∀ k : Fin q, f k.succ = f k.castSucc + g k) :
    f (Fin.last q) = ∑ k : Fin q, g k := by
  refine le_antisymm (val_le_sum_of_step f g h0.le fun k => (hstep k).le) ?_
  have h := val_le_sum_of_step (fun k => -f k) (fun k => -g k) (by simp [h0])
    fun k => by linarith [hstep k]
  rw [Finset.sum_neg_distrib] at h; linarith

private theorem sqrt_two_pow_256 : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) := by
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 ^ 128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-! ## Hybrid-step telescope and Standard O2H -/

section Core

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {q : ℕ}
  (A : QAlg X Y Z q)

/-- **Hybrid-step telescope inequality.** If unitary oracles `O_G`, `O_H` agree outside `S`, the
output states differ in norm by at most `2 * ∑ k, ‖queryProj S ψ_k‖`. -/
theorem qalgWith_diff_norm_le_sum_queryProj
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤
      2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖ := by
  rw [Finset.mul_sum]
  refine val_le_sum_of_step
    (fun k => ‖stateBeforeQueryWith A O_G k - stateBeforeQueryWith A O_H k‖)
    (fun k => 2 * ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖) (by simp) fun k => ?_
  set ψG := stateBeforeQueryWith A O_G k.castSucc
  set ψH := stateBeforeQueryWith A O_H k.castSucc
  rw [stateBeforeQueryWith_succ, stateBeforeQueryWith_succ, (A.step_unitary k.succ).dist_eq,
    show O_G ψG - O_H ψH = (O_G ψG - O_G ψH) + (O_G ψH - O_H ψH) by abel]
  calc ‖(O_G ψG - O_G ψH) + (O_G ψH - O_H ψH)‖
      ≤ ‖O_G ψG - O_G ψH‖ + ‖O_G ψH - O_H ψH‖ := norm_add_le _ _
    _ ≤ ‖ψG - ψH‖ + 2 * ‖queryProj S ψH‖ := by
        rw [hG.dist_eq]; linarith [norm_oracle_sub_le_of_agrees_outside hG hH hagree ψH]

/-- Hybrid-step telescope inequality for `xorOracle`. -/
theorem qalg_diff_norm_le_sum_queryProj [AddCommGroup Y] {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)] (hagree : ∀ x, x ∉ S → G x = H x) :
    ‖runQAlg A G - runQAlg A H‖ ≤
      2 * ∑ k : Fin q, ‖queryProj S (stateBeforeQuery A H k.castSucc)‖ :=
  qalgWith_diff_norm_le_sum_queryProj A (xorOracle_isUnitary G) (xorOracle_isUnitary H)
    (xorOracle_agrees_outside hagree)

/-- Total squared query weight on `S` across all `q` queries of `A` against oracle `O`. -/
noncomputable def sumFindProbWith (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  ∑ k : Fin q, ‖queryProj S (stateBeforeQueryWith A O k.castSucc)‖ ^ 2

/-- Total squared query weight on `S` against `xorOracle H`. -/
noncomputable def sumFindProb [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  sumFindProbWith A (xorOracle H) S

/-- Average per-query finding probability `sumFindProb A H S / q`. -/
noncomputable def avgFindProb [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  sumFindProb A H S / (q : ℝ)

/-- `sumFindProbWith` is nonnegative. -/
theorem sumFindProbWith_nonneg (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : 0 ≤ sumFindProbWith A O S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `sumFindProb` is nonnegative. -/
theorem sumFindProb_nonneg [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)] :
    0 ≤ sumFindProb A H S := sumFindProbWith_nonneg A (xorOracle H) S

/-- **Standard O2H norm bound (general unitary oracles).** -/
theorem o2h_with_norm_le {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤ 2 * Real.sqrt ((q : ℝ) * sumFindProbWith A O_H S) := by
  have hcs := sum_le_sqrt_card_mul_sum_sq
    (fun k : Fin q => ‖queryProj S (stateBeforeQueryWith A O_H k.castSucc)‖) fun _ => norm_nonneg _
  rw [Fintype.card_fin] at hcs
  exact (qalgWith_diff_norm_le_sum_queryProj A hG hH hagree).trans
    (mul_le_mul_of_nonneg_left hcs (by norm_num))

/-- **Standard One-Way to Hiding (general unitary oracles).** -/
theorem o2h_with_dist_prob_le {O_G O_H P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hG : IsUnitary O_G) (hH : IsUnitary O_H) (hP : IsProj P)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    |measProb P (runQAlgWith A O_G) - measProb P (runQAlgWith A O_H)| ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProbWith A O_H S) :=
  (abs_measProb_sub_le_of_norm_eq hP (by rw [norm_runQAlgWith A hG, norm_runQAlgWith A hH])
    (by rw [norm_runQAlgWith A hG])).trans (o2h_with_norm_le A hG hH hagree)

/-- **Standard One-Way to Hiding (`xorOracle`).** -/
theorem o2h_dist_prob_le [AddCommGroup Y] {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)} {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProb A H S) :=
  o2h_with_dist_prob_le A (xorOracle_isUnitary G) (xorOracle_isUnitary H) hP
    (xorOracle_agrees_outside hagree)

/-- **Standard One-Way to Hiding in average-extraction form.** -/
theorem o2h_avg_dist_prob_le [AddCommGroup Y] {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)} {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤
      2 * (q : ℝ) * Real.sqrt (avgFindProb A H S) := by
  have hbase := o2h_dist_prob_le A hP hagree
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hbase
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [show (q : ℝ) * sumFindProb A H S = (q : ℝ) ^ 2 * avgFindProb A H S by
      unfold avgFindProb; field_simp [ne_of_gt hq_pos],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le] at hbase
    linarith

/-! ## Semi-Classical O2H (AHU19 Theorem 3) -/

/-- State of `A` after `k` calls to the punctured oracle `O ∘ (I - queryProj S)`. -/
def puncturedStateBeforeQueryWith (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] (k : Fin (q + 1)) : QState (X × Y × Z) :=
  stateBeforeQueryWith A (O.comp (queryProjCompl S)) k

/-- Final unnormalized state of `A` after `q` calls to `O ∘ (I - queryProj S)`. -/
def runPuncturedWith (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : QState (X × Y × Z) :=
  runQAlgWith A (O.comp (queryProjCompl S))

/-- Semi-classical finding probability `1 - ‖runPuncturedWith A O S‖ ^ 2`. -/
noncomputable def puncturedFindProbWith (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : ℝ := 1 - ‖runPuncturedWith A O S‖ ^ 2

/-- State of `A` after `k` punctured queries against `xorOracle H`. -/
def puncturedStateBeforeQuery [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)]
    (k : Fin (q + 1)) : QState (X × Y × Z) :=
  puncturedStateBeforeQueryWith A (xorOracle H) S k

/-- Final punctured state against `xorOracle H`. -/
def runPunctured [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)] :
    QState (X × Y × Z) := runPuncturedWith A (xorOracle H) S

/-- Semi-classical finding probability for `xorOracle H`. -/
noncomputable def puncturedFindProb [AddCommGroup Y] (H : X → Y) (S : Set X)
    [DecidablePred (· ∈ S)] : ℝ := puncturedFindProbWith A (xorOracle H) S

/-- **Telescoping Pythagoras for the semi-classical oracle.** -/
theorem puncturedFindProbWith_eq_sum {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) :
    puncturedFindProbWith A O S =
      ∑ k : Fin q, ‖queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2 := by
  refine val_eq_sum_of_step (fun k => 1 - ‖puncturedStateBeforeQueryWith A O S k‖ ^ 2)
    (fun k => ‖queryProj S (puncturedStateBeforeQueryWith A O S k.castSucc)‖ ^ 2)
    (by simp [puncturedStateBeforeQueryWith, (A.step_unitary 0).norm_eq, A.initState_norm]) fun k => ?_
  set ψ := puncturedStateBeforeQueryWith A O S k.castSucc
  have hstep_norm : ‖puncturedStateBeforeQueryWith A O S k.succ‖ ^ 2 = ‖ψ - queryProj S ψ‖ ^ 2 := by
    simp only [puncturedStateBeforeQueryWith, stateBeforeQueryWith_succ, LinearMap.comp_apply,
      (A.step_unitary k.succ).norm_sq_eq, hO.norm_sq_eq]; rfl
  linarith [hstep_norm, (queryProj_isProj (Y := Y) (Z := Z) S).pythagoras ψ]

/-- Telescoping Pythagoras for `puncturedFindProb`. -/
theorem puncturedFindProb_eq_sum [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)] :
    puncturedFindProb A H S =
      ∑ k : Fin q, ‖queryProj S (puncturedStateBeforeQuery A H S k.castSucc)‖ ^ 2 :=
  puncturedFindProbWith_eq_sum A (xorOracle_isUnitary H)

/-- `puncturedFindProbWith` is nonnegative. -/
theorem puncturedFindProbWith_nonneg {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) : 0 ≤ puncturedFindProbWith A O S := by
  rw [puncturedFindProbWith_eq_sum A hO]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `puncturedFindProbWith` is at most `1`. -/
theorem puncturedFindProbWith_le_one (O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (S : Set X) [DecidablePred (· ∈ S)] : puncturedFindProbWith A O S ≤ 1 := by
  unfold puncturedFindProbWith; linarith [sq_nonneg ‖runPuncturedWith A O S‖]

/-- `runPuncturedWith A O S` is sub-normalized (`‖·‖ ≤ 1`). -/
theorem norm_runPuncturedWith_le_one {O : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hO : IsUnitary O) : ‖runPuncturedWith A O S‖ ≤ 1 := by
  have := puncturedFindProbWith_nonneg A (S := S) hO
  unfold puncturedFindProbWith at this; nlinarith [norm_nonneg (runPuncturedWith A O S)]

/-- `runPunctured A H S` is sub-normalized (`‖·‖ ≤ 1`). -/
theorem norm_runPunctured_le_one [AddCommGroup Y] (H : X → Y) (S : Set X) [DecidablePred (· ∈ S)] :
    ‖runPunctured A H S‖ ≤ 1 := norm_runPuncturedWith_le_one A (xorOracle_isUnitary H)

/-- One-sided punctured distance bound (general unitary oracles). -/
theorem semiclassical_o2h_with_punctured_norm_le
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runPuncturedWith A O_H S‖ ≤
      Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := by
  have htel : ‖runQAlgWith A O_G - runPuncturedWith A O_H S‖ ≤
      ∑ k : Fin q, ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖ :=
    val_le_sum_of_step
      (fun k => ‖stateBeforeQueryWith A O_G k - puncturedStateBeforeQueryWith A O_H S k‖)
      (fun k => ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖)
      (by simp [puncturedStateBeforeQueryWith]) fun k => by
        set ψG := stateBeforeQueryWith A O_G k.castSucc
        set ψP := puncturedStateBeforeQueryWith A O_H S k.castSucc
        simp only [puncturedStateBeforeQueryWith, stateBeforeQueryWith_succ, LinearMap.comp_apply,
          (A.step_unitary k.succ).dist_eq, ← hagree, hG.dist_eq]
        rw [show stateBeforeQueryWith A O_G k.castSucc -
            queryProjCompl S (stateBeforeQueryWith A (O_H.comp (queryProjCompl S)) k.castSucc) =
            (ψG - ψP) + queryProj S ψP by
          simp only [ψG, ψP, puncturedStateBeforeQueryWith, queryProjCompl,
            LinearMap.sub_apply, LinearMap.id_apply]; abel]
        exact norm_add_le _ _
  have hcs := sum_le_sqrt_card_mul_sum_sq
    (fun k : Fin q => ‖queryProj S (puncturedStateBeforeQueryWith A O_H S k.castSucc)‖)
    fun _ => norm_nonneg _
  rw [Fintype.card_fin, ← puncturedFindProbWith_eq_sum A hH] at hcs
  exact htel.trans hcs

/-- **Semi-Classical O2H norm bound (AHU19 Theorem 3, general unitary oracles).** -/
theorem semiclassical_o2h_with_norm_le
    {O_G O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hG : IsUnitary O_G) (hH : IsUnitary O_H)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    ‖runQAlgWith A O_G - runQAlgWith A O_H‖ ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) := by
  have h1 := semiclassical_o2h_with_punctured_norm_le A hG hH hagree
  have h2 := semiclassical_o2h_with_punctured_norm_le A (S := S) hH hH fun _ => rfl
  rw [show runQAlgWith A O_G - runQAlgWith A O_H =
      (runQAlgWith A O_G - runPuncturedWith A O_H S) -
      (runQAlgWith A O_H - runPuncturedWith A O_H S) by abel]
  linarith [norm_sub_le (runQAlgWith A O_G - runPuncturedWith A O_H S)
    (runQAlgWith A O_H - runPuncturedWith A O_H S)]

/-- One-sided punctured norm bound for `xorOracle`. -/
theorem semiclassical_o2h_punctured_norm_le [AddCommGroup Y] {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)] (hagree : ∀ x, x ∉ S → G x = H x) :
    ‖runQAlg A G - runPunctured A H S‖ ≤ Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  semiclassical_o2h_with_punctured_norm_le A (xorOracle_isUnitary G) (xorOracle_isUnitary H)
    (xorOracle_agrees_outside hagree)

/-- Semi-Classical O2H norm bound for `xorOracle`. -/
theorem semiclassical_o2h_norm_le [AddCommGroup Y] {G H : X → Y}
    {S : Set X} [DecidablePred (· ∈ S)] (hagree : ∀ x, x ∉ S → G x = H x) :
    ‖runQAlg A G - runQAlg A H‖ ≤ 2 * Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  semiclassical_o2h_with_norm_le A (xorOracle_isUnitary G) (xorOracle_isUnitary H)
    (xorOracle_agrees_outside hagree)

/-- **Semi-Classical O2H (AHU19 Theorem 3, general unitary oracles).** -/
theorem semiclassical_o2h_with_prob_le
    {O_G O_H P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hG : IsUnitary O_G) (hH : IsUnitary O_H) (hP : IsProj P)
    (hagree : ∀ φ, O_G (queryProjCompl S φ) = O_H (queryProjCompl S φ)) :
    |measProb P (runQAlgWith A O_G) - measProb P (runQAlgWith A O_H)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbWith A O_H S) :=
  (abs_measProb_sub_le_of_norm_eq hP (by rw [norm_runQAlgWith A hG, norm_runQAlgWith A hH])
    (by rw [norm_runQAlgWith A hG])).trans (semiclassical_o2h_with_norm_le A hG hH hagree)

/-- **Semi-Classical O2H (AHU19 Theorem 3, `xorOracle`).** -/
theorem semiclassical_o2h_prob_le [AddCommGroup Y] {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)} {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runQAlg A H)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  semiclassical_o2h_with_prob_le A (xorOracle_isUnitary G) (xorOracle_isUnitary H) hP
    (xorOracle_agrees_outside hagree)

/-- **Semi-Classical O2H against the punctured run (`xorOracle`).** -/
theorem semiclassical_o2h_punctured_prob_le [AddCommGroup Y] {G H : X → Y}
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)} {S : Set X} [DecidablePred (· ∈ S)]
    (hP : IsProj P) (hagree : ∀ x, x ∉ S → G x = H x) :
    |measProb P (runQAlg A G) - measProb P (runPunctured A H S)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProb A H S) :=
  (abs_measProb_sub_le hP (by rw [norm_runQAlg]) (norm_runPunctured_le_one A H S)).trans
    (mul_le_mul_of_nonneg_left (semiclassical_o2h_punctured_norm_le A hagree) (by norm_num))

/-! ## Quantum hidden-fiber and hidden-point bounds -/

/-- **Quantum hidden-fiber state-distance bound (general unitary oracles).** -/
theorem quantum_hidden_fiber_with_norm_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (extract : X → α) (O_G : α → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)))
    (O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    (hG : ∀ a, IsUnitary (O_G a)) (hH : IsUnitary O_H)
    (hagree : ∀ a φ, O_G a (queryProjCompl {x | extract x = a} φ) =
      O_H (queryProjCompl {x | extract x = a} φ)) :
    (∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖) / (Fintype.card α : ℝ) ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖ ≤
      2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ) := by
    calc ∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖
        ≤ ∑ a : α, 2 * ∑ k : Fin q,
            ‖queryProj {x | extract x = a} (stateBeforeQueryWith A O_H k.castSucc)‖ :=
          Finset.sum_le_sum fun a _ => qalgWith_diff_norm_le_sum_queryProj A (hG a) hH (hagree a)
      _ = 2 * ∑ k : Fin q, ∑ a : α,
            ‖queryProj {x | extract x = a} (stateBeforeQueryWith A O_H k.castSucc)‖ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * ∑ _k : Fin q, Real.sqrt (Fintype.card α : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by
            have hcs := sum_le_sqrt_card_mul_sum_sq
              (fun a : α => ‖queryProj {x | extract x = a} (stateBeforeQueryWith A O_H k.castSucc)‖)
              fun _ => norm_nonneg _
            rw [sum_norm_sq_queryProj_fiber extract, norm_stateBeforeQueryWith A hH] at hcs
            simpa using hcs) (by norm_num)
      _ = 2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ) := by simp [mul_assoc]
  calc _ ≤ (2 * (q : ℝ) * Real.sqrt (Fintype.card α : ℝ)) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hcard_pos.le
    _ = 2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
        have hsq := Real.sq_sqrt hcard_pos.le
        have hne := ne_of_gt (Real.sqrt_pos.mpr hcard_pos)
        field_simp [hne]; rw [hsq]

/-- **Quantum hidden-fiber search bound (general unitary oracles).** -/
theorem quantum_hidden_fiber_with_prob_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (extract : X → α) (O_G : α → (QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)))
    (O_H : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z))
    {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hG : ∀ a, IsUnitary (O_G a)) (hH : IsUnitary O_H) (hP : IsProj P)
    (hagree : ∀ a φ, O_G a (queryProjCompl {x | extract x = a} φ) =
      O_H (queryProjCompl {x | extract x = a} φ)) :
    |((∑ a : α, measProb P (runQAlgWith A (O_G a))) / (Fintype.card α : ℝ)) -
        measProb P (runQAlgWith A O_H)| ≤
      2 * (q : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [show ((∑ a : α, measProb P (runQAlgWith A (O_G a))) / (Fintype.card α : ℝ)) -
      measProb P (runQAlgWith A O_H) =
      (∑ a : α, (measProb P (runQAlgWith A (O_G a)) - measProb P (runQAlgWith A O_H))) /
        (Fintype.card α : ℝ) by
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcard_pos.ne'], abs_div, abs_of_pos hcard_pos]
  calc _ ≤ (∑ a : α, |measProb P (runQAlgWith A (O_G a)) - measProb P (runQAlgWith A O_H)|) /
          (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard_pos.le
    _ ≤ (∑ a : α, ‖runQAlgWith A (O_G a) - runQAlgWith A O_H‖) / (Fintype.card α : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ =>
          abs_measProb_sub_le_of_norm_eq hP
            (by rw [norm_runQAlgWith A (hG a), norm_runQAlgWith A hH])
            (by rw [norm_runQAlgWith A (hG a)])) hcard_pos.le
    _ ≤ _ := quantum_hidden_fiber_with_norm_le A extract O_G O_H hG hH hagree

/-- **Quantum hidden-point search bound (`xorOracle`).** -/
theorem quantum_hidden_point_prob_le [DecidableEq X] [Nonempty X] [AddCommGroup Y]
    (G : X → X → Y) (H : X → Y) {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hP : IsProj P) (hagree : ∀ x₀ x, x ≠ x₀ → G x₀ x = H x) :
    |((∑ x₀ : X, measProb P (runQAlg A (G x₀))) / (Fintype.card X : ℝ)) -
        measProb P (runQAlg A H)| ≤ 2 * (q : ℝ) / Real.sqrt (Fintype.card X : ℝ) :=
  quantum_hidden_fiber_with_prob_le A id (fun x₀ => xorOracle (G x₀)) (xorOracle H)
    (fun x₀ => xorOracle_isUnitary (G x₀)) (xorOracle_isUnitary H) hP
    fun x₀ => xorOracle_agrees_outside fun x hx => hagree x₀ x hx

/-- `quantum_hidden_point_prob_le` specialized to `|X| = 2 ^ 256` (`2 * q / 2 ^ 128`). -/
theorem quantum_hidden_point_256_prob_le [DecidableEq X] [AddCommGroup Y]
    (G : X → X → Y) (H : X → Y) {P : QState (X × Y × Z) →ₗ[ℂ] QState (X × Y × Z)}
    (hP : IsProj P) (hcard : Fintype.card X = 2 ^ 256)
    (hagree : ∀ x₀ x, x ≠ x₀ → G x₀ x = H x) :
    |((∑ x₀ : X, measProb P (runQAlg A (G x₀))) / (Fintype.card X : ℝ)) -
        measProb P (runQAlg A H)| ≤ 2 * (q : ℝ) / (2 ^ 128 : ℝ) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  have h := quantum_hidden_point_prob_le A G H hP hagree
  rw [hcard, sqrt_two_pow_256] at h; simpa [hcard] using h

end Core

/-! ## `BitVec` specializations and hidden-prefix bounds -/

section BitVecSpec

variable {X Z : Type*} {m q : ℕ} [Fintype X] [Fintype (BitVec m)] [Fintype Z]
  (A : QAlg X (BitVec m) Z q)

/-- Total squared query weight on `S` against `bitVecXorOracle H`. -/
noncomputable def sumFindProbBitVec (H : X → BitVec m) (S : Set X) [DecidablePred (· ∈ S)] : ℝ :=
  sumFindProbWith A (bitVecXorOracle H) S

/-- Standard One-Way to Hiding specialized to `bitVecXorOracle`. -/
theorem o2h_bitVec_dist_prob_le {G H : X → BitVec m}
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hP : IsProj P) (hagree : ∀ x, x ∉ S → G x = H x) :
    |measProb P (runQAlgBitVec A G) - measProb P (runQAlgBitVec A H)| ≤
      2 * Real.sqrt ((q : ℝ) * sumFindProbBitVec A H S) :=
  o2h_with_dist_prob_le A (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H) hP
    (bitVecXorOracle_agrees_outside hagree)

/-- State of `A` after `k` punctured queries against `bitVecXorOracle H`. -/
def puncturedStateBeforeQueryBitVec (H : X → BitVec m) (S : Set X) [DecidablePred (· ∈ S)]
    (k : Fin (q + 1)) : QState (X × BitVec m × Z) :=
  puncturedStateBeforeQueryWith A (bitVecXorOracle H) S k

/-- Final punctured state against `bitVecXorOracle H`. -/
def runPuncturedBitVec (H : X → BitVec m) (S : Set X) [DecidablePred (· ∈ S)] :
    QState (X × BitVec m × Z) := runPuncturedWith A (bitVecXorOracle H) S

/-- Semi-classical finding probability for `bitVecXorOracle H`. -/
noncomputable def puncturedFindProbBitVec (H : X → BitVec m) (S : Set X)
    [DecidablePred (· ∈ S)] : ℝ := puncturedFindProbWith A (bitVecXorOracle H) S

/-- Semi-Classical O2H (AHU19 Theorem 3) specialized to `bitVecXorOracle`. -/
theorem semiclassical_o2h_bitVec_prob_le {G H : X → BitVec m}
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)}
    {S : Set X} [DecidablePred (· ∈ S)] (hP : IsProj P) (hagree : ∀ x, x ∉ S → G x = H x) :
    |measProb P (runQAlgBitVec A G) - measProb P (runQAlgBitVec A H)| ≤
      2 * Real.sqrt ((q : ℝ) * puncturedFindProbBitVec A H S) :=
  semiclassical_o2h_with_prob_le A (bitVecXorOracle_isUnitary G) (bitVecXorOracle_isUnitary H) hP
    (bitVecXorOracle_agrees_outside hagree)

/-- Quantum hidden-point search bound specialized to `bitVecXorOracle`. -/
theorem quantum_hidden_point_bitVec_prob_le [DecidableEq X] [Nonempty X]
    (G : X → X → BitVec m) (H : X → BitVec m)
    {P : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)}
    (hP : IsProj P) (hagree : ∀ x₀ x, x ≠ x₀ → G x₀ x = H x) :
    |((∑ x₀ : X, measProb P (runQAlgBitVec A (G x₀))) / (Fintype.card X : ℝ)) -
        measProb P (runQAlgBitVec A H)| ≤ 2 * (q : ℝ) / Real.sqrt (Fintype.card X : ℝ) :=
  quantum_hidden_fiber_with_prob_le A id (fun x₀ => bitVecXorOracle (G x₀)) (bitVecXorOracle H)
    (fun x₀ => bitVecXorOracle_isUnitary (G x₀)) (bitVecXorOracle_isUnitary H) hP
    fun x₀ => bitVecXorOracle_agrees_outside fun x hx => hagree x₀ x hx

end BitVecSpec

section HiddenPrefix

variable {Seed Aux Y Z : Type*} [Fintype Seed] [Fintype Aux] [Fintype Y] [Fintype Z]
  [DecidableEq Seed] {q : ℕ} (A : QAlg (Seed × Aux) Y Z q)

/-- **Quantum hidden-prefix search bound (`xorOracle`).** Bounds QROM Hop 0→1 for
`H_div(mat_seed || d)` and `H_fb(z || cth)`. -/
theorem quantum_hidden_prefix_prob_le [Nonempty Seed] [AddCommGroup Y]
    (G : Seed → Seed × Aux → Y) (H : Seed × Aux → Y)
    {P : QState ((Seed × Aux) × Y × Z) →ₗ[ℂ] QState ((Seed × Aux) × Y × Z)}
    (hP : IsProj P) (hagree : ∀ seed p, p.1 ≠ seed → G seed p = H p) :
    |((∑ seed : Seed, measProb P (runQAlg A (G seed))) / (Fintype.card Seed : ℝ)) -
        measProb P (runQAlg A H)| ≤ 2 * (q : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  quantum_hidden_fiber_with_prob_le A Prod.fst (fun s => xorOracle (G s)) (xorOracle H)
    (fun s => xorOracle_isUnitary (G s)) (xorOracle_isUnitary H) hP
    fun s => xorOracle_agrees_outside fun p hp => hagree s p hp

/-- `quantum_hidden_prefix_prob_le` specialized to `|Seed| = 2 ^ 256` (`2 * q / 2 ^ 128`). -/
theorem quantum_hidden_prefix_256_prob_le [AddCommGroup Y]
    (G : Seed → Seed × Aux → Y) (H : Seed × Aux → Y)
    {P : QState ((Seed × Aux) × Y × Z) →ₗ[ℂ] QState ((Seed × Aux) × Y × Z)}
    (hP : IsProj P) (hcard : Fintype.card Seed = 2 ^ 256)
    (hagree : ∀ seed p, p.1 ≠ seed → G seed p = H p) :
    |((∑ seed : Seed, measProb P (runQAlg A (G seed))) / (Fintype.card Seed : ℝ)) -
        measProb P (runQAlg A H)| ≤ 2 * (q : ℝ) / (2 ^ 128 : ℝ) := by
  have : Nonempty Seed := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  have h := quantum_hidden_prefix_prob_le A G H hP hagree
  rw [hcard, sqrt_two_pow_256] at h; simpa [hcard] using h

end HiddenPrefix

/-- Quantum hidden-prefix search bound specialized to `bitVecXorOracle`. -/
theorem quantum_hidden_prefix_bitVec_prob_le {Seed Aux Z : Type*} {m q : ℕ}
    [Fintype Seed] [Fintype Aux] [Fintype (BitVec m)] [Fintype Z]
    [DecidableEq Seed] [Nonempty Seed]
    (A : QAlg (Seed × Aux) (BitVec m) Z q) (G : Seed → Seed × Aux → BitVec m)
    (H : Seed × Aux → BitVec m)
    {P : QState ((Seed × Aux) × BitVec m × Z) →ₗ[ℂ] QState ((Seed × Aux) × BitVec m × Z)}
    (hP : IsProj P) (hagree : ∀ seed p, p.1 ≠ seed → G seed p = H p) :
    |((∑ seed : Seed, measProb P (runQAlgBitVec A (G seed))) / (Fintype.card Seed : ℝ)) -
        measProb P (runQAlgBitVec A H)| ≤ 2 * (q : ℝ) / Real.sqrt (Fintype.card Seed : ℝ) :=
  quantum_hidden_fiber_with_prob_le A Prod.fst (fun s => bitVecXorOracle (G s)) (bitVecXorOracle H)
    (fun s => bitVecXorOracle_isUnitary (G s)) (bitVecXorOracle_isUnitary H) hP
    fun s => bitVecXorOracle_agrees_outside fun p hp => hagree s p hp

end Xiphos.QROM