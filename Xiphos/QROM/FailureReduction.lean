module

public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.CompressedOracle
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear Failure Reduction, One-Check `M-FFP-NG` Game, and Interleaved DB-Hit Bounds

Abstract QROM decryption-failure reduction following the one-check multi-key framework of
(Hövelmanns–Hülsing–Majenz, <a href="https://eprint.iacr.org/2022/365">Failing gracefully</a>,
Fig. 15 and Thm. 10) and Zhandry's compressed-oracle framework
(Zhandry, <a href="https://eprint.iacr.org/2018/276">How to Record Quantum Queries, and
Applications to Quantum Indifferentiability</a>).

* **Linear recorded-sector hybrid**: `linear_recorded_round_diff_le`, `RecordedHybridChain`, and
  `hybrid_{step,telescope_nat,telescope_recorded}_prob_le` bound the hybrid gap linearly by
  `∑ i, ‖F_i ψ_i‖ ^ 2` with no square-root loss via `IsProj.pythagoras`.
* **One-check `M-FFP-NG` game**: secret-free `MFfpNgAdv` (no `SecData` parameter), `MFfpNgGame`,
  and `ffp_stop_adv_corr_eq` / `{ffp_corr,sum_ffp}_le_{dist_adv,ng}_add_ind`.
* **Interleaved compressed-oracle hits**: `ctrlDBOp`, `diagDBOp`, `InterleavedStep`, and
  `dbRel_hit_interleaved{,_min,_density}_prob_le`.
* **Key-independent failure tail**: `ind_dbRel_hit_tail{,_dual}_prob_le`,
  `ind_dbRel_split_per_input_tail_prob_le`, `ind_mFfpNg_tail_prob_le`, and
  `recorded_hybrid_le_mFfpNg_tail`.

Every theorem is proved from first principles on top of `Hilbert` and `CompressedOracle`.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Finite probability distributions and operator helpers -/

/-- A discrete probability distribution on a finite type `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- Probability mass assigned to each outcome. -/
  w : α → ℝ
  /-- Every outcome weight is nonnegative. -/
  w_nonneg : ∀ a, 0 ≤ w a
  /-- All outcome weights sum to `1`. -/
  sum_w_eq_one : ∑ a : α, w a = 1

namespace FinDist

variable {α : Type*} [Fintype α]

/-- Uniform probability distribution on a nonempty finite type `α`. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  w _ := (Fintype.card α : ℝ)⁻¹
  w_nonneg _ := by positivity
  sum_w_eq_one := by
    have : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    simp [Finset.sum_const]

/-- Expectation `∑ a, μ.w a * f a` of a real-valued function under `μ`. -/
def expect (μ : FinDist α) (f : α → ℝ) : ℝ := ∑ a : α, μ.w a * f a

/-- Probability `∑ a, if E a then μ.w a else 0` of a decidable event `E` under `μ`. -/
def prob (μ : FinDist α) (E : α → Prop) [DecidablePred E] : ℝ :=
  ∑ a : α, if E a then μ.w a else 0

/-- Expectation preserves pointwise inequalities. -/
theorem expect_mono (μ : FinDist α) {f g : α → ℝ} (hfg : ∀ a, f a ≤ g a) :
    μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (μ.w_nonneg a)

/-- Expectation of a nonnegative function is nonnegative. -/
theorem expect_nonneg (μ : FinDist α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ μ.expect f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (μ.w_nonneg a) (hf a)

/-- Expectation of a constant `c` equals `c`. -/
theorem expect_const (μ : FinDist α) (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect; rw [← Finset.sum_mul, μ.sum_w_eq_one, one_mul]

/-- Expectation of a function bounded above by `B` is at most `B`. -/
theorem expect_le_const (μ : FinDist α) {f : α → ℝ} {B : ℝ} (hf : ∀ a, f a ≤ B) :
    μ.expect f ≤ B :=
  (μ.expect_mono hf).trans_eq (μ.expect_const B)

/-- `μ.prob E` equals the expectation of the indicator of `E`. -/
theorem prob_eq_expect_ite (μ : FinDist α) (E : α → Prop) [DecidablePred E] :
    μ.prob E = μ.expect (fun a => if E a then 1 else 0) :=
  Finset.sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]

/-- Every event probability is nonnegative. -/
theorem prob_nonneg (μ : FinDist α) (E : α → Prop) [DecidablePred E] : 0 ≤ μ.prob E :=
  Finset.sum_nonneg fun a _ => by split_ifs; exact μ.w_nonneg a; exact le_rfl

/-- Every event probability is at most `1`. -/
theorem prob_le_one (μ : FinDist α) (E : α → Prop) [DecidablePred E] : μ.prob E ≤ 1 := by
  rw [prob_eq_expect_ite]; exact μ.expect_le_const fun a => by split_ifs <;> norm_num

end FinDist

/-- A linear operator `T` is a contraction if `‖T ψ‖ ≤ ‖ψ‖` for all states `ψ`. -/
def IsContraction {ι : Type*} [Fintype ι] (T : QState ι →ₗ[ℂ] QState ι) : Prop :=
  ∀ ψ : QState ι, ‖T ψ‖ ≤ ‖ψ‖

namespace IsContraction

variable {ι : Type*} [Fintype ι]

/-- The identity operator is a contraction. -/
theorem id : IsContraction (LinearMap.id : QState ι →ₗ[ℂ] QState ι) := fun _ => le_rfl

/-- Contractions are closed under composition. -/
theorem comp {S T : QState ι →ₗ[ℂ] QState ι} (hS : IsContraction S) (hT : IsContraction T) :
    IsContraction (S.comp T) := fun ψ => (hS (T ψ)).trans (hT ψ)

/-- A contraction does not increase squared norms. -/
theorem norm_sq_le {T : QState ι →ₗ[ℂ] QState ι} (hT : IsContraction T) (ψ : QState ι) :
    ‖T ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (hT ψ) 2

end IsContraction

/-- Every unitary operator is a contraction. -/
theorem IsUnitary.isContraction {ι : Type*} [Fintype ι] {U : QState ι →ₗ[ℂ] QState ι}
    (hU : IsUnitary U) : IsContraction U := fun ψ => (hU.norm_eq ψ).le

/-- Every orthogonal projector is a contraction. -/
theorem IsProj.isContraction {ι : Type*} [Fintype ι] {P : QState ι →ₗ[ℂ] QState ι}
    (hP : IsProj P) : IsContraction P := fun ψ => hP.norm_le ψ

/-- Two linear operators commute if `A (B ψ) = B (A ψ)` for every state `ψ`. -/
def CommutesWith {ι : Type*} (A B : QState ι →ₗ[ℂ] QState ι) : Prop :=
  ∀ ψ : QState ι, A (B ψ) = B (A ψ)

namespace CommutesWith

variable {ι : Type*}

/-- Every operator commutes with the identity. -/
theorem id (A : QState ι →ₗ[ℂ] QState ι) : CommutesWith A LinearMap.id := fun _ => rfl

/-- Operators commuting with `A` are closed under composition. -/
theorem comp {A B C : QState ι →ₗ[ℂ] QState ι}
    (hB : CommutesWith A B) (hC : CommutesWith A C) : CommutesWith A (B.comp C) :=
  fun ψ => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hB, hC]

/-- Symmetry of operator commutation. -/
theorem symm {A B : QState ι →ₗ[ℂ] QState ι} (h : CommutesWith A B) : CommutesWith B A :=
  fun ψ => (h ψ).symm

end CommutesWith

/-! ## Linear recorded-sector hybrid split (no square-root loss) -/

/-- **Linear recorded-sector round split.** If `R_X` and `R_S` agree on `ψ - F ψ`, map `ψ` into
the post-round sector `G` via `G (R_X ψ) = R_X (F ψ)` and `G (R_S ψ) = R_S (F ψ)`, and both `U`
and `P` commute with the orthogonal projector `G`, then the two branches differ by at most
`measProb F ψ = ‖F ψ‖ ^ 2` with no square-root loss. -/
theorem linear_recorded_round_diff_le {ι : Type*} [Fintype ι]
    {R_X R_S U P F G : QState ι →ₗ[ℂ] QState ι}
    (hG : IsProj G) (hP : IsProj P)
    (hPG : CommutesWith P G) (hUG : CommutesWith U G)
    (hRX_le : IsContraction R_X) (hRS_le : IsContraction R_S) (hU_le : IsContraction U)
    (ψ : QState ι)
    (hGX : G (R_X ψ) = R_X (F ψ)) (hGS : G (R_S ψ) = R_S (F ψ))
    (hagree : R_X (ψ - F ψ) = R_S (ψ - F ψ)) :
    |measProb P (U (R_X ψ)) - measProb P (U (R_S ψ))| ≤ measProb F ψ := by
  have hsplit : ∀ (R : QState ι →ₗ[ℂ] QState ι), G (R ψ) = R (F ψ) →
      measProb P (U (R ψ)) = measProb P (U (R (F ψ))) + measProb P (U (R (ψ - F ψ))) := by
    intro R hGR
    have h1 : G (P (U (R ψ))) = P (U (R (F ψ))) := by rw [← hPG, ← hUG, hGR]
    have h2 : P (U (R ψ)) - G (P (U (R ψ))) = P (U (R (ψ - F ψ))) := by
      rw [h1, ← map_sub, ← map_sub, ← map_sub]
    have hpy := hG.pythagoras (P (U (R ψ)))
    rw [h2, h1] at hpy; exact hpy
  have hbound : ∀ (R : QState ι →ₗ[ℂ] QState ι), IsContraction R →
      measProb P (U (R (F ψ))) ≤ measProb F ψ :=
    fun R hR => (hP.isContraction.comp (hU_le.comp hR)).norm_sq_le (F ψ)
  have hdiff : measProb P (U (R_X ψ)) - measProb P (U (R_S ψ)) =
      measProb P (U (R_X (F ψ))) - measProb P (U (R_S (F ψ))) := by
    rw [hsplit R_X hGX, hsplit R_S hGS, hagree]; ring
  rw [hdiff, abs_le]
  exact ⟨by linarith [measProb_nonneg P (U (R_X (F ψ))), hbound R_S hRS_le],
         by linarith [measProb_nonneg P (U (R_S (F ψ))), hbound R_X hRX_le]⟩

/-- A `qD`-round hybrid chain comparing secret-dependent round operators `R_X i` against
secret-free simulator round operators `R_S i` that write matching frozen failure records. -/
structure RecordedHybridChain (ι : Type*) [Fintype ι] (qD : ℕ) where
  /-- Initial quantum state before round `0`. -/
  init : QState ι
  /-- The initial state is sub-normalized (structural invariant; not required by
  `hybrid_telescope_recorded_prob_le`, which holds for any initial state). -/
  init_norm_le : ‖init‖ ≤ 1
  /-- Adversary and oracle evolution immediately before round `i`. -/
  preStep : Fin qD → (QState ι →ₗ[ℂ] QState ι)
  /-- Secret-dependent round operator (real game). -/
  R_X : Fin qD → (QState ι →ₗ[ℂ] QState ι)
  /-- Secret-free candidate simulator round operator. -/
  R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι)
  /-- Post-round evolution after round `qD - 1`. -/
  postFinal : QState ι →ₗ[ℂ] QState ι
  /-- Final acceptance measurement projector. -/
  outProj : QState ι →ₗ[ℂ] QState ι
  /-- Pre-round failure-sector projector at round `i`. -/
  failPre : Fin qD → (QState ι →ₗ[ℂ] QState ι)
  /-- Post-round frozen-record failure-sector projector at round `i`. -/
  failPost : Fin qD → (QState ι →ₗ[ℂ] QState ι)
  /-- `outProj` is an orthogonal projector. -/
  outProj_isProj : IsProj outProj
  /-- Every pre-round failure projector is an orthogonal projector (structural invariant;
  `linear_recorded_round_diff_le` requires only that `failPre i` be a linear operator). -/
  failPre_isProj : ∀ i, IsProj (failPre i)
  /-- Every post-round failure projector is an orthogonal projector. -/
  failPost_isProj : ∀ i, IsProj (failPost i)
  /-- Every pre-round evolution operator is a contraction. -/
  preStep_contr : ∀ i, IsContraction (preStep i)
  /-- Every real round operator is a contraction. -/
  R_X_contr : ∀ i, IsContraction (R_X i)
  /-- Every simulator round operator is a contraction. -/
  R_S_contr : ∀ i, IsContraction (R_S i)
  /-- The final evolution operator is a contraction. -/
  postFinal_contr : IsContraction postFinal
  /-- `outProj` commutes with every frozen failure sector `failPost i`. -/
  outProj_comm_failPost : ∀ i, CommutesWith outProj (failPost i)
  /-- `postFinal` commutes with every frozen failure sector `failPost i`. -/
  postFinal_comm_failPost : ∀ i, CommutesWith postFinal (failPost i)
  /-- Later pre-round steps preserve every earlier frozen failure sector `failPost i`. -/
  preStep_comm_failPost : ∀ i j : Fin qD, i.val < j.val → CommutesWith (preStep j) (failPost i)
  /-- Later real round operators preserve every earlier frozen failure sector `failPost i`. -/
  R_X_comm_failPost : ∀ i j : Fin qD, i.val < j.val → CommutesWith (R_X j) (failPost i)
  /-- `R_X i` maps `failPre i` into `failPost i`. -/
  failPost_R_X : ∀ i ψ, failPost i (R_X i ψ) = R_X i (failPre i ψ)
  /-- `R_S i` maps `failPre i` into `failPost i`. -/
  failPost_R_S : ∀ i ψ, failPost i (R_S i ψ) = R_S i (failPre i ψ)
  /-- `R_X i` and `R_S i` agree identically outside `failPre i`. -/
  round_agree : ∀ i ψ, R_X i (ψ - failPre i ψ) = R_S i (ψ - failPre i ψ)

namespace RecordedHybridChain

variable {ι : Type*} [Fintype ι] {qD : ℕ} (C : RecordedHybridChain ι qD)

/-- Secret-free state immediately before round `n` (independent of `C.R_X`). -/
def simStateBeforeAux : (n : ℕ) → n ≤ qD → QState ι
  | 0, _ => C.init
  | n + 1, hn => C.R_S ⟨n, hn⟩ (C.preStep ⟨n, hn⟩ (simStateBeforeAux n (Nat.le_of_succ_le hn)))

/-- Secret-free state right before applying round `i` (after `C.preStep i`). -/
def simStateAt (i : Fin qD) : QState ι :=
  C.preStep i (C.simStateBeforeAux i.val (Nat.le_of_lt i.isLt))

/-- Per-round failure probability `p_i := ‖F_i ψ_i‖ ^ 2` evaluated on the secret-free state. -/
noncomputable def roundFailProb (i : Fin qD) : ℝ :=
  measProb (C.failPre i) (C.simStateAt i)

/-- Apply rounds `start, ..., qD - 1` using `R_X`. -/
def realTailFrom : (start : ℕ) → start ≤ qD → (QState ι →ₗ[ℂ] QState ι)
  | start, _ =>
      if hlt : start < qD then
        (realTailFrom (start + 1) hlt).comp ((C.R_X ⟨start, hlt⟩).comp (C.preStep ⟨start, hlt⟩))
      else C.postFinal
termination_by start _ => qD - start

/-- Every `realTailFrom` operator is a contraction. -/
theorem realTailFrom_contr (start : ℕ) (hstart : start ≤ qD) :
    IsContraction (C.realTailFrom start hstart) := by
  unfold realTailFrom
  split_ifs with hlt
  · exact (realTailFrom_contr (start + 1) hlt).comp
      ((C.R_X_contr ⟨start, hlt⟩).comp (C.preStep_contr ⟨start, hlt⟩))
  · exact C.postFinal_contr
termination_by qD - start

/-- `realTailFrom` commutes with `failPost i` whenever `i < start`. -/
theorem realTailFrom_comm_failPost (i : Fin qD) (start : ℕ) (hstart : start ≤ qD)
    (hi : i.val < start) :
    CommutesWith (C.realTailFrom start hstart) (C.failPost i) := by
  unfold realTailFrom
  split_ifs with hlt
  · exact ((realTailFrom_comm_failPost i (start + 1) hlt (by omega)).symm.comp
      ((C.R_X_comm_failPost i ⟨start, hlt⟩ hi).symm.comp
        (C.preStep_comm_failPost i ⟨start, hlt⟩ hi).symm)).symm
  · exact C.postFinal_comm_failPost i
termination_by qD - start

/-- Final state of hybrid `k`: rounds `< k` use `R_S`, rounds `≥ k` use `R_X`. -/
def hybridStateAt (k : Fin (qD + 1)) : QState ι :=
  C.realTailFrom k.val (Nat.le_of_lt_succ k.isLt)
    (C.simStateBeforeAux k.val (Nat.le_of_lt_succ k.isLt))

/-- Acceptance probability of hybrid `k`. -/
noncomputable def hybridProb (k : Fin (qD + 1)) : ℝ :=
  measProb C.outProj (C.hybridStateAt k)

/-- **Linear per-round hybrid step:** consecutive hybrids differ by at most `roundFailProb k`. -/
theorem hybrid_step_recorded_prob_le (k : Fin qD) :
    |C.hybridProb k.castSucc - C.hybridProb k.succ| ≤ C.roundFailProb k := by
  have h0 : C.hybridStateAt k.castSucc =
      C.realTailFrom (k.val + 1) k.isLt (C.R_X k (C.simStateAt k)) := by
    unfold hybridStateAt simStateAt; simp only [Fin.val_castSucc]
    rw [realTailFrom, dite_eq_left k.isLt]; rfl
  have h1 : C.hybridStateAt k.succ =
      C.realTailFrom (k.val + 1) k.isLt (C.R_S k (C.simStateAt k)) := rfl
  unfold hybridProb roundFailProb; rw [h0, h1]
  exact linear_recorded_round_diff_le (C.failPost_isProj k) C.outProj_isProj
    (C.outProj_comm_failPost k)
    (C.realTailFrom_comm_failPost k (k.val + 1) k.isLt (Nat.lt_succ_self _))
    (C.R_X_contr k) (C.R_S_contr k) (C.realTailFrom_contr (k.val + 1) k.isLt)
    (C.simStateAt k) (C.failPost_R_X k _) (C.failPost_R_S k _) (C.round_agree k _)

/-- **Full `ℕ`-recursive linear hybrid telescoping** over rounds `0..n-1`. -/
theorem hybrid_telescope_nat_prob_le : ∀ (n : ℕ) (hn : n ≤ qD),
    |C.hybridProb ⟨0, Nat.zero_lt_succ qD⟩ - C.hybridProb ⟨n, Nat.lt_succ_of_le hn⟩| ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin qD => i.val < n), C.roundFailProb i
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := hybrid_telescope_nat_prob_le n (Nat.le_of_succ_le hn)
    have hstep : |C.hybridProb ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ -
        C.hybridProb ⟨n + 1, Nat.lt_succ_of_le hn⟩| ≤ C.roundFailProb ⟨n, hn⟩ :=
      C.hybrid_step_recorded_prob_le ⟨n, hn⟩
    have hfilt : Finset.univ.filter (fun i : Fin qD => i.val < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter fun i : Fin qD => i.val < n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    have htri := abs_sub_le (C.hybridProb ⟨0, Nat.zero_lt_succ qD⟩)
      (C.hybridProb ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩)
      (C.hybridProb ⟨n + 1, Nat.lt_succ_of_le hn⟩)
    linarith

/-- **Full `qD`-round linear hybrid telescoping** with no square-root loss. -/
theorem hybrid_telescope_recorded_prob_le :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤ ∑ i : Fin qD, C.roundFailProb i := by
  have h := C.hybrid_telescope_nat_prob_le qD (le_refl qD)
  rwa [show Finset.univ.filter (fun i : Fin qD => i.val < qD) = Finset.univ by ext i; simp] at h

end RecordedHybridChain

/-! ## HHM22 one-check multi-key `M-FFP-NG` game (Fig. 15 and Thm. 10) -/

/-- A single candidate `(idx, msg, rand)` submitted to the terminal failure-checking oracle. -/
structure FfpCandidate (KeyIdx Msg Rand : Type*) where
  /-- Diversified public-key index. -/
  idx : KeyIdx
  /-- Candidate plaintext message. -/
  msg : Msg
  /-- Recorded FO encryption randomness `r = D_FO(msg, pkh_idx)`. -/
  rand : Rand

/-- Secret-free one-check multi-key `M-FFP-NG` adversary receiving only `PubData` and a uniform
stopping index `I : Fin (qD + 1)` (no `SecData` parameter syntactically). -/
structure MFfpNgAdv (PubData KeyIdx Msg Rand State : Type*) [Fintype State] (qD : ℕ) where
  /-- Output quantum state given public data and stopping index `I`. -/
  run : PubData → Fin (qD + 1) → QState State
  /-- Every stopping run produces a sub-normalized state. -/
  run_norm_le : ∀ pub i, ‖run pub i‖ ≤ 1
  /-- Classical readout extracting an optional failure candidate. -/
  readCandidate : State → Option (FfpCandidate KeyIdx Msg Rand)

/-- Abstract one-check multi-key `M-FFP-NG` game. -/
structure MFfpNgGame (PubData SecData KeyIdx Msg Rand : Type*)
    [Fintype PubData] [Fintype SecData] where
  /-- Correlated `(pub, sec)` distribution (`K_0`). -/
  corrDist : FinDist (PubData × SecData)
  /-- Independent `(pub, sec')` distribution (`K_1`). -/
  indDist : FinDist (PubData × SecData)
  /-- Terminal single-check decryption-failure predicate. -/
  failCheck : PubData → SecData → FfpCandidate KeyIdx Msg Rand → Bool

section MFFPNGGame

variable {PubData SecData KeyIdx Msg Rand State : Type*}
  [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}
  (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
  (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)

/-- Boolean predicate testing whether an optional candidate triggers `G.failCheck pub sec`. -/
def mFfpNgFailOpt (pub : PubData) (sec : SecData) : Option (FfpCandidate KeyIdx Msg Rand) → Bool
  | none => false
  | some c => G.failCheck pub sec c

/-- Orthogonal projector onto adversary output states whose candidate fails `G.failCheck`. -/
def mFfpNgCheckProj (readCandidate : State → Option (FfpCandidate KeyIdx Msg Rand))
    (pub : PubData) (sec : SecData) : QState State →ₗ[ℂ] QState State :=
  coordProj {s : State | mFfpNgFailOpt G pub sec (readCandidate s) = true}

/-- Acceptance probability of `B` at fixed stopping index `i` under key distribution `dist`. -/
noncomputable def mFfpNgStopProbAt (dist : FinDist (PubData × SecData)) (i : Fin (qD + 1)) : ℝ :=
  dist.expect fun ps => measProb (mFfpNgCheckProj G B.readCandidate ps.1 ps.2) (B.run ps.1 i)

/-- Correlated-key acceptance probability `p_corr` under uniform `I : Fin (qD + 1)`. -/
noncomputable def mFfpNgGameCorrProb : ℝ :=
  (∑ i : Fin (qD + 1), mFfpNgStopProbAt G B G.corrDist i) / ((qD : ℝ) + 1)

/-- Independent-key acceptance probability `p_ind` under uniform `I : Fin (qD + 1)`. -/
noncomputable def mFfpNgGameIndProb : ℝ :=
  (∑ i : Fin (qD + 1), mFfpNgStopProbAt G B G.indDist i) / ((qD : ℝ) + 1)

/-- Symmetric distinguishing advantage `|p_corr - p_ind|`. -/
noncomputable def mFfpNgDistAdv : ℝ := |mFfpNgGameCorrProb G B - mFfpNgGameIndProb G B|

/-- Standard bit-guessing `M-FFP-NG` advantage `|(p_corr + (1 - p_ind)) / 2 - 1 / 2|`. -/
noncomputable def mFfpNgBitGuessAdv : ℝ :=
  |(mFfpNgGameCorrProb G B + (1 - mFfpNgGameIndProb G B)) / 2 - 1 / 2|

/-- Exact factor-of-2 relation between bit-guessing and distinguishing `M-FFP-NG` advantages. -/
theorem mFfpNgBitGuessAdv_eq_half_dist : mFfpNgBitGuessAdv G B = mFfpNgDistAdv G B / 2 := by
  unfold mFfpNgBitGuessAdv mFfpNgDistAdv
  rw [show (mFfpNgGameCorrProb G B + (1 - mFfpNgGameIndProb G B)) / 2 - 1 / 2 =
      (mFfpNgGameCorrProb G B - mFfpNgGameIndProb G B) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Non-vacuity: when `failCheck` never fires, `p_corr = 0`. -/
theorem mFfpNgGameCorrProb_eq_zero_of_correct
    (hcorr : ∀ pub sec c, G.failCheck pub sec c = false) :
    mFfpNgGameCorrProb G B = 0 := by
  have hz : ∀ i, mFfpNgStopProbAt G B G.corrDist i = 0 := fun i =>
    Finset.sum_eq_zero fun ps _ => by
      have hp : mFfpNgCheckProj G B.readCandidate ps.1 ps.2 (B.run ps.1 i) = 0 := by
        ext s; simp only [mFfpNgCheckProj, coordProj_apply, Set.mem_ofPred_eq]
        cases B.readCandidate s <;> simp [mFfpNgFailOpt, hcorr]
      simp [measProb, hp]
  simp [mFfpNgGameCorrProb, hz]

/-- Link between per-round failure probabilities `p`, challenge failure `δStar`, and stopping
adversary `B` under uniform `I : Fin (qD + 1)`. -/
structure StoppingSimLink (p : Fin qD → ℝ) (δStar : ℝ) where
  /-- Stopping at `i.castSucc` checks extracted `(j, u, r)` with probability `p i`. -/
  stop_round_eq : ∀ i : Fin qD, mFfpNgStopProbAt G B G.corrDist i.castSucc = p i
  /-- Stopping at `Fin.last qD` checks the honest challenge with probability `δStar`. -/
  stop_last_eq : mFfpNgStopProbAt G B G.corrDist (Fin.last qD) = δStar

/-- **HHM22 stopping-index identity:** `p_corr = (δ_* + ∑ i, p_i) / (qD + 1)`. -/
theorem ffp_stop_adv_corr_eq {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {p : Fin qD → ℝ} {δStar : ℝ}
    (L : StoppingSimLink G B p δStar) :
    mFfpNgGameCorrProb G B = (δStar + ∑ i : Fin qD, p i) / ((qD : ℝ) + 1) := by
  unfold mFfpNgGameCorrProb; rw [Fin.sum_univ_castSucc]
  simp_rw [L.stop_round_eq, L.stop_last_eq]; ring

/-- **Factor-1 correlated-vs-independent bound** for symmetric distinguishing advantage. -/
theorem ffp_corr_le_dist_adv_add_ind :
    mFfpNgGameCorrProb G B ≤ mFfpNgDistAdv G B + mFfpNgGameIndProb G B := by
  unfold mFfpNgDistAdv; linarith [le_abs_self (mFfpNgGameCorrProb G B - mFfpNgGameIndProb G B)]

/-- **Factor-2 correlated-vs-independent bound** for bit-guessing advantage. -/
theorem ffp_corr_le_ng_add_ind :
    mFfpNgGameCorrProb G B ≤ 2 * mFfpNgBitGuessAdv G B + mFfpNgGameIndProb G B := by
  rw [mFfpNgBitGuessAdv_eq_half_dist]; linarith [ffp_corr_le_dist_adv_add_ind G B]

/-- **HHM22 Thm. 10 failure-sum bound (factor 1, distinguishing advantage).** -/
theorem sum_ffp_le_dist_adv_add_ind {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {p : Fin qD → ℝ} {δStar : ℝ}
    (L : StoppingSimLink G B p δStar) :
    δStar + ∑ i : Fin qD, p i ≤
      ((qD : ℝ) + 1) * mFfpNgDistAdv G B + ((qD : ℝ) + 1) * mFfpNgGameIndProb G B := by
  have hle := ffp_corr_le_dist_adv_add_ind G B
  rw [ffp_stop_adv_corr_eq L, div_le_iff₀ (by positivity)] at hle; linarith

/-- **HHM22 Thm. 10 failure-sum bound (factor 2, bit-guessing advantage).** -/
theorem sum_ffp_le_ng_add_ind {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {p : Fin qD → ℝ} {δStar : ℝ}
    (L : StoppingSimLink G B p δStar) :
    δStar + ∑ i : Fin qD, p i ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv G B + ((qD : ℝ) + 1) * mFfpNgGameIndProb G B := by
  rw [mFfpNgBitGuessAdv_eq_half_dist]; linarith [sum_ffp_le_dist_adv_add_ind L]

/-- **Combined recorded-hybrid to `M-FFP-NG` bound (no square-root loss).** -/
theorem recorded_hybrid_le_mFfpNg_add_ind {ι : Type*} [Fintype ι]
    (C : RecordedHybridChain ι qD)
    {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {δStar : ℝ} (hδ : 0 ≤ δStar)
    (L : StoppingSimLink G B C.roundFailProb δStar) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv G B + ((qD : ℝ) + 1) * mFfpNgGameIndProb G B := by
  linarith [C.hybrid_telescope_recorded_prob_le, sum_ffp_le_ng_add_ind L]

/-- **Combined recorded-hybrid to `M-FFP-NG` bound using an explicit `p_ind` upper bound.**
Directly accepts `CanonicalMFfpNgGame.indProb_le` (giving `(qD + 1) * δInd` with no
`8 * qFO ^ 2 * G t` cliff). -/
theorem recorded_hybrid_le_mFfpNg_indBound {ι : Type*} [Fintype ι]
    (C : RecordedHybridChain ι qD)
    {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {δStar δInd : ℝ} (hδ : 0 ≤ δStar)
    (L : StoppingSimLink G B C.roundFailProb δStar)
    (hInd : mFfpNgGameIndProb G B ≤ δInd) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv G B + ((qD : ℝ) + 1) * δInd := by
  nlinarith [recorded_hybrid_le_mFfpNg_add_ind C hδ L, show (0 : ℝ) ≤ (qD : ℝ) + 1 by positivity]

end MFFPNGGame

/-! ## Interleaved compressed-oracle DB-relation hit bound -/

section InterleavedDB

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}

/-- Reindex `X × BitVec m × Z × DB X m` with `DB X m` on the outside. -/
private def dbOuterEquiv : (X × BitVec m × Z × DB X m) ≃ DB X m × (X × BitVec m × Z) where
  toFun t := (t.2.2.2, (t.1, t.2.1, t.2.2.1))
  invFun p := (p.2.1, p.2.2.1, p.2.2.2, p.1)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Sum over `X × BitVec m × Z × DB X m` grouped by outer `DB X m`. -/
private theorem sum_dbOuter_eq {α : Type*} [AddCommMonoid α]
    (f : X × BitVec m × Z × DB X m → α) :
    ∑ t, f t = ∑ D : DB X m, ∑ s : X × BitVec m × Z, f (s.1, s.2.1, s.2.2, D) := by
  rw [Fintype.sum_equiv (dbOuterEquiv (X := X) (Z := Z) (m := m)) f
        (fun p => f (p.2.1, p.2.2.1, p.2.2.2, p.1)) (fun ⟨_, _, _, _⟩ => rfl),
      Fintype.sum_prod_type]

/-- DB-controlled linear operator applying `U D` to `(x, y, z)` while leaving `D` fixed. -/
def ctrlDBOp (U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t =>
    U t.2.2.2 (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, t.2.2.2)) (t.1, t.2.1, t.2.2.1)
  map_add' ψ φ := by
    ext ⟨x, y, z, D⟩
    exact congrArg (· (x, y, z)) (map_add (U D)
      (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
      (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D)))
  map_smul' c ψ := by
    ext ⟨x, y, z, D⟩
    exact congrArg (· (x, y, z)) (map_smul (U D) c
      (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)))

/-- `ctrlDBOp U` is unitary when every fiber operator `U D` is unitary. -/
theorem ctrlDBOp_isUnitary
    {U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))}
    (hU : ∀ D, IsUnitary (U D)) : IsUnitary (ctrlDBOp U) := fun ψ φ => by
  simp only [QState.inner_eq_sum, sum_dbOuter_eq]
  exact Finset.sum_congr rfl fun D _ => by
    simpa [QState.inner_eq_sum, ctrlDBOp] using
      hU D (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
           (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D))

/-- `ctrlDBOp U` is a contraction when every fiber operator `U D` is a contraction. -/
theorem ctrlDBOp_isContraction
    {U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))}
    (hU : ∀ D, IsContraction (U D)) : IsContraction (ctrlDBOp U) := fun ψ => by
  have hsq : ‖ctrlDBOp U ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    simp only [QState.norm_sq_eq, sum_dbOuter_eq]
    exact Finset.sum_le_sum fun D _ => by
      simpa [QState.norm_sq_eq, ctrlDBOp] using
        (hU D).norm_sq_le (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
  nlinarith [norm_nonneg (ctrlDBOp U ψ), norm_nonneg ψ]

omit [Fintype X] [DecidableEq X] [Fintype Z] in
/-- Every `ctrlDBOp U` commutes with every database-predicate projector `dbPropProj P`. -/
theorem ctrlDBOp_comm_dbPropProj (P : DB X m → Prop) [DecidablePred P]
    (U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    CommutesWith (dbPropProj P) (ctrlDBOp U) := fun ψ => by
  ext ⟨x, y, z, D⟩
  by_cases hD : P D
  · simp [dbPropProj, ctrlDBOp, hD]
  · change (if P D then _ else 0) = U D (WithLp.toLp 2 fun s => if P D then _ else 0) (x, y, z)
    simp only [hD, ↓reduceIte]
    rw [show (WithLp.toLp 2 fun _s : X × BitVec m × Z => (0 : ℂ)) = 0 from rfl, map_zero]; rfl

/-- Computational-basis diagonal operator multiplying each amplitude `t` by `phase t`. -/
def diagDBOp (phase : X × BitVec m × Z × DB X m → ℂ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t => phase t * ψ t
  map_add' ψ φ := by ext t; simp [mul_add]
  map_smul' c ψ := by ext t; simp [mul_left_comm]

/-- `diagDBOp phase` is unitary when every entry has unit modulus. -/
theorem diagDBOp_isUnitary {phase : X × BitVec m × Z × DB X m → ℂ}
    (hphase : ∀ t, ‖phase t‖ = 1) : IsUnitary (diagDBOp phase) := fun ψ φ => by
  simp only [QState.inner_eq_sum, diagDBOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  exact Finset.sum_congr rfl fun t _ => by
    have h1 : starRingEnd ℂ (phase t) * phase t = 1 := by
      rw [Complex.conj_mul', hphase t]; norm_num
    linear_combination (starRingEnd ℂ (ψ t) * φ t) * h1

/-- `diagDBOp phase` is a contraction when every entry satisfies `‖phase t‖ ≤ 1`. -/
theorem diagDBOp_isContraction {phase : X × BitVec m × Z × DB X m → ℂ}
    (hphase : ∀ t, ‖phase t‖ ≤ 1) : IsContraction (diagDBOp phase) := fun ψ => by
  have hsq : ‖diagDBOp phase ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq]
    refine Finset.sum_le_sum fun t _ => ?_
    change ‖phase t * ψ t‖ ^ 2 ≤ ‖ψ t‖ ^ 2; rw [norm_mul, mul_pow]
    have hp : ‖phase t‖ ^ 2 ≤ 1 := by nlinarith [hphase t, norm_nonneg (phase t)]
    nlinarith [sq_nonneg ‖ψ t‖]
  nlinarith [norm_nonneg (diagDBOp phase ψ), norm_nonneg ψ]

omit [Fintype X] [DecidableEq X] [Fintype Z] in
/-- Every `diagDBOp phase` commutes with every `dbPropProj P`. -/
theorem diagDBOp_comm_dbPropProj (P : DB X m → Prop) [DecidablePred P]
    (phase : X × BitVec m × Z × DB X m → ℂ) :
    CommutesWith (dbPropProj P) (diagDBOp phase) := fun ψ => by
  ext ⟨x, y, z, D⟩
  change (if P D then phase (x, y, z, D) * ψ (x, y, z, D) else 0) =
    phase (x, y, z, D) * (if P D then ψ (x, y, z, D) else 0)
  by_cases hD : P D <;> simp [hD]

/-- One step of an interleaved compressed-oracle execution: either `compO m` or a contraction
commuting with `dbRelProj R`. -/
inductive InterleavedStep (X Z : Type*) [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ)
    (R : X → BitVec m → Prop) [DecidableRel R] where
  /-- One compressed-oracle query `compO m`. -/
  | oracleQuery
  /-- One contraction `V` commuting with `dbRelProj R`. -/
  | commOp (V : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
      (hV : IsContraction V) (hcomm : CommutesWith (dbRelProj R) V)

/-- Number of `oracleQuery` (`compO m`) steps in an interleaved schedule. -/
def interleavedQueryCount {R : X → BitVec m → Prop} [DecidableRel R] :
    List (InterleavedStep X Z m R) → ℕ
  | [] => 0
  | .oracleQuery :: rest => interleavedQueryCount rest + 1
  | .commOp _ _ _ :: rest => interleavedQueryCount rest

/-- Execute an interleaved schedule left-to-right on state `ψ`. -/
noncomputable def runInterleaved {R : X → BitVec m → Prop} [DecidableRel R] :
    List (InterleavedStep X Z m R) →
      QState (X × BitVec m × Z × DB X m) → QState (X × BitVec m × Z × DB X m)
  | [], ψ => ψ
  | .oracleQuery :: rest, ψ => runInterleaved rest (compO m ψ)
  | .commOp V _ _ :: rest, ψ => runInterleaved rest (V ψ)

/-- `runInterleaved` never increases state norm. -/
theorem norm_runInterleaved_le {R : X → BitVec m → Prop} [DecidableRel R]
    (steps : List (InterleavedStep X Z m R)) (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖runInterleaved steps ψ‖ ≤ ‖ψ‖ := by
  induction steps generalizing ψ with
  | nil => exact le_rfl
  | cons s rest ih => cases s with
    | oracleQuery => exact (ih _).trans ((compO_isUnitary m).norm_eq ψ).le
    | commOp V hV _ => exact (ih _).trans (hV ψ)

/-- Amplitude induction for `dbRelProj R` across interleaved `compO` and commuting contractions. -/
private theorem norm_dbRelProj_runInterleaved_le {R : X → BitVec m → Prop} [DecidableRel R]
    (Γ_R : ℕ) (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (steps : List (InterleavedStep X Z m R)) (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbRelProj R (runInterleaved steps ψ)‖ ≤
      ‖dbRelProj R ψ‖ + 2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  induction steps generalizing ψ with
  | nil => simp [runInterleaved, interleavedQueryCount]
  | cons s rest ih => cases s with
    | oracleQuery =>
      have h1 := ih (compO m ψ); rw [(compO_isUnitary m).norm_eq] at h1
      have hcomm := commutator_extract_error_bound R Γ_R hΓ ψ
      have htri : ‖dbRelProj R (compO m ψ)‖ ≤
          ‖compO m (dbRelProj R ψ)‖ + ‖dbRelProj R (compO m ψ) - compO m (dbRelProj R ψ)‖ := by
        simpa [add_sub_cancel] using norm_add_le (compO m (dbRelProj R ψ))
          (dbRelProj R (compO m ψ) - compO m (dbRelProj R ψ))
      rw [(compO_isUnitary m).norm_eq] at htri
      simp only [runInterleaved, interleavedQueryCount, Nat.cast_add, Nat.cast_one]; linarith
    | commOp V hV hcomm =>
      set c : ℝ := 2 * Real.sqrt 2 * (interleavedQueryCount rest : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))
      have h1 := ih (V ψ)
      have h2 : ‖dbRelProj R (V ψ)‖ ≤ ‖dbRelProj R ψ‖ := by rw [hcomm ψ]; exact hV _
      have h3 : c * ‖V ψ‖ ≤ c * ‖ψ‖ := mul_le_mul_of_nonneg_left (hV ψ) (by positivity)
      change ‖dbRelProj R (runInterleaved rest (V ψ))‖ ≤ ‖dbRelProj R ψ‖ + c * ‖ψ‖; linarith

/-- **Interleaved compressed-oracle DB-relation hit bound.** -/
theorem dbRel_hit_interleaved_prob_le {R : X → BitVec m → Prop} [DecidableRel R]
    (Γ_R : ℕ) (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (steps : List (InterleavedStep X Z m R))
    {init : QState (X × BitVec m × Z × DB X m)}
    (hinit_zero : dbRelProj R init = 0) (hinit_norm : ‖init‖ ≤ 1) :
    measProb (dbRelProj R) (runInterleaved steps init) ≤
      8 * (interleavedQueryCount steps : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
  have hle := norm_dbRelProj_runInterleaved_le Γ_R hΓ steps init
  rw [hinit_zero, norm_zero, zero_add] at hle
  have hnn : 0 ≤ 2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) *
      Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by positivity
  have hle' : ‖dbRelProj R (runInterleaved steps init)‖ ≤
      2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) :=
    hle.trans (by nlinarith)
  unfold measProb
  calc ‖dbRelProj R (runInterleaved steps init)‖ ^ 2
      ≤ (2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) *
          Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle' 2
    _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        ring

/-- Capped version of `dbRel_hit_interleaved_prob_le`: `≤ min 1 (8 * q ^ 2 * Γ_R / 2 ^ m)`. -/
theorem dbRel_hit_interleaved_min_prob_le {R : X → BitVec m → Prop} [DecidableRel R]
    (Γ_R : ℕ) (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (steps : List (InterleavedStep X Z m R))
    {init : QState (X × BitVec m × Z × DB X m)}
    (hinit_zero : dbRelProj R init = 0) (hinit_norm : ‖init‖ ≤ 1) :
    measProb (dbRelProj R) (runInterleaved steps init) ≤
      min 1 (8 * (interleavedQueryCount steps : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ))) :=
  le_min
    (measProb_le_one (dbRelProj_isProj R) ((norm_runInterleaved_le steps init).trans hinit_norm))
    (dbRel_hit_interleaved_prob_le Γ_R hΓ steps hinit_zero hinit_norm)

/-- Fiber density `|{y : BitVec m | R x y}| / 2 ^ m` of relation `R` at input `x`. -/
noncomputable def relDensity (R : X → BitVec m → Prop) [DecidableRel R] (x : X) : ℝ :=
  ((Finset.univ.filter (R x)).card : ℝ) / (2 ^ m : ℝ)

/-- Maximum fiber cardinality `max_x |{y | R x y}|` of relation `R`. -/
def maxRelFiberCard (R : X → BitVec m → Prop) [DecidableRel R] : ℕ :=
  Finset.univ.sup fun x : X => (Finset.univ.filter (R x)).card

/-- Maximum fiber density `max_x relDensity R x` of relation `R`. -/
noncomputable def maxRelDensity (R : X → BitVec m → Prop) [DecidableRel R] : ℝ :=
  (maxRelFiberCard R : ℝ) / (2 ^ m : ℝ)

/-- Real-density version of `dbRel_hit_interleaved_min_prob_le`. -/
theorem dbRel_hit_interleaved_density_prob_le {R : X → BitVec m → Prop} [DecidableRel R]
    {ε : ℝ} (hε : maxRelDensity R ≤ ε)
    (steps : List (InterleavedStep X Z m R))
    {init : QState (X × BitVec m × Z × DB X m)}
    (hinit_zero : dbRelProj R init = 0) (hinit_norm : ‖init‖ ≤ 1) :
    measProb (dbRelProj R) (runInterleaved steps init) ≤
      min 1 (8 * (interleavedQueryCount steps : ℝ) ^ 2 * ε) :=
  (dbRel_hit_interleaved_min_prob_le (maxRelFiberCard R)
    (fun x => Finset.le_sup (f := fun x : X => (Finset.univ.filter (R x)).card) (Finset.mem_univ x))
    steps hinit_zero hinit_norm).trans
    (min_le_min_left 1 (mul_le_mul_of_nonneg_left hε (by positivity)))

end InterleavedDB

/-! ## Key-independent failure tail bounds -/

section KeyIndTail

variable {K X Z : Type*} [Fintype K] [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}

/-- **Key-independent failure-density tail bound:** `p_ind ≤ t + min 1 (8 * qFO ^ 2 * G t)`. -/
theorem ind_dbRel_hit_tail_prob_le (indDist : FinDist K)
    (R : K → X → BitVec m → Prop) [∀ k, DecidableRel (R k)]
    (steps : (k : K) → List (InterleavedStep X Z m (R k)))
    (qFO : ℕ) (hq : ∀ k, interleavedQueryCount (steps k) ≤ qFO)
    {init : QState (X × BitVec m × Z × DB X m)}
    (hinit_zero : ∀ k, dbRelProj (R k) init = 0) (hinit_norm : ‖init‖ ≤ 1)
    (G : ℝ → ℝ) (t : ℝ) (hGt : 0 ≤ G t)
    (hTail : indDist.prob (fun k => G t < maxRelDensity (R k)) ≤ t) :
    indDist.expect (fun k => measProb (dbRelProj (R k)) (runInterleaved (steps k) init)) ≤
      t + min 1 (8 * (qFO : ℝ) ^ 2 * G t) := by
  set B : ℝ := min 1 (8 * (qFO : ℝ) ^ 2 * G t)
  have hB0 : 0 ≤ B := le_min zero_le_one (by positivity)
  have hpoint : ∀ k : K, measProb (dbRelProj (R k)) (runInterleaved (steps k) init) ≤
      (if G t < maxRelDensity (R k) then 1 else 0) + B := fun k => by
    by_cases hbad : G t < maxRelDensity (R k)
    · simp only [hbad, ↓reduceIte]
      linarith [measProb_le_one (dbRelProj_isProj (R k))
        ((norm_runInterleaved_le (steps k) init).trans hinit_norm)]
    · simp only [hbad, ↓reduceIte, zero_add]
      have hsq : (interleavedQueryCount (steps k) : ℝ) ^ 2 ≤ (qFO : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hq k)) 2
      exact (dbRel_hit_interleaved_density_prob_le (not_lt.mp hbad) (steps k)
        (hinit_zero k) hinit_norm).trans (min_le_min_left 1 (by nlinarith))
  have hexp := indDist.expect_mono hpoint
  have hsum : indDist.expect (fun k => (if G t < maxRelDensity (R k) then (1 : ℝ) else 0) + B) =
      indDist.prob (fun k => G t < maxRelDensity (R k)) + B := by
    rw [FinDist.prob_eq_expect_ite]; unfold FinDist.expect
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, indDist.sum_w_eq_one, one_mul]
  linarith

/-- Dual CDF tail form: `p_ind ≤ G t + min 1 (8 * qFO ^ 2 * t)`. -/
theorem ind_dbRel_hit_tail_dual_prob_le (indDist : FinDist K)
    (R : K → X → BitVec m → Prop) [∀ k, DecidableRel (R k)]
    (steps : (k : K) → List (InterleavedStep X Z m (R k)))
    (qFO : ℕ) (hq : ∀ k, interleavedQueryCount (steps k) ≤ qFO)
    {init : QState (X × BitVec m × Z × DB X m)}
    (hinit_zero : ∀ k, dbRelProj (R k) init = 0) (hinit_norm : ‖init‖ ≤ 1)
    (G : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hTail : indDist.prob (fun k => t < maxRelDensity (R k)) ≤ G t) :
    indDist.expect (fun k => measProb (dbRelProj (R k)) (runInterleaved (steps k) init)) ≤
      G t + min 1 (8 * (qFO : ℝ) ^ 2 * t) :=
  ind_dbRel_hit_tail_prob_le indDist R steps qFO hq hinit_zero hinit_norm (fun _ => t) (G t) ht hTail

/-- **Per-input tail bound** (no supremum over `X`) for states supported on DBs of size `≤ qFO`. -/
theorem ind_dbRel_split_per_input_tail_prob_le (indDist : FinDist K)
    (R : K → X → BitVec m → Prop) [∀ k, DecidableRel (R k)]
    (t : ℝ) (G : ℝ → ℝ) (hGt : 0 ≤ G t)
    (hPerInput : ∀ x : X, indDist.prob (fun k => t < relDensity (R k) x) ≤ G t)
    {qFO : ℕ} {ψ : QState (X × BitVec m × Z × DB X m)} (hsupp : dbSupportLe qFO ψ)
    (hψ : ‖ψ‖ ≤ 1) :
    indDist.expect (fun k => measProb (dbRelProj (R k)) ψ) ≤
      (qFO : ℝ) * G t + indDist.expect (fun k =>
        measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ) := by
  have hpoint : ∀ k : K, measProb (dbRelProj (R k)) ψ ≤
      measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ +
      measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ := fun k => by
    unfold measProb; simp only [QState.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨x, y, z, D⟩ _ => ?_
    change ‖if dbHasRel (R k) D then ψ (x, y, z, D) else 0‖ ^ 2 ≤
      ‖if dbHasRel (fun x y => t < relDensity (R k) x) D then ψ (x, y, z, D) else 0‖ ^ 2 +
      ‖if dbHasRel (fun x y => R k x y ∧ relDensity (R k) x ≤ t) D then ψ (x, y, z, D) else 0‖ ^ 2
    by_cases hR : dbHasRel (R k) D
    · rcases hR with ⟨x', y', hx', hRx⟩
      by_cases hhi : t < relDensity (R k) x'
      · simp only [show dbHasRel (R k) D from ⟨x', y', hx', hRx⟩,
          show dbHasRel (fun x y => t < relDensity (R k) x) D from ⟨x', y', hx', hhi⟩, ↓reduceIte]
        linarith [sq_nonneg ‖if dbHasRel (fun x y => R k x y ∧ relDensity (R k) x ≤ t) D
          then ψ (x, y, z, D) else 0‖]
      · simp only [show dbHasRel (R k) D from ⟨x', y', hx', hRx⟩,
          show dbHasRel (fun x y => R k x y ∧ relDensity (R k) x ≤ t) D from
            ⟨x', y', hx', hRx, not_lt.mp hhi⟩, ↓reduceIte]
        linarith [sq_nonneg ‖if dbHasRel (fun x y => t < relDensity (R k) x) D
          then ψ (x, y, z, D) else 0‖]
    · simp only [hR, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]; positivity
  have hhigh : indDist.expect (fun k =>
      measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ) ≤ (qFO : ℝ) * G t := by
    unfold FinDist.expect measProb; simp_rw [QState.norm_sq_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ s, ∑ k : K, indDist.w k *
            ‖if dbHasRel (fun x y => t < relDensity (R k) x) s.2.2.2 then ψ s else 0‖ ^ 2
        ≤ ∑ s, ‖ψ s‖ ^ 2 * ((qFO : ℝ) * G t) := Finset.sum_le_sum fun ⟨x, y, z, D⟩ _ => by
          by_cases hsz : qFO < dbSize D
          · simp [hsupp x y z D hsz]
          · refine (Finset.sum_le_sum (g := fun k => ‖ψ (x, y, z, D)‖ ^ 2 *
                ∑ x'' ∈ Finset.univ.filter (fun x' : X => (D x').isSome),
                  if t < relDensity (R k) x'' then indDist.w k else 0) fun k _ => ?_).trans ?_
            · by_cases hhi : dbHasRel (fun x y => t < relDensity (R k) x) D
              · rcases hhi with ⟨x', y', hx', hgt⟩
                have hmem : x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome) := by
                  simp [hx']
                have hge := Finset.single_le_sum
                  (f := fun x'' => if t < relDensity (R k) x'' then indDist.w k else 0)
                  (fun _ _ => by split_ifs; exact indDist.w_nonneg k; exact le_rfl) hmem
                simp only [show dbHasRel (fun x y => t < relDensity (R k) x) D from
                  ⟨x', y', hx', hgt⟩, ↓reduceIte]
                have h1 : indDist.w k ≤ ∑ x'' ∈ Finset.univ.filter
                  (fun x' : X => (D x').isSome), if t < relDensity (R k) x'' then indDist.w k else 0 := by
                  simpa [hgt] using hge
                nlinarith [sq_nonneg ‖ψ (x, y, z, D)‖]
              · simp only [hhi, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
                exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by
                  split_ifs; exact indDist.w_nonneg k; exact le_rfl)
            · rw [← Finset.mul_sum, Finset.sum_comm]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              calc ∑ x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome),
                      indDist.prob (fun k => t < relDensity (R k) x')
                  ≤ ∑ _x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome), G t :=
                    Finset.sum_le_sum fun x' _ => hPerInput x'
                _ = (dbSize D : ℝ) * G t := by simp [dbSize, Finset.sum_const]
                _ ≤ (qFO : ℝ) * G t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hsz)) hGt
      _ = ‖ψ‖ ^ 2 * ((qFO : ℝ) * G t) := by rw [← Finset.sum_mul, QState.norm_sq_eq]
      _ ≤ (qFO : ℝ) * G t := by
          nlinarith [show ‖ψ‖ ^ 2 ≤ 1 by nlinarith [hψ, norm_nonneg ψ],
            mul_nonneg (Nat.cast_nonneg qFO) hGt]
  have hmono := indDist.expect_mono hpoint
  have hadd : indDist.expect (fun k =>
      measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ +
      measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ) =
    indDist.expect (fun k => measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ) +
    indDist.expect (fun k => measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ) := by
    unfold FinDist.expect; simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

/-- **Key-independent `M-FFP-NG` tail bound:** `p_ind ≤ t + min 1 (8 * qFO ^ 2 * G t)`. -/
theorem ind_mFfpNg_tail_prob_le {PubData SecData KeyIdx Msg Rand State : Type*}
    [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}
    (Gm : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (R : PubData × SecData → X → BitVec m → Prop) [∀ ps, DecidableRel (R ps)]
    (steps : Fin (qD + 1) → (ps : PubData × SecData) → List (InterleavedStep X Z m (R ps)))
    (qFO : ℕ) (hq : ∀ i ps, interleavedQueryCount (steps i ps) ≤ qFO)
    (init : Fin (qD + 1) → QState (X × BitVec m × Z × DB X m))
    (hinit_zero : ∀ i ps, dbRelProj (R ps) (init i) = 0) (hinit_norm : ∀ i, ‖init i‖ ≤ 1)
    (hdom : ∀ i ps, measProb (mFfpNgCheckProj Gm B.readCandidate ps.1 ps.2) (B.run ps.1 i) ≤
      measProb (dbRelProj (R ps)) (runInterleaved (steps i ps) (init i)))
    (G : ℝ → ℝ) (t : ℝ) (hGt : 0 ≤ G t)
    (hTail : Gm.indDist.prob (fun ps => G t < maxRelDensity (R ps)) ≤ t) :
    mFfpNgGameIndProb Gm B ≤ t + min 1 (8 * (qFO : ℝ) ^ 2 * G t) := by
  unfold mFfpNgGameIndProb; rw [div_le_iff₀ (by positivity)]
  calc ∑ i : Fin (qD + 1), mFfpNgStopProbAt Gm B Gm.indDist i
      ≤ ∑ _i : Fin (qD + 1), (t + min 1 (8 * (qFO : ℝ) ^ 2 * G t)) :=
        Finset.sum_le_sum fun i _ => (Gm.indDist.expect_mono (hdom i)).trans
          (ind_dbRel_hit_tail_prob_le Gm.indDist R (steps i) qFO (hq i)
            (hinit_zero i) (hinit_norm i) G t hGt hTail)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring

/-- **End-to-end linear failure-reduction capstone (HHM22 Thm. 10 + interleaved CO).** -/
theorem recorded_hybrid_le_mFfpNg_tail {ι PubData SecData KeyIdx Msg Rand State : Type*}
    [Fintype ι] [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}
    (C : RecordedHybridChain ι qD)
    (Gm : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    {δStar : ℝ} (hδ : 0 ≤ δStar) (L : StoppingSimLink Gm B C.roundFailProb δStar)
    (R : PubData × SecData → X → BitVec m → Prop) [∀ ps, DecidableRel (R ps)]
    (steps : Fin (qD + 1) → (ps : PubData × SecData) → List (InterleavedStep X Z m (R ps)))
    (qFO : ℕ) (hq : ∀ i ps, interleavedQueryCount (steps i ps) ≤ qFO)
    (init : Fin (qD + 1) → QState (X × BitVec m × Z × DB X m))
    (hinit_zero : ∀ i ps, dbRelProj (R ps) (init i) = 0) (hinit_norm : ∀ i, ‖init i‖ ≤ 1)
    (hdom : ∀ i ps, measProb (mFfpNgCheckProj Gm B.readCandidate ps.1 ps.2) (B.run ps.1 i) ≤
      measProb (dbRelProj (R ps)) (runInterleaved (steps i ps) (init i)))
    (G : ℝ → ℝ) (t : ℝ) (hGt : 0 ≤ G t)
    (hTail : Gm.indDist.prob (fun ps => G t < maxRelDensity (R ps)) ≤ t) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv Gm B +
        ((qD : ℝ) + 1) * (t + min 1 (8 * (qFO : ℝ) ^ 2 * G t)) := by
  nlinarith [recorded_hybrid_le_mFfpNg_add_ind C hδ L,
    ind_mFfpNg_tail_prob_le Gm B R steps qFO hq init hinit_zero hinit_norm hdom G t hGt hTail,
    show (0 : ℝ) ≤ (qD : ℝ) + 1 by positivity]

end KeyIndTail

end Xiphos.QROM
