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

## What is here

* **Linear recorded-sector hybrid split**: `linear_recorded_round_diff_le`,
  `RecordedHybridChain`, `hybrid_step_recorded_prob_le`, `hybrid_telescope_recorded_prob_le`, and
  `hybrid_telescope_nat_prob_le` bound the hybrid gap linearly by `∑ i, ‖F_i ψ_i‖ ^ 2` with no
  square-root loss, using `IsProj.pythagoras` on frozen record registers (`slotProj`,
  `PreservesSlot`, `writeSlotUnitary`).
* **One-check multi-key `M-FFP-NG` game**: `MFfpNgAdv` carries only public data (no `SecData`
  parameter or field syntactically). `MFfpNgGame`, `mFfpNgGameCorrProb`, `mFfpNgGameIndProb`,
  `mFfpNgDistAdv`, and `mFfpNgBitGuessAdv` support `ffp_stop_adv_corr_eq`,
  `ffp_corr_le_dist_adv_add_ind`, `ffp_corr_le_ng_add_ind`, `sum_ffp_le_dist_adv_add_ind`, and
  `sum_ffp_le_ng_add_ind`.
* **Interleaved compressed-oracle hit bound**: `ctrlDBOp`, `diagDBOp`, `InterleavedStep`,
  `dbRel_hit_interleaved_prob_le`, `dbRel_hit_interleaved_min_prob_le`, and
  `dbRel_hit_interleaved_density_prob_le` generalize `CompressedOracle.dbRel_hit_prob_le` to
  arbitrary DB-controlled and DB-diagonal contractions interleaved between `compO` queries.
* **Key-independent failure tail**: `ind_dbRel_hit_tail_prob_le`,
  `ind_dbRel_hit_tail_dual_prob_le`, `ind_mFfpNg_tail_prob_le`,
  `ind_dbRel_split_per_input_tail_prob_le`, and the combined bound
  `recorded_hybrid_le_mFfpNg_tail`.

## Scope

Every theorem in this module is proved from first principles on top of `Hilbert` and
`CompressedOracle`. Concrete live-database instantiation of `RecordedHybridChain` and
`StoppingSimLink` for Xiphos's `LiveClosureFoResidual.hFfpLive` is left to the downstream live
module.
-/

namespace Xiphos.QROM

open scoped InnerProductSpace

/-! ## Finite probability distributions and operator helpers -/

/-- A discrete probability distribution on a finite type `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- Probability mass function assigning a weight to each outcome. -/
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
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp [Finset.sum_const]

/-- Point-mass distribution concentrated at `a₀`. -/
def dirac [DecidableEq α] (a₀ : α) : FinDist α where
  w a := if a = a₀ then 1 else 0
  w_nonneg a := by split_ifs <;> norm_num
  sum_w_eq_one := by simp

/-- Expectation `∑ a, μ.w a * f a` of a real-valued function under `μ`. -/
def expect (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ a : α, μ.w a * f a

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
    μ.prob E = μ.expect (fun a => if E a then 1 else 0) := by
  unfold prob expect; refine Finset.sum_congr rfl fun a _ => by by_cases h : E a <;> simp [h]

/-- Every event probability is nonnegative. -/
theorem prob_nonneg (μ : FinDist α) (E : α → Prop) [DecidablePred E] : 0 ≤ μ.prob E :=
  Finset.sum_nonneg fun a _ => by split_ifs; exact μ.w_nonneg a; exact le_rfl

/-- Every event probability is at most `1`. -/
theorem prob_le_one (μ : FinDist α) (E : α → Prop) [DecidablePred E] : μ.prob E ≤ 1 := by
  rw [prob_eq_expect_ite]; exact μ.expect_le_const fun a => by split_ifs <;> norm_num

/-- Expectation over `dirac a₀` evaluates `f` at `a₀`. -/
@[simp] theorem expect_dirac [DecidableEq α] (a₀ : α) (f : α → ℝ) :
    (dirac a₀).expect f = f a₀ := by
  simp [expect, dirac]

end FinDist

/-- Any two reals in `[0, p]` differ by at most `p`. -/
private theorem abs_sub_le_of_mem_Icc {a b p : ℝ} (ha0 : 0 ≤ a) (hap : a ≤ p)
    (hb0 : 0 ≤ b) (hbp : b ≤ p) : |a - b| ≤ p :=
  abs_le.mpr ⟨by linarith, by linarith⟩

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

section RecordedSector

variable {ι : Type*} [Fintype ι]

/-- **Linear recorded-sector round split.** If `R_X` and `R_S` agree on `ψ - F ψ`, map `ψ` into
the post-round sector `G` via `G (R_X ψ) = R_X (F ψ)` and `G (R_S ψ) = R_S (F ψ)`, and both the
suffix `U` and final projector `P` commute with the orthogonal projector `G`, then the two
branches differ by at most `measProb F ψ = ‖F ψ‖ ^ 2` with no square-root loss. -/
theorem linear_recorded_round_diff_le
    {R_X R_S U P F G : QState ι →ₗ[ℂ] QState ι}
    (hG : IsProj G) (hP : IsProj P)
    (hPG : CommutesWith P G) (hUG : CommutesWith U G)
    (hRX_le : IsContraction R_X) (hRS_le : IsContraction R_S) (hU_le : IsContraction U)
    (ψ : QState ι)
    (hGX : G (R_X ψ) = R_X (F ψ)) (hGS : G (R_S ψ) = R_S (F ψ))
    (hagree : R_X (ψ - F ψ) = R_S (ψ - F ψ)) :
    |measProb P (U (R_X ψ)) - measProb P (U (R_S ψ))| ≤ measProb F ψ := by
  -- Split each final state orthogonally by `G` using `IsProj.pythagoras`.
  have hsplit : ∀ (R : QState ι →ₗ[ℂ] QState ι), G (R ψ) = R (F ψ) →
      measProb P (U (R ψ)) = measProb P (U (R (F ψ))) + measProb P (U (R (ψ - F ψ))) := by
    intro R hGR
    have h1 : G (P (U (R ψ))) = P (U (R (F ψ))) := by rw [← hPG, ← hUG, hGR]
    have h2 : P (U (R ψ)) - G (P (U (R ψ))) = P (U (R (ψ - F ψ))) := by
      rw [h1, ← map_sub, ← map_sub, ← map_sub]
    have hpy := hG.pythagoras (P (U (R ψ)))
    rw [h2, h1] at hpy; exact hpy
  -- The good sectors `(I - F) ψ` cancel identically; both bad sectors lie in `[0, ‖F ψ‖ ^ 2]`.
  have hdiff : measProb P (U (R_X ψ)) - measProb P (U (R_S ψ)) =
      measProb P (U (R_X (F ψ))) - measProb P (U (R_S (F ψ))) := by
    rw [hsplit R_X hGX, hsplit R_S hGS, hagree]; ring
  have hbound : ∀ (R : QState ι →ₗ[ℂ] QState ι), IsContraction R →
      measProb P (U (R (F ψ))) ≤ measProb F ψ := fun R hR =>
    ((hP.isContraction.comp (hU_le.comp hR)).norm_sq_le (F ψ))
  rw [hdiff]
  exact abs_sub_le_of_mem_Icc (measProb_nonneg _ _) (hbound R_X hRX_le)
    (measProb_nonneg _ _) (hbound R_S hRS_le)

/-- Unitary specialization of `linear_recorded_round_diff_le` with global intertwining `G ∘ R =
R ∘ F` and global agreement on `I - F`. -/
theorem linear_recorded_round_diff_le_of_unitary
    {R_X R_S U P F G : QState ι →ₗ[ℂ] QState ι}
    (hG : IsProj G) (hP : IsProj P)
    (hPG : CommutesWith P G) (hUG : CommutesWith U G)
    (hRX : IsUnitary R_X) (hRS : IsUnitary R_S) (hU : IsUnitary U)
    (hGX : ∀ v, G (R_X v) = R_X (F v)) (hGS : ∀ v, G (R_S v) = R_S (F v))
    (hagree : ∀ v, R_X (v - F v) = R_S (v - F v)) (ψ : QState ι) :
    |measProb P (U (R_X ψ)) - measProb P (U (R_S ψ))| ≤ measProb F ψ :=
  linear_recorded_round_diff_le hG hP hPG hUG hRX.isContraction hRS.isContraction
    hU.isContraction ψ (hGX ψ) (hGS ψ) (hagree ψ)

/-- When `R_S` is unitary and intertwines `F` into `G`, measuring `G` after `R_S` has the exact
same failure probability as measuring `F` before `R_S`. -/
theorem linear_recorded_round_fail_prob_eq
    {R_S F G : QState ι →ₗ[ℂ] QState ι} (hRS : IsUnitary R_S)
    {ψ : QState ι} (hGS : G (R_S ψ) = R_S (F ψ)) :
    measProb G (R_S ψ) = measProb F ψ := by
  unfold measProb; rw [hGS, hRS.norm_sq_eq]

end RecordedSector

/-! ### Frozen record-slot helpers on `Rest × (Fin qD → Option Rec)` -/

section FrozenSlot

variable {Rest Rec : Type*} {qD : ℕ}

/-- Orthogonal projector checking `pred` on frozen record slot `k`. -/
def slotProj (k : Fin qD) (pred : Option Rec → Prop) [DecidablePred pred] :
    QState (Rest × (Fin qD → Option Rec)) →ₗ[ℂ] QState (Rest × (Fin qD → Option Rec)) :=
  coordProj {t | pred (t.2 k)}

/-- `slotProj k pred` is an orthogonal projector. -/
theorem slotProj_isProj [Fintype Rest] [Fintype Rec] (k : Fin qD)
    (pred : Option Rec → Prop) [DecidablePred pred] :
    IsProj (slotProj (Rest := Rest) k pred) :=
  coordProj_isProj _

/-- An operator preserves slot `k` if its output at `(s, rec)` depends only on amplitudes whose
`k`-th record slot equals `rec k`. -/
def PreservesSlot (k : Fin qD)
    (T : QState (Rest × (Fin qD → Option Rec)) →ₗ[ℂ] QState (Rest × (Fin qD → Option Rec))) :
    Prop :=
  ∀ (ψ φ : QState (Rest × (Fin qD → Option Rec))) (s : Rest) (rec : Fin qD → Option Rec),
    (∀ s' rec', rec' k = rec k → ψ (s', rec') = φ (s', rec')) → T ψ (s, rec) = T φ (s, rec)

/-- Any operator that preserves slot `k` commutes with every `slotProj k pred`. -/
theorem commutesWith_slotProj_of_preservesSlot (k : Fin qD)
    (pred : Option Rec → Prop) [DecidablePred pred]
    {T : QState (Rest × (Fin qD → Option Rec)) →ₗ[ℂ] QState (Rest × (Fin qD → Option Rec))}
    (hT : PreservesSlot k T) : CommutesWith T (slotProj k pred) := by
  intro ψ; ext ⟨s, rec⟩
  by_cases hp : pred (rec k)
  · simp only [slotProj, coordProj_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
    exact hT _ _ s rec fun s' rec' heq => by simp [heq, hp]
  · simp only [slotProj, coordProj_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
    have h0 : T (coordProj {t | pred (t.2 k)} ψ) (s, rec) = T 0 (s, rec) :=
      hT _ 0 s rec fun s' rec' heq => by simp [heq, hp]
    simpa using h0

/-- Involutive unitary writing `f s` into frozen slot `k` by swapping `none ↔ some (f s)`. -/
def writeSlotUnitary [DecidableEq Rec] (k : Fin qD) (f : Rest → Rec) :
    QState (Rest × (Fin qD → Option Rec)) →ₗ[ℂ] QState (Rest × (Fin qD → Option Rec)) where
  toFun ψ := WithLp.toLp 2 fun t =>
    ψ (t.1, Function.update t.2 k (Equiv.swap none (some (f t.1)) (t.2 k)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `writeSlotUnitary k f` is unitary on `QState (Rest × (Fin qD → Option Rec))`. -/
theorem writeSlotUnitary_isUnitary [Fintype Rest] [Fintype Rec] [DecidableEq Rec]
    (k : Fin qD) (f : Rest → Rec) : IsUnitary (writeSlotUnitary k f) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  let g : Rest × (Fin qD → Option Rec) → Rest × (Fin qD → Option Rec) :=
    fun t => (t.1, Function.update t.2 k (Equiv.swap none (some (f t.1)) (t.2 k)))
  have hinv : Function.Involutive g := fun ⟨s, rec⟩ => by
    simp [g, Function.update_self, Function.update_idem, Equiv.swap_apply_self]
  exact Fintype.sum_equiv ⟨g, g, hinv, hinv⟩ _ _ fun _ => rfl

/-- Lift a predicate on `Rec` to `Option Rec`, returning `False` on `none`. -/
def optSomePred {Rec : Type*} (pred : Rec → Prop) : Option Rec → Prop
  | none => False
  | some r => pred r

/-- Decidability of `optSomePred pred`. -/
instance instDecidablePredOptSomePred {Rec : Type*} (pred : Rec → Prop) [DecidablePred pred] :
    DecidablePred (optSomePred pred)
  | none => isFalse id
  | some r => inferInstanceAs (Decidable (pred r))

/-- On states whose slot `k` is uninitialized (`none`), `writeSlotUnitary k f` intertwines the
pre-write projector onto `pred (f s)` into the post-write projector `slotProj k (optSomePred pred)`. -/
theorem slotProj_writeSlotUnitary_of_none [DecidableEq Rec] (k : Fin qD) (f : Rest → Rec)
    (pred : Rec → Prop) [DecidablePred pred]
    (ψ : QState (Rest × (Fin qD → Option Rec)))
    (hnone : ∀ s rec, rec k ≠ none → ψ (s, rec) = 0) :
    slotProj k (optSomePred pred) (writeSlotUnitary k f ψ) =
      writeSlotUnitary k f (coordProj {t | pred (f t.1)} ψ) := by
  ext ⟨s, rec⟩
  cases hrec : rec k with
  | none =>
    have hne : Function.update rec k (some (f s)) k ≠ none := by simp
    have hz : ψ (s, Function.update rec k (some (f s))) = 0 := hnone s _ hne
    change (if optSomePred pred (rec k) then
        ψ (s, Function.update rec k (Equiv.swap none (some (f s)) (rec k))) else 0) =
      (if pred (f s) then
        ψ (s, Function.update rec k (Equiv.swap none (some (f s)) (rec k))) else 0)
    rw [hrec, Equiv.swap_apply_left]
    simp [optSomePred, hz]
  | some r =>
    change (if optSomePred pred (rec k) then
        ψ (s, Function.update rec k (Equiv.swap none (some (f s)) (rec k))) else 0) =
      (if pred (f s) then
        ψ (s, Function.update rec k (Equiv.swap none (some (f s)) (rec k))) else 0)
    rw [hrec]
    by_cases hrf : r = f s
    · subst hrf
      by_cases hp : pred (f s) <;> simp [optSomePred, hp]
    · have hsw : Equiv.swap (none : Option Rec) (some (f s)) (some r) = some r :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (fun h => hrf (Option.some.inj h))
      have hne : Function.update rec k (some r) k ≠ none := by simp
      have hz : ψ (s, Function.update rec k (some r)) = 0 := hnone s _ hne
      rw [hsw, hz]
      simp

end FrozenSlot

/-! ### `qD`-round recorded hybrid chain and telescoping -/

/-- A `qD`-round hybrid chain comparing secret-dependent round operators `R_X i` against
secret-free simulator round operators `R_S i` that write matching frozen failure records. -/
structure RecordedHybridChain (ι : Type*) [Fintype ι] (qD : ℕ) where
  /-- Initial quantum state before round `0`. -/
  init : QState ι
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
  /-- `outProj` does not mix the frozen failure sector of any round `i`. -/
  outProj_comm_failPost : ∀ i, CommutesWith outProj (failPost i)
  /-- `postFinal` does not mix the frozen failure sector of any round `i`. -/
  postFinal_comm_failPost : ∀ i, CommutesWith postFinal (failPost i)
  /-- Later pre-round steps preserve every earlier frozen failure sector `failPost i`. -/
  preStep_comm_failPost : ∀ i j : Fin qD, i.val < j.val → CommutesWith (preStep j) (failPost i)
  /-- Later real round operators preserve every earlier frozen failure sector `failPost i`. -/
  R_X_comm_failPost : ∀ i j : Fin qD, i.val < j.val → CommutesWith (R_X j) (failPost i)
  /-- On every state, `R_X i` maps `failPre i` into `failPost i`. -/
  failPost_R_X : ∀ i ψ, failPost i (R_X i ψ) = R_X i (failPre i ψ)
  /-- On every state, `R_S i` maps `failPre i` into `failPost i`. -/
  failPost_R_S : ∀ i ψ, failPost i (R_S i ψ) = R_S i (failPre i ψ)
  /-- `R_X i` and `R_S i` agree identically outside `failPre i`. -/
  round_agree : ∀ i ψ, R_X i (ψ - failPre i ψ) = R_S i (ψ - failPre i ψ)

namespace RecordedHybridChain

variable {ι : Type*} [Fintype ι] {qD : ℕ} (C : RecordedHybridChain ι qD)

/-- Secret-free state immediately before round `n` (after running `R_S` for rounds `0..n-1`).
Notice that `C.R_X` does not appear anywhere in this definition. -/
def simStateBeforeAux : (n : ℕ) → n ≤ qD → QState ι
  | 0, _ => C.init
  | n + 1, hn => C.R_S ⟨n, hn⟩ (C.preStep ⟨n, hn⟩ (simStateBeforeAux n (Nat.le_of_succ_le hn)))

/-- Secret-free state right before applying round `i` (after `C.preStep i`). -/
def simStateAt (i : Fin qD) : QState ι :=
  C.preStep i (C.simStateBeforeAux i.val (Nat.le_of_lt i.isLt))

/-- Per-round failure probability `p_i := ‖F_i ψ_i‖ ^ 2` evaluated on the secret-free state. -/
noncomputable def roundFailProb (i : Fin qD) : ℝ :=
  measProb (C.failPre i) (C.simStateAt i)

/-- Every `roundFailProb i` is nonnegative. -/
theorem roundFailProb_nonneg (i : Fin qD) : 0 ≤ C.roundFailProb i :=
  measProb_nonneg _ _

/-- Apply rounds `start, start + 1, ..., qD - 1` using `R_X` (after round `start`'s input). -/
def realTailFrom : (start : ℕ) → start ≤ qD → (QState ι →ₗ[ℂ] QState ι)
  | start, _hstart =>
      if hlt : start < qD then
        (realTailFrom (start + 1) hlt).comp
          ((C.R_X ⟨start, hlt⟩).comp (C.preStep ⟨start, hlt⟩))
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

/-- **Linear per-round hybrid step.** Consecutive hybrids `k` and `k + 1` differ by at most
`roundFailProb k` (exact factor `1`, no square-root loss). -/
theorem hybrid_step_recorded_prob_le (k : Fin qD) :
    |C.hybridProb k.castSucc - C.hybridProb k.succ| ≤ C.roundFailProb k := by
  have hklt : k.val < qD := k.isLt
  have h0 : C.hybridStateAt k.castSucc =
      C.realTailFrom (k.val + 1) hklt (C.R_X k (C.simStateAt k)) := by
    unfold hybridStateAt simStateAt
    simp only [Fin.val_castSucc]
    rw [realTailFrom, dite_eq_left hklt]; rfl
  have h1 : C.hybridStateAt k.succ =
      C.realTailFrom (k.val + 1) hklt (C.R_S k (C.simStateAt k)) := by
    change C.realTailFrom (k.val + 1) hklt (C.simStateBeforeAux (k.val + 1) hklt) = _
    rfl
  unfold hybridProb roundFailProb
  rw [h0, h1]
  exact linear_recorded_round_diff_le (C.failPost_isProj k) C.outProj_isProj
    (C.outProj_comm_failPost k)
    (C.realTailFrom_comm_failPost k (k.val + 1) hklt (Nat.lt_succ_self _))
    (C.R_X_contr k) (C.R_S_contr k) (C.realTailFrom_contr (k.val + 1) hklt)
    (C.simStateAt k) (C.failPost_R_X k _) (C.failPost_R_S k _) (C.round_agree k _)

/-- **Full `ℕ`-recursive linear hybrid telescoping.** For every `n ≤ qD`, the gap between hybrid
`0` and hybrid `n` is at most `∑ i < n, roundFailProb i`. -/
theorem hybrid_telescope_nat_prob_le : ∀ (n : ℕ) (hn : n ≤ qD),
    |C.hybridProb ⟨0, Nat.zero_lt_succ qD⟩ - C.hybridProb ⟨n, Nat.lt_succ_of_le hn⟩| ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin qD => i.val < n), C.roundFailProb i
  | 0, _ => by simp
  | n + 1, hn => by
    have ih := hybrid_telescope_nat_prob_le n (Nat.le_of_succ_le hn)
    have hstep := C.hybrid_step_recorded_prob_le ⟨n, hn⟩
    have hstep' : |C.hybridProb ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ -
        C.hybridProb ⟨n + 1, Nat.lt_succ_of_le hn⟩| ≤ C.roundFailProb ⟨n, hn⟩ := hstep
    have hfilt : Finset.univ.filter (fun i : Fin qD => i.val < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter fun i : Fin qD => i.val < n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    have htri := abs_sub_le (C.hybridProb ⟨0, Nat.zero_lt_succ qD⟩)
      (C.hybridProb ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩)
      (C.hybridProb ⟨n + 1, Nat.lt_succ_of_le hn⟩)
    linarith

/-- **Full `qD`-round linear hybrid telescoping.** Bounds the gap between the all-real chain
(`hybridProb 0`) and the all-simulated chain (`hybridProb (Fin.last qD)`) by
`∑ i : Fin qD, C.roundFailProb i` with no square-root loss. -/
theorem hybrid_telescope_recorded_prob_le :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      ∑ i : Fin qD, C.roundFailProb i := by
  have h := C.hybrid_telescope_nat_prob_le qD (le_refl qD)
  have hall : Finset.univ.filter (fun i : Fin qD => i.val < qD) = Finset.univ := by
    ext i; simp
  rw [hall] at h; exact h

end RecordedHybridChain

/-! ## HHM22 one-check multi-key `M-FFP-NG` game (Fig. 15 and Thm. 10) -/

/-- A single candidate `(idx, msg, rand)` submitted by a one-check `M-FFP-NG` adversary to the
terminal failure-checking oracle. -/
structure FfpCandidate (KeyIdx Msg Rand : Type*) where
  /-- Diversified public-key index. -/
  idx : KeyIdx
  /-- Candidate plaintext message. -/
  msg : Msg
  /-- Recorded FO encryption randomness `r = D_FO(msg, pkh_idx)`. -/
  rand : Rand

/-- A one-check multi-key `M-FFP-NG` adversary (`B`) receives **only** `PubData` and a uniform
random stopping index `I : Fin (qD + 1)`. Secret key material (`SecData`) does not appear anywhere
in this type's parameters or fields. -/
structure MFfpNgAdv (PubData KeyIdx Msg Rand State : Type*) [Fintype State] (qD : ℕ) where
  /-- Output quantum state given public data and stopping index `I : Fin (qD + 1)`. -/
  run : PubData → Fin (qD + 1) → QState State
  /-- Every stopping run produces a sub-normalized (or unit-norm) state. -/
  run_norm_le : ∀ pub i, ‖run pub i‖ ≤ 1
  /-- Classical readout extracting an optional failure candidate from the final register. -/
  readCandidate : State → Option (FfpCandidate KeyIdx Msg Rand)

/-- Abstract one-check multi-key `M-FFP-NG` game parameterizing the correlated key distribution
`corrDist`, the independent key distribution `indDist`, and the terminal failure predicate
`failCheck`. -/
structure MFfpNgGame (PubData SecData KeyIdx Msg Rand : Type*)
    [Fintype PubData] [Fintype SecData] where
  /-- Joint distribution of correlated `(pub, sec)` (real key `K_0`). -/
  corrDist : FinDist (PubData × SecData)
  /-- Distribution of `(pub, sec')` with independent key `K_1`. -/
  indDist : FinDist (PubData × SecData)
  /-- Terminal single-check decryption-failure predicate evaluated inside the game. -/
  failCheck : PubData → SecData → FfpCandidate KeyIdx Msg Rand → Bool

section MFFPNGGame

variable {PubData SecData KeyIdx Msg Rand State : Type*}
  [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}

/-- Boolean predicate testing whether an optional candidate triggers `G.failCheck pub sec`. -/
def mFfpNgFailOpt (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (pub : PubData) (sec : SecData) : Option (FfpCandidate KeyIdx Msg Rand) → Bool
  | none => false
  | some c => G.failCheck pub sec c

/-- Orthogonal projector onto adversary output states whose extracted candidate fails
`G.failCheck pub sec`. -/
def mFfpNgCheckProj (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (readCandidate : State → Option (FfpCandidate KeyIdx Msg Rand))
    (pub : PubData) (sec : SecData) :
    QState State →ₗ[ℂ] QState State :=
  coordProj {s : State | mFfpNgFailOpt G pub sec (readCandidate s) = true}

/-- `mFfpNgCheckProj` is an orthogonal projector. -/
theorem mFfpNgCheckProj_isProj (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (readCandidate : State → Option (FfpCandidate KeyIdx Msg Rand))
    (pub : PubData) (sec : SecData) :
    IsProj (mFfpNgCheckProj G readCandidate pub sec) :=
  coordProj_isProj _

/-- Acceptance probability of `B` in game `G` at fixed stopping index `i` under key distribution
`dist`. -/
noncomputable def mFfpNgStopProbAt (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (dist : FinDist (PubData × SecData)) (i : Fin (qD + 1)) : ℝ :=
  dist.expect fun ps =>
    measProb (mFfpNgCheckProj G B.readCandidate ps.1 ps.2) (B.run ps.1 i)

/-- Every `mFfpNgStopProbAt` lies in `[0, 1]`. -/
theorem mFfpNgStopProbAt_nonneg (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (dist : FinDist (PubData × SecData)) (i : Fin (qD + 1)) :
    0 ≤ mFfpNgStopProbAt G B dist i :=
  dist.expect_nonneg fun _ => measProb_nonneg _ _

/-- Every `mFfpNgStopProbAt` is at most `1`. -/
theorem mFfpNgStopProbAt_le_one (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (dist : FinDist (PubData × SecData)) (i : Fin (qD + 1)) :
    mFfpNgStopProbAt G B dist i ≤ 1 :=
  dist.expect_le_const fun ps =>
    measProb_le_one (mFfpNgCheckProj_isProj G B.readCandidate ps.1 ps.2) (B.run_norm_le ps.1 i)

/-- Overall acceptance probability `p_corr` of `B` under correlated key `K_0` with uniform random
stopping index `I : Fin (qD + 1)`. -/
noncomputable def mFfpNgGameCorrProb (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : ℝ :=
  (∑ i : Fin (qD + 1), mFfpNgStopProbAt G B G.corrDist i) / ((qD : ℝ) + 1)

/-- Overall acceptance probability `p_ind` of `B` under independent key `K_1` with uniform random
stopping index `I : Fin (qD + 1)`. -/
noncomputable def mFfpNgGameIndProb (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : ℝ :=
  (∑ i : Fin (qD + 1), mFfpNgStopProbAt G B G.indDist i) / ((qD : ℝ) + 1)

/-- Symmetric distinguishing advantage `|p_corr - p_ind|` between `K_0` and `K_1`. -/
noncomputable def mFfpNgDistAdv (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : ℝ :=
  |mFfpNgGameCorrProb G B - mFfpNgGameIndProb G B|

/-- Bit-guessing success probability `(p_corr + (1 - p_ind)) / 2` for distinguishing correlated
`K_0` (`b = false`) from independent `K_1` (`b = true`). -/
noncomputable def mFfpNgBitGuessProb (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : ℝ :=
  (mFfpNgGameCorrProb G B + (1 - mFfpNgGameIndProb G B)) / 2

/-- Standard bit-guessing `M-FFP-NG` advantage `|Pr[win] - 1 / 2|`. -/
noncomputable def mFfpNgBitGuessAdv (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : ℝ :=
  |mFfpNgBitGuessProb G B - 1 / 2|

/-- Exact factor-of-2 relation between distinguishing and bit-guessing `M-FFP-NG` advantages. -/
theorem mFfpNgBitGuessAdv_eq_half_dist (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) :
    mFfpNgBitGuessAdv G B = mFfpNgDistAdv G B / 2 := by
  unfold mFfpNgBitGuessAdv mFfpNgBitGuessProb mFfpNgDistAdv
  rw [show (mFfpNgGameCorrProb G B + (1 - mFfpNgGameIndProb G B)) / 2 - 1 / 2 =
      (mFfpNgGameCorrProb G B - mFfpNgGameIndProb G B) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `mFfpNgDistAdv` is nonnegative. -/
theorem mFfpNgDistAdv_nonneg (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : 0 ≤ mFfpNgDistAdv G B :=
  abs_nonneg _

/-- `mFfpNgBitGuessAdv` is nonnegative. -/
theorem mFfpNgBitGuessAdv_nonneg (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) : 0 ≤ mFfpNgBitGuessAdv G B :=
  abs_nonneg _

/-- Non-vacuity: when `failCheck` never fires under `corrDist`, `p_corr = 0`. -/
theorem mFfpNgGameCorrProb_eq_zero_of_correct (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (hcorr : ∀ pub sec c, G.failCheck pub sec c = false) :
    mFfpNgGameCorrProb G B = 0 := by
  have hz : ∀ i, mFfpNgStopProbAt G B G.corrDist i = 0 := fun i => by
    unfold mFfpNgStopProbAt FinDist.expect
    refine Finset.sum_eq_zero fun ps _ => ?_
    have hp : mFfpNgCheckProj G B.readCandidate ps.1 ps.2 (B.run ps.1 i) = 0 := by
      ext s; simp only [mFfpNgCheckProj, coordProj_apply, Set.mem_ofPred_eq]
      cases B.readCandidate s <;> simp [mFfpNgFailOpt, hcorr]
    simp [measProb, hp]
  simp [mFfpNgGameCorrProb, hz]

/-- Non-vacuity: identical correlated and independent distributions yield zero advantage. -/
theorem mFfpNgDistAdv_eq_zero_of_same_dist (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) (h : G.corrDist = G.indDist) :
    mFfpNgDistAdv G B = 0 := by
  simp [mFfpNgDistAdv, mFfpNgGameCorrProb, mFfpNgGameIndProb, h]

/-- Non-vacuity: when `failCheck` always returns `true` and `B` always outputs `some c₀`,
`p_corr = 1`. -/
theorem mFfpNgGameCorrProb_eq_one_of_always_fail (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (c₀ : FfpCandidate KeyIdx Msg Rand)
    (hfail : ∀ pub sec c, G.failCheck pub sec c = true) :
    let B : MFfpNgAdv PubData KeyIdx Msg Rand Unit qD :=
      { run := fun _ _ => QState.basis ()
        run_norm_le := fun _ _ => (QState.norm_basis ()).le
        readCandidate := fun _ => some c₀ }
    mFfpNgGameCorrProb G B = 1 := by
  intro B
  have hone : ∀ i : Fin (qD + 1), mFfpNgStopProbAt G B G.corrDist i = 1 := fun i => by
    unfold mFfpNgStopProbAt
    have h1 : ∀ ps : PubData × SecData,
        measProb (mFfpNgCheckProj G B.readCandidate ps.1 ps.2) (B.run ps.1 i) = 1 := fun ps => by
      have hfix : mFfpNgCheckProj G B.readCandidate ps.1 ps.2 (B.run ps.1 i) = B.run ps.1 i := by
        ext s; simp [mFfpNgCheckProj, mFfpNgFailOpt, B, hfail]
      simp [measProb, hfix, B, QState.norm_basis]
    simp_rw [h1]; exact G.corrDist.expect_const 1
  unfold mFfpNgGameCorrProb
  have hpos : (0 : ℝ) < (qD : ℝ) + 1 := by positivity
  simp_rw [hone]; simp [Finset.sum_const, div_self hpos.ne']

/-- Link between a `qD`-round simulation with per-round failure probabilities `p i`, honest
challenge failure probability `δStar`, and a one-check stopping adversary `B` running with
uniform random stopping index `I : Fin (qD + 1)`. -/
structure StoppingSimLink (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (p : Fin qD → ℝ) (δStar : ℝ) where
  /-- Stopping at `I = i.castSucc` (for `i < qD`) checks extracted `(j, u, r)` with prob `p i`. -/
  stop_round_eq : ∀ i : Fin qD, mFfpNgStopProbAt G B G.corrDist i.castSucc = p i
  /-- Stopping at `I = Fin.last qD` checks the honest challenge `(j*, m*, r*)` with prob `δStar`. -/
  stop_last_eq : mFfpNgStopProbAt G B G.corrDist (Fin.last qD) = δStar

/-- **HHM22 stopping-index identity.** Under uniform `I : Fin (qD + 1)`, the correlated-game
acceptance probability is exactly `(δ_* + ∑ i, p_i) / (qD + 1)`. -/
theorem ffp_stop_adv_corr_eq {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {p : Fin qD → ℝ} {δStar : ℝ}
    (L : StoppingSimLink G B p δStar) :
    mFfpNgGameCorrProb G B = (δStar + ∑ i : Fin qD, p i) / ((qD : ℝ) + 1) := by
  unfold mFfpNgGameCorrProb
  rw [Fin.sum_univ_castSucc]
  simp_rw [L.stop_round_eq, L.stop_last_eq]
  ring

/-- **Exact factor-1 correlated-vs-independent bound** for symmetric distinguishing advantage
`mFfpNgDistAdv G B = |p_corr - p_ind|`. -/
theorem ffp_corr_le_dist_adv_add_ind (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) :
    mFfpNgGameCorrProb G B ≤ mFfpNgDistAdv G B + mFfpNgGameIndProb G B := by
  unfold mFfpNgDistAdv
  linarith [le_abs_self (mFfpNgGameCorrProb G B - mFfpNgGameIndProb G B)]

/-- **Exact factor-2 correlated-vs-independent bound** for standard bit-guessing advantage
`mFfpNgBitGuessAdv G B = |Pr[win] - 1 / 2|`. -/
theorem ffp_corr_le_ng_add_ind (G : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD) :
    mFfpNgGameCorrProb G B ≤ 2 * mFfpNgBitGuessAdv G B + mFfpNgGameIndProb G B := by
  rw [mFfpNgBitGuessAdv_eq_half_dist]
  linarith [ffp_corr_le_dist_adv_add_ind G B]

/-- **HHM22 Thm. 10 failure-sum bound (factor 1, distinguishing advantage).** -/
theorem sum_ffp_le_dist_adv_add_ind {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {p : Fin qD → ℝ} {δStar : ℝ}
    (L : StoppingSimLink G B p δStar) :
    δStar + ∑ i : Fin qD, p i ≤
      ((qD : ℝ) + 1) * mFfpNgDistAdv G B + ((qD : ℝ) + 1) * mFfpNgGameIndProb G B := by
  have hpos : (0 : ℝ) < (qD : ℝ) + 1 := by positivity
  have hle := ffp_corr_le_dist_adv_add_ind G B
  rw [ffp_stop_adv_corr_eq L, div_le_iff₀ hpos] at hle
  linarith

/-- **HHM22 Thm. 10 failure-sum bound (factor 2, bit-guessing advantage).** -/
theorem sum_ffp_le_ng_add_ind {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {p : Fin qD → ℝ} {δStar : ℝ}
    (L : StoppingSimLink G B p δStar) :
    δStar + ∑ i : Fin qD, p i ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv G B + ((qD : ℝ) + 1) * mFfpNgGameIndProb G B := by
  rw [mFfpNgBitGuessAdv_eq_half_dist]
  linarith [sum_ffp_le_dist_adv_add_ind L]

/-- **Combined recorded-hybrid to `M-FFP-NG` bound (no square-root loss).** Chains
`RecordedHybridChain.hybrid_telescope_recorded_prob_le` with `sum_ffp_le_ng_add_ind`. -/
theorem recorded_hybrid_le_mFfpNg_add_ind {ι : Type*} [Fintype ι]
    (C : RecordedHybridChain ι qD)
    {G : MFfpNgGame PubData SecData KeyIdx Msg Rand}
    {B : MFfpNgAdv PubData KeyIdx Msg Rand State qD} {δStar : ℝ} (hδ : 0 ≤ δStar)
    (L : StoppingSimLink G B C.roundFailProb δStar) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv G B + ((qD : ℝ) + 1) * mFfpNgGameIndProb G B := by
  linarith [C.hybrid_telescope_recorded_prob_le, sum_ffp_le_ng_add_ind L]

end MFFPNGGame

/-! ## Interleaved compressed-oracle DB-relation hit bound -/

section InterleavedDB

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}

/-- A DB-controlled linear operator applying `U D` to `(x, y, z)` while leaving `D` fixed.
Subsumes `liftAdvOp`, every DB-diagonal unitary or projector, and classical oracle readouts
that depend on `D` without mutating `D`. -/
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

/-- Helper reindexing `X × BitVec m × Z × DB X m` with `DB X m` on the outside. -/
private def dbOuterEquiv : (X × BitVec m × Z × DB X m) ≃ DB X m × (X × BitVec m × Z) where
  toFun t := (t.2.2.2, (t.1, t.2.1, t.2.2.1))
  invFun p := (p.2.1, p.2.2.1, p.2.2.2, p.1)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- `ctrlDBOp U` is unitary whenever every fiber operator `U D` is unitary. -/
theorem ctrlDBOp_isUnitary
    {U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))}
    (hU : ∀ D, IsUnitary (U D)) : IsUnitary (ctrlDBOp U) := fun ψ φ => by
  simp only [QState.inner_eq_sum]
  rw [Fintype.sum_equiv (dbOuterEquiv (X := X) (Z := Z) (m := m)) _
        (fun p => starRingEnd ℂ (ctrlDBOp U ψ (p.2.1, p.2.2.1, p.2.2.2, p.1)) *
          ctrlDBOp U φ (p.2.1, p.2.2.1, p.2.2.2, p.1)) (fun ⟨_, _, _, _⟩ => rfl),
      Fintype.sum_equiv (dbOuterEquiv (X := X) (Z := Z) (m := m)) _
        (fun p => starRingEnd ℂ (ψ (p.2.1, p.2.2.1, p.2.2.2, p.1)) *
          φ (p.2.1, p.2.2.1, p.2.2.2, p.1)) (fun ⟨_, _, _, _⟩ => rfl),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun D _ => ?_
  simpa [QState.inner_eq_sum, ctrlDBOp] using
    hU D (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
         (WithLp.toLp 2 fun s => φ (s.1, s.2.1, s.2.2, D))

/-- `ctrlDBOp U` is a contraction whenever every fiber operator `U D` is a contraction. -/
theorem ctrlDBOp_isContraction
    {U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))}
    (hU : ∀ D, IsContraction (U D)) : IsContraction (ctrlDBOp U) := fun ψ => by
  have hsq : ‖ctrlDBOp U ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq,
      Fintype.sum_equiv (dbOuterEquiv (X := X) (Z := Z) (m := m)) _
        (fun p => ‖ctrlDBOp U ψ (p.2.1, p.2.2.1, p.2.2.2, p.1)‖ ^ 2) (fun ⟨_, _, _, _⟩ => rfl),
      Fintype.sum_equiv (dbOuterEquiv (X := X) (Z := Z) (m := m)) _
        (fun p => ‖ψ (p.2.1, p.2.2.1, p.2.2.2, p.1)‖ ^ 2) (fun ⟨_, _, _, _⟩ => rfl),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun D _ => ?_
    simpa [QState.norm_sq_eq, ctrlDBOp] using
      (hU D).norm_sq_le (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D))
  nlinarith [norm_nonneg (ctrlDBOp U ψ), norm_nonneg ψ]

omit [Fintype X] [DecidableEq X] [Fintype Z] in
/-- Every `ctrlDBOp U` commutes with every database-predicate projector `dbPropProj P`. -/
theorem ctrlDBOp_comm_dbPropProj (P : DB X m → Prop) [DecidablePred P]
    (U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    CommutesWith (dbPropProj P) (ctrlDBOp U) := fun ψ => by
  ext ⟨x, y, z, D⟩
  change (if P D then U D (WithLp.toLp 2 fun s => ψ (s.1, s.2.1, s.2.2, D)) (x, y, z) else 0) =
    U D (WithLp.toLp 2 fun s => if P D then ψ (s.1, s.2.1, s.2.2, D) else 0) (x, y, z)
  by_cases hD : P D
  · simp [hD]
  · simp only [hD, ↓reduceIte]
    rw [show (WithLp.toLp 2 fun _s : X × BitVec m × Z => (0 : ℂ)) = 0 from rfl, map_zero]; rfl

omit [DecidableEq X] [Fintype Z] in
/-- Every `ctrlDBOp U` commutes with `dbRelProj R`. -/
theorem ctrlDBOp_comm_dbRelProj (R : X → BitVec m → Prop) [DecidableRel R]
    (U : DB X m → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))) :
    CommutesWith (dbRelProj R) (ctrlDBOp U) :=
  ctrlDBOp_comm_dbPropProj (dbHasRel R) U

/-- A computational-basis diagonal operator multiplying each amplitude `t` by `phase t`. -/
def diagDBOp (phase : X × BitVec m × Z × DB X m → ℂ) :
    QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m) where
  toFun ψ := WithLp.toLp 2 fun t => phase t * ψ t
  map_add' ψ φ := by ext t; simp [mul_add]
  map_smul' c ψ := by ext t; simp [mul_left_comm]

/-- `diagDBOp phase` is unitary when every entry has unit modulus. -/
theorem diagDBOp_isUnitary {phase : X × BitVec m × Z × DB X m → ℂ}
    (hphase : ∀ t, ‖phase t‖ = 1) : IsUnitary (diagDBOp phase) := fun ψ φ => by
  simp only [QState.inner_eq_sum, diagDBOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : starRingEnd ℂ (phase t) * phase t = 1 := by
    rw [Complex.conj_mul', hphase t]; norm_num
  linear_combination (starRingEnd ℂ (ψ t) * φ t) * h1

/-- `diagDBOp phase` is a contraction when every entry satisfies `‖phase t‖ ≤ 1`. -/
theorem diagDBOp_isContraction {phase : X × BitVec m × Z × DB X m → ℂ}
    (hphase : ∀ t, ‖phase t‖ ≤ 1) : IsContraction (diagDBOp phase) := fun ψ => by
  have hsq : ‖diagDBOp phase ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq]
    refine Finset.sum_le_sum fun t _ => ?_
    change ‖phase t * ψ t‖ ^ 2 ≤ ‖ψ t‖ ^ 2
    rw [norm_mul, mul_pow]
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

omit [DecidableEq X] [Fintype Z] in
/-- Every `diagDBOp phase` commutes with `dbRelProj R`. -/
theorem diagDBOp_comm_dbRelProj (R : X → BitVec m → Prop) [DecidableRel R]
    (phase : X × BitVec m × Z × DB X m → ℂ) :
    CommutesWith (dbRelProj R) (diagDBOp phase) :=
  diagDBOp_comm_dbPropProj (dbHasRel R) phase

/-- One step of an interleaved compressed-oracle execution: either a `compO m` query or a
contraction commuting with `dbRelProj R` (such as `liftAdvOp`, `ctrlDBOp`, `diagDBOp`, or
`dbPropProj`). -/
inductive InterleavedStep (X Z : Type*) [Fintype X] [DecidableEq X] [Fintype Z] (m : ℕ)
    (R : X → BitVec m → Prop) [DecidableRel R] where
  /-- One compressed-oracle query `compO m`. -/
  | oracleQuery
  /-- One contraction `V` commuting with `dbRelProj R`. -/
  | commOp (V : QState (X × BitVec m × Z × DB X m) →ₗ[ℂ] QState (X × BitVec m × Z × DB X m))
      (hV : IsContraction V) (hcomm : CommutesWith (dbRelProj R) V)

/-- Count the number of `oracleQuery` (`compO m`) steps in an interleaved schedule. -/
def interleavedQueryCount {R : X → BitVec m → Prop} [DecidableRel R] :
    List (InterleavedStep X Z m R) → ℕ
  | [] => 0
  | .oracleQuery :: rest => interleavedQueryCount rest + 1
  | .commOp _ _ _ :: rest => interleavedQueryCount rest

/-- Execute an interleaved schedule left-to-right on initial state `init`. -/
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
  | cons s rest ih =>
    cases s with
    | oracleQuery =>
      exact (ih _).trans ((compO_isUnitary m).norm_eq ψ).le
    | commOp V hV _ =>
      exact (ih _).trans (hV ψ)

/-- Amplitude induction for `dbRelProj R` across arbitrary interleaved `compO` and DB-diagonal
/ adversary-local contractions. -/
theorem norm_dbRelProj_runInterleaved_le {R : X → BitVec m → Prop} [DecidableRel R]
    (Γ_R : ℕ) (hΓ : ∀ x : X, (Finset.univ.filter (R x)).card ≤ Γ_R)
    (steps : List (InterleavedStep X Z m R)) (ψ : QState (X × BitVec m × Z × DB X m)) :
    ‖dbRelProj R (runInterleaved steps ψ)‖ ≤
      ‖dbRelProj R ψ‖ +
        2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) *
          Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
  induction steps generalizing ψ with
  | nil => simp [runInterleaved, interleavedQueryCount]
  | cons s rest ih =>
    cases s with
    | oracleQuery =>
      have h1 := ih (compO m ψ)
      rw [(compO_isUnitary m).norm_eq] at h1
      have hstep : ‖dbRelProj R (compO m ψ)‖ ≤
          ‖dbRelProj R ψ‖ + 2 * Real.sqrt 2 * Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) * ‖ψ‖ := by
        have hcomm := commutator_extract_error_bound R Γ_R hΓ ψ
        have htri : ‖dbRelProj R (compO m ψ)‖ ≤
            ‖compO m (dbRelProj R ψ)‖ +
              ‖dbRelProj R (compO m ψ) - compO m (dbRelProj R ψ)‖ := by
          calc ‖dbRelProj R (compO m ψ)‖
              = ‖compO m (dbRelProj R ψ) +
                  (dbRelProj R (compO m ψ) - compO m (dbRelProj R ψ))‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [(compO_isUnitary m).norm_eq] at htri
        linarith
      simp only [runInterleaved, interleavedQueryCount, Nat.cast_add, Nat.cast_one]
      linarith
    | commOp V hV hcomm =>
      set c : ℝ := 2 * Real.sqrt 2 * (interleavedQueryCount rest : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))
      have hc : 0 ≤ c := by positivity
      have h1 : ‖dbRelProj R (runInterleaved rest (V ψ))‖ ≤
          ‖dbRelProj R (V ψ)‖ + c * ‖V ψ‖ := ih (V ψ)
      have h2 : ‖dbRelProj R (V ψ)‖ ≤ ‖dbRelProj R ψ‖ := by
        rw [hcomm ψ]; exact hV _
      have h3 : c * ‖V ψ‖ ≤ c * ‖ψ‖ := mul_le_mul_of_nonneg_left (hV ψ) hc
      change ‖dbRelProj R (runInterleaved rest (V ψ))‖ ≤ ‖dbRelProj R ψ‖ + c * ‖ψ‖
      linarith

omit [DecidableEq X] [Fintype Z] in
/-- Any state supported on `emptyDB` has zero projection onto `dbRelProj R`. -/
theorem dbRelProj_eq_zero_of_dbSupportLe_zero {R : X → BitVec m → Prop} [DecidableRel R]
    {ψ : QState (X × BitVec m × Z × DB X m)} (hψ : dbSupportLe 0 ψ) :
    dbRelProj R ψ = 0 := by
  ext ⟨x, y, z, D⟩
  by_cases hR : dbHasRel R D
  · rcases hR with ⟨x', y', hx', _⟩
    have hpos : 0 < dbSize D := Finset.card_pos.mpr ⟨x', by simp [hx']⟩
    change (if dbHasRel R D then ψ (x, y, z, D) else 0) = 0
    simp [hpos |> hψ x y z D]
  · change (if dbHasRel R D then ψ (x, y, z, D) else 0) = 0; simp [hR]

/-- **Interleaved compressed-oracle DB-relation hit bound.** Generalizes
`CompressedOracle.dbRel_hit_prob_le` to arbitrary DB-diagonal, DB-controlled, and
adversary-local contractions interleaved between `compO m` calls. -/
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
      2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) *
        Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ)) :=
    hle.trans (by nlinarith)
  unfold measProb
  calc ‖dbRelProj R (runInterleaved steps init)‖ ^ 2
      ≤ (2 * Real.sqrt 2 * (interleavedQueryCount steps : ℝ) *
          Real.sqrt ((Γ_R : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle' 2
    _ = 8 * (interleavedQueryCount steps : ℝ) ^ 2 * ((Γ_R : ℝ) / (2 ^ m : ℝ)) := by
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

/-- Maximum fiber cardinality `max_x |{y | R x y}|` of relation `R` (`0` when `X` is empty). -/
def maxRelFiberCard (R : X → BitVec m → Prop) [DecidableRel R] : ℕ :=
  Finset.univ.sup fun x : X => (Finset.univ.filter (R x)).card

/-- Maximum fiber density `max_x relDensity R x` of relation `R`. -/
noncomputable def maxRelDensity (R : X → BitVec m → Prop) [DecidableRel R] : ℝ :=
  (maxRelFiberCard R : ℝ) / (2 ^ m : ℝ)

omit [DecidableEq X] in
/-- Every fiber of `R` has cardinality at most `maxRelFiberCard R`. -/
theorem card_filter_le_maxRelFiberCard (R : X → BitVec m → Prop) [DecidableRel R] (x : X) :
    (Finset.univ.filter (R x)).card ≤ maxRelFiberCard R :=
  Finset.le_sup (f := fun x : X => (Finset.univ.filter (R x)).card) (Finset.mem_univ x)

/-- Real-density version of `dbRel_hit_interleaved_min_prob_le`: no integer rounding needed. -/
theorem dbRel_hit_interleaved_density_prob_le {R : X → BitVec m → Prop} [DecidableRel R]
    {ε : ℝ} (hε : maxRelDensity R ≤ ε)
    (steps : List (InterleavedStep X Z m R))
    {init : QState (X × BitVec m × Z × DB X m)}
    (hinit_zero : dbRelProj R init = 0) (hinit_norm : ‖init‖ ≤ 1) :
    measProb (dbRelProj R) (runInterleaved steps init) ≤
      min 1 (8 * (interleavedQueryCount steps : ℝ) ^ 2 * ε) := by
  refine (dbRel_hit_interleaved_min_prob_le (maxRelFiberCard R)
    (card_filter_le_maxRelFiberCard R) steps hinit_zero hinit_norm).trans ?_
  refine min_le_min_left 1 ?_
  have hmul : 0 ≤ 8 * (interleavedQueryCount steps : ℝ) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_left hε hmul

/-- Convert a standard `QAlg` into an `InterleavedStep` list, demonstrating that
`dbRel_hit_interleaved_prob_le` strictly generalizes `CompressedOracle.dbRel_hit_prob_le`. -/
def qAlgToInterleavedAux {q : ℕ} (A : QAlg X (BitVec m) Z q)
    (R : X → BitVec m → Prop) [DecidableRel R] :
    (n : ℕ) → n ≤ q → List (InterleavedStep X Z m R)
  | 0, _ => [.commOp (liftAdvOp (A.step ⟨0, Nat.zero_lt_succ q⟩))
      (liftAdvOp_isUnitary (A.step_unitary _)).isContraction
      (fun ψ => liftAdvOp_comm_dbRelProj R _ ψ)]
  | n + 1, hn =>
      qAlgToInterleavedAux A R n (Nat.le_of_succ_le hn) ++
      [.oracleQuery,
       .commOp (liftAdvOp (A.step ⟨n + 1, Nat.lt_succ_of_le hn⟩))
         (liftAdvOp_isUnitary (A.step_unitary _)).isContraction
         (fun ψ => liftAdvOp_comm_dbRelProj R _ ψ)]

/-- `runInterleaved` is associative over list append. -/
theorem runInterleaved_append {R : X → BitVec m → Prop} [DecidableRel R]
    (s₁ s₂ : List (InterleavedStep X Z m R)) (ψ : QState (X × BitVec m × Z × DB X m)) :
    runInterleaved (s₁ ++ s₂) ψ = runInterleaved s₂ (runInterleaved s₁ ψ) := by
  induction s₁ generalizing ψ with
  | nil => rfl
  | cons s rest ih => cases s <;> exact ih _

/-- Running `qAlgToInterleavedAux A R k` reproduces `compStateBeforeQuery A k` identically. -/
theorem runInterleaved_qAlgToInterleavedAux {q : ℕ} (A : QAlg X (BitVec m) Z q)
    (R : X → BitVec m → Prop) [DecidableRel R] :
    ∀ (n : ℕ) (hn : n ≤ q),
      runInterleaved (qAlgToInterleavedAux A R n hn) (compInitState A) =
        purifiedStateAux A (compO m) (compInitState A) n hn
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [qAlgToInterleavedAux, runInterleaved_append,
      runInterleaved_qAlgToInterleavedAux A R n (Nat.le_of_succ_le hn),
      runInterleaved, purifiedStateAux]

end InterleavedDB

/-! ## Key-independent failure tail bounds -/

section KeyIndTail

variable {K X Z : Type*} [Fintype K] [Fintype X] [DecidableEq X] [Fintype Z] {m : ℕ}

/-- **Key-independent failure-density tail bound.** For any key distribution `indDist`, relation
family `R`, interleaved schedule family `steps k` with at most `qFO` queries, threshold `t ≥ 0`,
and tail bound `G` satisfying `indDist.prob (fun k => G t < maxRelDensity (R k)) ≤ t`,
the expected database-hit probability satisfies
`p_ind ≤ t + min 1 (8 * qFO ^ 2 * G t)`. -/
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
  have hpoint : ∀ k : K,
      measProb (dbRelProj (R k)) (runInterleaved (steps k) init) ≤
        (if G t < maxRelDensity (R k) then 1 else 0) + B := by
    intro k
    by_cases hbad : G t < maxRelDensity (R k)
    · simp only [hbad, ↓reduceIte]
      have h1 := measProb_le_one (dbRelProj_isProj (R k))
        ((norm_runInterleaved_le (steps k) init).trans hinit_norm)
      linarith
    · simp only [hbad, ↓reduceIte, zero_add]
      have hdens : maxRelDensity (R k) ≤ G t := not_lt.mp hbad
      have hstep := dbRel_hit_interleaved_density_prob_le hdens (steps k)
        (hinit_zero k) hinit_norm
      have hqle : (interleavedQueryCount (steps k) : ℝ) ≤ (qFO : ℝ) := Nat.cast_le.mpr (hq k)
      have hsq : (interleavedQueryCount (steps k) : ℝ) ^ 2 ≤ (qFO : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hqle 2
      exact hstep.trans (min_le_min_left 1 (by nlinarith))
  have hexp := indDist.expect_mono hpoint
  have hsum : indDist.expect (fun k => (if G t < maxRelDensity (R k) then (1 : ℝ) else 0) + B) =
      indDist.prob (fun k => G t < maxRelDensity (R k)) + B := by
    rw [FinDist.prob_eq_expect_ite]; unfold FinDist.expect
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; rw [← Finset.sum_mul, indDist.sum_w_eq_one, one_mul]
  linarith

/-- Dual CDF tail form: when `indDist.prob (fun k => t < maxRelDensity (R k)) ≤ G t` with `0 ≤ t`,
the expected database-hit probability satisfies `p_ind ≤ G t + min 1 (8 * qFO ^ 2 * t)`. -/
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
  ind_dbRel_hit_tail_prob_le indDist R steps qFO hq hinit_zero hinit_norm
    (fun _ => t) (G t) ht hTail

/-- **Per-input tail bound** (no supremum over `X`): for a fixed DB state `ψ` supported on
databases of size at most `qFO`, splitting `R k` at density threshold `t` yields
`E_k[measProb (dbRelProj (R k)) ψ] ≤ qFO * G t + E_k[measProb (dbRelProj (low k)) ψ]` whenever
every input satisfies `indDist.prob (fun k => t < relDensity (R k) x) ≤ G t`. -/
theorem ind_dbRel_split_per_input_tail_prob_le (indDist : FinDist K)
    (R : K → X → BitVec m → Prop) [∀ k, DecidableRel (R k)]
    (t : ℝ) (G : ℝ → ℝ) (hGt : 0 ≤ G t)
    (hPerInput : ∀ x : X, indDist.prob (fun k => t < relDensity (R k) x) ≤ G t)
    {qFO : ℕ} {ψ : QState (X × BitVec m × Z × DB X m)} (hsupp : dbSupportLe qFO ψ)
    (hψ : ‖ψ‖ ≤ 1) :
    indDist.expect (fun k => measProb (dbRelProj (R k)) ψ) ≤
      (qFO : ℝ) * G t +
      indDist.expect (fun k =>
        measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ) := by
  have hpoint : ∀ k : K,
      measProb (dbRelProj (R k)) ψ ≤
        measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ +
        measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ := by
    intro k; unfold measProb; rw [QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨x, y, z, D⟩ _ => ?_
    change ‖if dbHasRel (R k) D then ψ (x, y, z, D) else 0‖ ^ 2 ≤
      ‖if dbHasRel (fun x y => t < relDensity (R k) x) D then ψ (x, y, z, D) else 0‖ ^ 2 +
      ‖if dbHasRel (fun x y => R k x y ∧ relDensity (R k) x ≤ t) D then ψ (x, y, z, D) else 0‖ ^ 2
    by_cases hR : dbHasRel (R k) D
    · rcases hR with ⟨x', y', hx', hRx⟩
      by_cases hhi : t < relDensity (R k) x'
      · have h1 : dbHasRel (fun x y => t < relDensity (R k) x) D := ⟨x', y', hx', hhi⟩
        simp only [show dbHasRel (R k) D from ⟨x', y', hx', hRx⟩, h1, ↓reduceIte]
        linarith [sq_nonneg ‖if dbHasRel (fun x y => R k x y ∧ relDensity (R k) x ≤ t) D
          then ψ (x, y, z, D) else 0‖]
      · have h2 : dbHasRel (fun x y => R k x y ∧ relDensity (R k) x ≤ t) D :=
          ⟨x', y', hx', hRx, not_lt.mp hhi⟩
        simp only [show dbHasRel (R k) D from ⟨x', y', hx', hRx⟩, h2, ↓reduceIte]
        linarith [sq_nonneg ‖if dbHasRel (fun x y => t < relDensity (R k) x) D
          then ψ (x, y, z, D) else 0‖]
    · simp only [hR, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  have hhigh : indDist.expect (fun k =>
      measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ) ≤ (qFO : ℝ) * G t := by
    unfold FinDist.expect measProb
    simp_rw [QState.norm_sq_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ s : X × BitVec m × Z × DB X m,
            ∑ k : K, indDist.w k *
              ‖if dbHasRel (fun x y => t < relDensity (R k) x) s.2.2.2 then ψ s else 0‖ ^ 2
        ≤ ∑ s : X × BitVec m × Z × DB X m, ‖ψ s‖ ^ 2 * ((qFO : ℝ) * G t) := by
          refine Finset.sum_le_sum fun ⟨x, y, z, D⟩ _ => ?_
          by_cases hsz : qFO < dbSize D
          · simp [hsupp x y z D hsz]
          · have hsz' : dbSize D ≤ qFO := not_lt.mp hsz
            have hterm : ∀ k : K,
                indDist.w k *
                  ‖if dbHasRel (fun x y => t < relDensity (R k) x) D then ψ (x, y, z, D) else 0‖ ^ 2 ≤
                ‖ψ (x, y, z, D)‖ ^ 2 *
                  ∑ x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome),
                    (if t < relDensity (R k) x' then indDist.w k else 0) := by
              intro k
              by_cases hhi : dbHasRel (fun x y => t < relDensity (R k) x) D
              · rcases hhi with ⟨x', y', hx', hgt⟩
                have hmem : x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome) := by
                  simp [hx']
                have h1 : indDist.w k ≤
                    ∑ x'' ∈ Finset.univ.filter (fun x' : X => (D x').isSome),
                      (if t < relDensity (R k) x'' then indDist.w k else 0) := by
                  have hge := Finset.single_le_sum
                    (f := fun x'' => if t < relDensity (R k) x'' then indDist.w k else 0)
                    (fun x'' _ => by split_ifs; exact indDist.w_nonneg k; exact le_rfl) hmem
                  simpa [hgt] using hge
                simp only [show dbHasRel (fun x y => t < relDensity (R k) x) D from
                  ⟨x', y', hx', hgt⟩, ↓reduceIte]
                nlinarith [sq_nonneg ‖ψ (x, y, z, D)‖]
              · simp only [hhi, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
                exact mul_nonneg (sq_nonneg _)
                  (Finset.sum_nonneg fun _ _ => by
                    split_ifs; exact indDist.w_nonneg k; exact le_rfl)
            refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            have hbound :
                ∑ x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome),
                  indDist.prob (fun k => t < relDensity (R k) x') ≤ (qFO : ℝ) * G t := by
              calc ∑ x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome),
                      indDist.prob (fun k => t < relDensity (R k) x')
                  ≤ ∑ _x' ∈ Finset.univ.filter (fun x' : X => (D x').isSome), G t :=
                    Finset.sum_le_sum fun x' _ => hPerInput x'
                _ = (dbSize D : ℝ) * G t := by simp [dbSize, Finset.sum_const]
                _ ≤ (qFO : ℝ) * G t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsz') hGt
            exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = ‖ψ‖ ^ 2 * ((qFO : ℝ) * G t) := by rw [← Finset.sum_mul, QState.norm_sq_eq]
      _ ≤ (qFO : ℝ) * G t := by
          have hsq : ‖ψ‖ ^ 2 ≤ 1 := by nlinarith [hψ, norm_nonneg ψ]
          have hGnn : 0 ≤ (qFO : ℝ) * G t := mul_nonneg (Nat.cast_nonneg _) hGt
          nlinarith
  have hmono := indDist.expect_mono hpoint
  have hadd : indDist.expect (fun k =>
      measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ +
      measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ) =
    indDist.expect (fun k => measProb (dbRelProj (fun x y => t < relDensity (R k) x)) ψ) +
    indDist.expect (fun k => measProb (dbRelProj (fun x y => R k x y ∧ relDensity (R k) x ≤ t)) ψ) := by
    unfold FinDist.expect; simp_rw [mul_add, Finset.sum_add_distrib]
  linarith

/-- **Key-independent `M-FFP-NG` tail bound.** When every stopping index `i : Fin (qD + 1)` of
`B` under independent keys `indDist` is dominated by a `≤ qFO`-query interleaved compressed-oracle
hit event for failure relation `R ps.2`, we have `p_ind ≤ t + min 1 (8 * qFO ^ 2 * G t)`. -/
theorem ind_mFfpNg_tail_prob_le {PubData SecData KeyIdx Msg Rand State : Type*}
    [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}
    (Gm : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    (R : PubData × SecData → X → BitVec m → Prop) [∀ ps, DecidableRel (R ps)]
    (steps : Fin (qD + 1) → (ps : PubData × SecData) → List (InterleavedStep X Z m (R ps)))
    (qFO : ℕ) (hq : ∀ i ps, interleavedQueryCount (steps i ps) ≤ qFO)
    (init : Fin (qD + 1) → QState (X × BitVec m × Z × DB X m))
    (hinit_zero : ∀ i ps, dbRelProj (R ps) (init i) = 0)
    (hinit_norm : ∀ i, ‖init i‖ ≤ 1)
    (hdom : ∀ i ps,
      measProb (mFfpNgCheckProj Gm B.readCandidate ps.1 ps.2) (B.run ps.1 i) ≤
        measProb (dbRelProj (R ps)) (runInterleaved (steps i ps) (init i)))
    (G : ℝ → ℝ) (t : ℝ) (hGt : 0 ≤ G t)
    (hTail : Gm.indDist.prob (fun ps => G t < maxRelDensity (R ps)) ≤ t) :
    mFfpNgGameIndProb Gm B ≤ t + min 1 (8 * (qFO : ℝ) ^ 2 * G t) := by
  have hstop : ∀ i : Fin (qD + 1),
      mFfpNgStopProbAt Gm B Gm.indDist i ≤ t + min 1 (8 * (qFO : ℝ) ^ 2 * G t) := fun i =>
    (Gm.indDist.expect_mono (hdom i)).trans
      (ind_dbRel_hit_tail_prob_le Gm.indDist R (steps i) qFO (hq i)
        (hinit_zero i) (hinit_norm i) G t hGt hTail)
  unfold mFfpNgGameIndProb
  have hpos : (0 : ℝ) < (qD : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  calc ∑ i : Fin (qD + 1), mFfpNgStopProbAt Gm B Gm.indDist i
      ≤ ∑ _i : Fin (qD + 1), (t + min 1 (8 * (qFO : ℝ) ^ 2 * G t)) :=
        Finset.sum_le_sum fun i _ => hstop i
    _ = (t + min 1 (8 * (qFO : ℝ) ^ 2 * G t)) * ((qD : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring

/-- **End-to-end linear failure-reduction capstone (HHM22 Thm. 10 + interleaved compressed
oracle).** Combines `RecordedHybridChain`, `StoppingSimLink`, and `ind_mFfpNg_tail_prob_le` with
no square-root loss. -/
theorem recorded_hybrid_le_mFfpNg_tail {ι PubData SecData KeyIdx Msg Rand State : Type*}
    [Fintype ι] [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}
    (C : RecordedHybridChain ι qD)
    (Gm : MFfpNgGame PubData SecData KeyIdx Msg Rand)
    (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)
    {δStar : ℝ} (hδ : 0 ≤ δStar)
    (L : StoppingSimLink Gm B C.roundFailProb δStar)
    (R : PubData × SecData → X → BitVec m → Prop) [∀ ps, DecidableRel (R ps)]
    (steps : Fin (qD + 1) → (ps : PubData × SecData) → List (InterleavedStep X Z m (R ps)))
    (qFO : ℕ) (hq : ∀ i ps, interleavedQueryCount (steps i ps) ≤ qFO)
    (init : Fin (qD + 1) → QState (X × BitVec m × Z × DB X m))
    (hinit_zero : ∀ i ps, dbRelProj (R ps) (init i) = 0)
    (hinit_norm : ∀ i, ‖init i‖ ≤ 1)
    (hdom : ∀ i ps,
      measProb (mFfpNgCheckProj Gm B.readCandidate ps.1 ps.2) (B.run ps.1 i) ≤
        measProb (dbRelProj (R ps)) (runInterleaved (steps i ps) (init i)))
    (G : ℝ → ℝ) (t : ℝ) (hGt : 0 ≤ G t)
    (hTail : Gm.indDist.prob (fun ps => G t < maxRelDensity (R ps)) ≤ t) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv Gm B +
        ((qD : ℝ) + 1) * (t + min 1 (8 * (qFO : ℝ) ^ 2 * G t)) := by
  have h1 := recorded_hybrid_le_mFfpNg_add_ind C hδ L
  have h2 := ind_mFfpNg_tail_prob_le Gm B R steps qFO hq init hinit_zero hinit_norm hdom G t hGt
    hTail
  have hqpos : (0 : ℝ) ≤ (qD : ℝ) + 1 := by positivity
  nlinarith

end KeyIndTail

end Xiphos.QROM
