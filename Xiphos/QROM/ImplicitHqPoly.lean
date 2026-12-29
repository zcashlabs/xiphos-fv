module

public import Xiphos.QROM.ImplicitHq
public import Xiphos.QROM.PolyOracle
public import Xiphos.QROM.Resampling
public import Xiphos.Kopis.CollWeight
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zhandry `2q`-Wise Polynomial Instantiation for `ImplicitHq` and `Resampling`–`CollWeight` Bridges

Connects `Xiphos.QROM.PolyOracle` directly to the secret-free Game 3 / Game 4 reductions of
`Xiphos.QROM.ImplicitHq` (`implG3StateRaw`, `probImplG3`, `implSampleRun`, `implGame34KeysDist`,
`implGame34CtDist`, and `implAeadIndCpaAdv`), and bridges `Xiphos.QROM.Resampling` with the
unconditional Kopis collision-weight bounds of `Xiphos.Kopis.CollWeight`.

## What is here

* `HasIndPolyStep` packages the degree bump of an oracle-dependent linear operator on `QState S`,
  with closure under composition, constant linear operators, and `involUnitary` operators that read
  the oracle table at a fixed point or `Fin n` tuple of points per basis state.
* `isIndPoly_mixedStateAtAux2` lifts `HasIndPolyStep` through `mixedStateAtAux2`, establishing exact
  `IsIndPoly` degrees in `implG3StateRaw` for 6 of the 7 auxiliary tables:
  - `H_div`: `2 * A.qRO .H_div`,
  - `H_fb`: `2 * A.qRO .H_fb`,
  - `H_ss`: `2 * A.qRO .H_ss`,
  - `H_KDF`: `2 * (A.qRO .H_KDF + qD)`,
  - `H_q`: `2 * (A.qRO .H_ss + qD)`,
  - `H_ct`: `2 * (A.qRO .H_ct + M * A.qRO .H_ss)`.
  (`H_pk` remains uniform because `pkHashNoCollPub` guards the expectation; `H_FO` is already
  compressed.)
* `implSampleRunPoly_eq` proves exact `PMF Bool` equality when replacing all 6 tables
  simultaneously by independent `KWiseUniform` distributions, yielding exact `0`-loss equalities
  `probImplG3_poly_eq`, `probImplG3_eq_poly_expect`, `implGame34KeysDistPoly_eq`,
  `implGame34CtDistPoly_eq`, `implAeadIndCpaAdvPoly_game_eq`, and the concrete
  `bitVecPolyOraclePMF` corollary `probImplG3_bitVecPolyOracle_eq`.
* `abs_pmf_tsum_sub_ite_mask_collWeight_le` and
  `kopis{768,1024}_resampling_collWeight_error_bound` combine `abs_pmf_tsum_sub_ite_mask_le` with
  `CollWeight`. These bounds concern shared-`A` key-and-message-averaged collision weight under
  uniform `A` and unseeded `cbdSecretPMF`; they do not discharge fixed-key seeded spreadness
  (`AdmissibleKeySeededSpreadAssumptionA4`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`native_decide`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security Xiphos.Kopis
open scoped ENNReal InnerProductSpace

/-! ## Local `Fintype` instances matching `InteractiveQROM` and `ImplicitHq` -/

local instance instFintypeDecapQueryIHQPoly (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

local instance instFintypeU12OutcomeIHQPoly (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Generic indicator-polynomial operator calculus -/

/-- Operator family `L : (α → Y) → (QState S →ₗ[ℂ] QState S)` increases indicator-polynomial degree
by at most `d` per application. -/
def HasIndPolyStep {α Y S : Type*} [Fintype α] [Fintype Y] [DecidableEq Y]
    (d : ℕ) (L : (α → Y) → (QState S →ₗ[ℂ] QState S)) : Prop :=
  ∀ (k : ℕ) (ψ : (α → Y) → QState S),
    (∀ s, IsIndPoly k (fun f => ψ f s)) →
    ∀ s, IsIndPoly (k + d) (fun f => L f (ψ f) s)

namespace HasIndPolyStep

variable {α Y S : Type*} [Fintype α] [Fintype Y] [DecidableEq Y]

/-- Monotonicity of `HasIndPolyStep` in the degree bump `d`. -/
theorem mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {L : (α → Y) → (QState S →ₗ[ℂ] QState S)}
    (hL : HasIndPolyStep d₁ L) : HasIndPolyStep d₂ L :=
  fun k ψ hψ s => (hL k ψ hψ s).mono (Nat.add_le_add_left h k)

/-- An oracle-independent linear operator has degree bump `0`. -/
theorem const [Fintype S] (U : QState S →ₗ[ℂ] QState S) :
    HasIndPolyStep (α := α) (Y := Y) 0 (fun _ => U) := by
  classical
  intro k ψ hψ s
  have hexp : ∀ f : α → Y, U (ψ f) s = ∑ s' : S, (U (QState.basis s') s) * ψ f s' := by
    intro f
    have hdecomp : ψ f = ∑ s' : S, ψ f s' • QState.basis s' := by
      ext u
      simp only [QState.basis, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, EuclideanSpace.single]
      rw [Finset.sum_eq_single u]
      · simp
      · intro t' _ ht'
        exact mul_eq_zero_of_right _ (by
          change (Pi.single t' (1 : ℂ) : S → ℂ) u = 0
          exact Pi.single_eq_of_ne (Ne.symm ht') _)
      · intro h; exact absurd (Finset.mem_univ u) h
    conv_lhs => rw [hdecomp, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simpa only [Nat.add_zero, hexp] using IsIndPoly.sum fun s' => IsIndPoly.smul _ (hψ s')

/-- Composing two operator families adds their degree bumps. -/
theorem comp {d₁ d₂ : ℕ} {L₁ L₂ : (α → Y) → (QState S →ₗ[ℂ] QState S)}
    (h₁ : HasIndPolyStep d₁ L₁) (h₂ : HasIndPolyStep d₂ L₂) :
    HasIndPolyStep (d₁ + d₂) (fun f => (L₁ f).comp (L₂ f)) := by
  intro k ψ hψ s
  rw [Nat.add_comm d₁ d₂, ← Nat.add_assoc]
  exact h₁ (k + d₂) (fun f => L₂ f (ψ f)) (h₂ k ψ hψ) s

/-- An `involUnitary` depending on `f` only through a single evaluation `f (pt s)` has degree bump
at most `1`. -/
theorem of_invol_eval1 (step : S → Y → S) (pt : S → α) :
    HasIndPolyStep (α := α) (Y := Y) 1 (fun f => involUnitary fun s => step s (f (pt s))) := by
  intro k ψ hψ s
  have hexp : ∀ f : α → Y,
      involUnitary (fun s' => step s' (f (pt s'))) (ψ f) s =
        ∑ v : Y, (if f (pt s) = v then (1 : ℂ) else 0) * ψ f (step s v) := by
    intro f
    rw [Finset.sum_eq_single (f (pt s))]
    · simp [involUnitary_apply]
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa only [hexp] using IsIndPoly.sum fun v => IsIndPoly.indicator_mul (pt s) v (hψ (step s v))

/-- Product of `n` point-evaluation indicators raises `IsIndPoly` degree by at most `n`. -/
private theorem prod_indicator_mul {n k : ℕ} (pts : Fin n → α) (vals : Fin n → Y)
    {F : (α → Y) → ℂ} (hF : IsIndPoly k F) :
    IsIndPoly (k + n) (fun f => (∏ i : Fin n, if f (pts i) = vals i then (1 : ℂ) else 0) * F f) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have hsplit : ∀ f : α → Y,
        (∏ i : Fin (n + 1), if f (pts i) = vals i then (1 : ℂ) else 0) * F f =
          (if f (pts 0) = vals 0 then (1 : ℂ) else 0) *
            ((∏ i : Fin n, if f (pts i.succ) = vals i.succ then (1 : ℂ) else 0) * F f) := by
      intro f; rw [Fin.prod_univ_succ]; ring
    simpa only [hsplit, Nat.add_succ] using
      IsIndPoly.indicator_mul (pts 0) (vals 0) (ih (fun i => pts i.succ) (fun i => vals i.succ))

/-- An `involUnitary` depending on `f` only through an `n`-tuple of evaluations
`fun i => f (pts s i)` has degree bump at most `n`. -/
theorem of_invol_eval_fin {n : ℕ} (step : S → (Fin n → Y) → S) (pts : S → Fin n → α) :
    HasIndPolyStep (α := α) (Y := Y) n
      (fun f => involUnitary fun s => step s (fun i => f (pts s i))) := by
  intro k ψ hψ s
  have hexp : ∀ f : α → Y,
      involUnitary (fun s' => step s' (fun i => f (pts s' i))) (ψ f) s =
        ∑ v : Fin n → Y, (∏ i : Fin n, if f (pts s i) = v i then (1 : ℂ) else 0) *
          ψ f (step s v) := by
    intro f
    rw [Finset.sum_eq_single (fun i => f (pts s i))]
    · simp [involUnitary_apply]
    · intro v _ hv
      have ⟨i, hi⟩ : ∃ i, f (pts s i) ≠ v i := by
        by_contra hall; push Not at hall; exact hv (funext fun i => (hall i).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa only [hexp] using IsIndPoly.sum fun v => prod_indicator_mul (pts s) v (hψ (step s v))

/-- An `involUnitary` whose transition reads `f` via a conditional single point (`none` skips `f`). -/
theorem of_invol_eval1_opt (step : S → Option Y → S) (pt? : S → Option α) :
    HasIndPolyStep (α := α) (Y := Y) 1
      (fun f => involUnitary fun s => step s ((pt? s).map f)) := by
  intro k ψ hψ s
  cases h : pt? s with
  | none =>
    have heq : (fun f : α → Y => involUnitary (fun s' => step s' ((pt? s').map f)) (ψ f) s) =
        fun f => ψ f (step s none) := by
      funext f; simp [involUnitary_apply, h]
    rw [heq]
    exact (hψ (step s none)).mono (Nat.le_succ k)
  | some x =>
    have hexp : ∀ f : α → Y,
        involUnitary (fun s' => step s' ((pt? s').map f)) (ψ f) s =
          ∑ v : Y, (if f x = v then (1 : ℂ) else 0) * ψ f (step s (some v)) := by
      intro f
      rw [Finset.sum_eq_single (f x)]
      · simp [involUnitary_apply, h]
      · intro v _ hv; simp [Ne.symm hv]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simpa only [hexp] using IsIndPoly.sum fun v => IsIndPoly.indicator_mul x v (hψ (step s (some v)))

end HasIndPolyStep

/-! ## Exact indicator-polynomial degrees for `implG3StateRaw` -/

section G3Degrees

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact list-sum degree of `mixedBlockOpAux2` with respect to an arbitrary oracle table `f`. -/
private theorem hasIndPolyStep_mixedBlockOpAux2_sum {α Y : Type*}
    [Fintype α] [Fintype Y] [DecidableEq Y]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : (α → Y) → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : (α → Y) → IOp (T := T) (m := m) (qD := qD) (W := W))
    (dStep : XiphosOracleId → ℕ)
    (hstep : ∀ j, HasIndPolyStep (dStep j) (fun f => mixedOracleStep2 xStar (H_rest f) (foOp f) (hssOp f) j))
    (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length),
      HasIndPolyStep ((((A.toInteractiveQAlg pv).sched r).take n).map dStep).sum
        (fun f => mixedBlockOpAux2 A pv xStar (H_rest f) (foOp f) (hssOp f) r n hn)
  | 0, _ => by
    simpa [mixedBlockOpAux2] using
      HasIndPolyStep.const (α := α) (Y := Y)
        (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r ⟨0, Nat.zero_lt_succ _⟩)))
  | n + 1, hn => by
    have hn' : n ≤ ((A.toInteractiveQAlg pv).sched r).length := Nat.le_of_succ_le hn
    have ih := hasIndPolyStep_mixedBlockOpAux2_sum A pv xStar H_rest foOp hssOp dStep hstep r n hn'
    have htake : ((A.toInteractiveQAlg pv).sched r).take (n + 1) =
        ((A.toInteractiveQAlg pv).sched r).take n ++ [((A.toInteractiveQAlg pv).sched r)[n]] :=
      List.take_succ_eq_append_getElem hn
    have hsum : ((((A.toInteractiveQAlg pv).sched r).take (n + 1)).map dStep).sum =
        dStep ((A.toInteractiveQAlg pv).sched r)[n] +
          ((((A.toInteractiveQAlg pv).sched r).take n).map dStep).sum := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm]
    rw [hsum]
    have hc1 := HasIndPolyStep.const (α := α) (Y := Y) (S := ImplBasis T m qD W)
      (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r
        ⟨n + 1, Nat.lt_succ_of_le hn⟩)))
    have hcomp := hc1.comp ((hstep ((A.toInteractiveQAlg pv).sched r)[n]).comp ih)
    simpa only [mixedBlockOpAux2, zero_add] using hcomp

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact total degree of `mixedStateAtAux2` over `r ≤ qD` blocks against a constant init state. -/
private theorem isIndPoly_mixedStateAtAux2 {α Y : Type*}
    [Fintype α] [Fintype Y] [DecidableEq Y]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : (α → Y) → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : (α → Y) → IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → (α → Y) → IOp (T := T) (m := m) (qD := qD) (W := W))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    (dStep : XiphosOracleId → ℕ) (dRec : ℕ)
    (hstep : ∀ j, HasIndPolyStep (dStep j) (fun f => mixedOracleStep2 xStar (H_rest f) (foOp f) (hssOp f) j))
    (hrec : ∀ r, HasIndPolyStep dRec (recOp r)) :
    ∀ (r : ℕ) (hr : r ≤ qD) (s : _),
      IsIndPoly (r * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r),
          (((A.toInteractiveQAlg pv).sched b).map dStep).sum)
        (fun f => mixedStateAtAux2 A pv xStar (H_rest f) (foOp f) (hssOp f)
          (fun r' => recOp r' f) init r hr s)
  | 0, _, s => by
    have hf : (univ.filter fun b : Fin (qD + 1) => b.val ≤ 0) = {⟨0, Nat.zero_lt_succ qD⟩} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hdeg : 0 * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ 0),
        (((A.toInteractiveQAlg pv).sched b).map dStep).sum =
        0 + (((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).map dStep).sum := by
      rw [hf, Finset.sum_singleton, zero_mul]
    rw [hdeg]
    have hb := hasIndPolyStep_mixedBlockOpAux2_sum A pv xStar H_rest foOp hssOp dStep hstep
      ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _)
    have htake : ((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).take
        ((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).length =
        (A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩ := List.take_length
    rw [htake] at hb
    exact hb 0 (fun _ => init) (fun s' => IsIndPoly.const (init s')) s
  | r + 1, hr, s => by
    have hr' : r ≤ qD := Nat.le_of_succ_le hr
    have ih := isIndPoly_mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init dStep dRec hstep hrec r hr'
    have hafter_rec := hrec ⟨r, hr⟩ _ _ ih
    have hb := hasIndPolyStep_mixedBlockOpAux2_sum A pv xStar H_rest foOp hssOp dStep hstep
      ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)
    have htake : ((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).take
        ((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length =
        (A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩ := List.take_length
    rw [htake] at hb
    have hset : (univ.filter fun b : Fin (qD + 1) => b.val ≤ r + 1) =
        insert ⟨r + 1, Nat.lt_succ_of_le hr⟩ (univ.filter fun b : Fin (qD + 1) => b.val ≤ r) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hdeg : (r + 1) * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r + 1),
        (((A.toInteractiveQAlg pv).sched b).map dStep).sum =
        (r * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ r),
          (((A.toInteractiveQAlg pv).sched b).map dStep).sum) + dRec +
          (((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).map dStep).sum := by
      rw [hset, Finset.sum_insert (by simp)]
      ring
    rw [hdeg]
    exact hb _ _ hafter_rec s

/-- Measurable probability of an `IsIndPoly q`-coordinate state under any fixed linear `P` has
`IsIndPoly (2 * q)`. -/
private theorem isIndPoly_measProb_of_coord {α Y S : Type*}
    [Fintype α] [Fintype Y] [DecidableEq Y] [Fintype S]
    {q : ℕ} (P : QState S →ₗ[ℂ] QState S) (ψ : (α → Y) → QState S)
    (hψ : ∀ s, IsIndPoly q (fun f => ψ f s)) :
    IsIndPoly (2 * q) (fun f => (measProb P (ψ f) : ℂ)) := by
  have hP : ∀ s, IsIndPoly q (fun f => P (ψ f) s) := by
    simpa only [Nat.add_zero] using HasIndPolyStep.const (α := α) (Y := Y) P q ψ hψ
  have hme : ∀ f, (measProb P (ψ f) : ℂ) =
      ∑ s : S, starRingEnd ℂ (P (ψ f) s) * P (ψ f) s := fun f => by
    unfold measProb
    rw [QState.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => by simpa using (Complex.conj_mul' (P (ψ f) s)).symm
  rw [show 2 * q = q + q by omega]
  simpa only [hme] using IsIndPoly.sum fun s => (hP s).conj.mul (hP s)

/-- Helper rewriting `∑ b, ((sched b).map (fun j => if j = i then d else 0)).sum = d * totalQueryCount sched i`. -/
private theorem sum_map_ite_eq_mul_count (sched : Fin (qD + 1) → List XiphosOracleId)
    (i : XiphosOracleId) (d : ℕ) :
    (∑ b : Fin (qD + 1), ((sched b).map fun j => if j = i then d else 0).sum) =
      d * totalQueryCount sched i := by
  have hlist : ∀ L : List XiphosOracleId,
      (L.map fun j => if j = i then d else 0).sum = d * L.count i := fun L => by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases h : a = i
      · subst h; simp [Nat.mul_succ, add_comm]
      · simp [h]
  simp_rw [hlist, ← Finset.mul_sum]; rfl

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] [DecidableEq W] in
/-- Constant `mixedOracleStep2` degree bound for a table that does not enter `foOp`, `hssOp`, or
`recOp` (`H_div` and `H_fb`). -/
private theorem hasIndPolyStep_multiXor_const {α : Type*} [Fintype α]
    (i : XiphosOracleId) (e : α ≃ xiphosQDom T i)
    (H_rest : (α → BitVec m) → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (hHi : i ≠ .H_FO)
    (hSelf : ∀ f, H_rest f ⟨i, hHi⟩ = fun x => f (e.symm x))
    (hOther : ∀ (j : XiphosOracleId) (hj : j ≠ .H_FO), j ≠ i → ∀ f₁ f₂, H_rest f₁ ⟨j, hj⟩ = H_rest f₂ ⟨j, hj⟩)
    (xStar : T.Msg × T.PkHash)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (hHssNe : i ≠ .H_ss)
    (j : XiphosOracleId) :
    HasIndPolyStep (if j = i then 1 else 0)
      (fun f => mixedOracleStep2 xStar (H_rest f) foOp hssOp j) := by
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceIte]
    let stepFn (x : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ := x
      (a, b, ((Function.update reg j ((reg j).1, (reg j).2 ^^^ v), w), rc), D)
    let pt (x : ImplBasis T m qD W) : α :=
      let ⟨_, _, ⟨⟨reg, _⟩, _⟩, _⟩ := x
      e.symm (reg j).1
    have heq : (fun f : α → BitVec m => mixedOracleStep2 xStar (H_rest f) foOp hssOp j) =
        fun f => involUnitary fun x : ImplBasis T m qD W => stepFn x (f (pt x)) := by
      funext f; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
      simp only [mixedOracleStep2, hHi, hHssNe, ↓reduceDIte, ↓reduceIte, hSelf, stepFn, pt]
      rfl
    rw [heq]
    exact HasIndPolyStep.of_invol_eval1 stepFn pt
  · simp only [hj, ↓reduceIte]
    by_cases hfo : j = .H_FO
    · subst hfo
      have heq : (fun f : α → BitVec m => mixedOracleStep2 xStar (H_rest f) foOp hssOp .H_FO) =
          fun _ => mixedOracleStep2 xStar (H_rest (fun _ => 0#m)) foOp hssOp .H_FO := by
        funext f; simp [mixedOracleStep2]
      rw [heq]; exact HasIndPolyStep.const _
    · by_cases hss : j = .H_ss
      · subst hss
        have heq : (fun f : α → BitVec m => mixedOracleStep2 xStar (H_rest f) foOp hssOp .H_ss) =
            fun _ => hssOp := by
          funext f; simp [mixedOracleStep2]
        rw [heq]; exact HasIndPolyStep.const _
      · have heq : (fun f : α → BitVec m => mixedOracleStep2 xStar (H_rest f) foOp hssOp j) =
            fun _ => liftAdvOp (m := m) (liftRight2 (liftLeft
              (multiXorOracle j (H_rest (fun _ => 0#m) ⟨j, hfo⟩)))) := by
          funext f; simp [mixedOracleStep2, hfo, hss, hOther j hfo hj f (fun _ => 0#m)]
        rw [heq]; exact HasIndPolyStep.const _

omit [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact `IsIndPoly (2 * A.qRO .H_div)` degree of Game 3's acceptance probability in `hDiv`. -/
theorem isIndPoly_g3_hDiv (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) :
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
    IsIndPoly (2 * A.qRO .H_div) (fun hDiv =>
      (measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  intro pv
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun hDiv => implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_div then 1 else 0) 0
    (fun j => hasIndPolyStep_multiXor_const .H_div (Equiv.refl _)
      (fun hDiv => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (by decide) (fun _ => rfl)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    (fun r => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord (implCompOutProj A pv) _ hst

omit [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact `IsIndPoly (2 * A.qRO .H_fb)` degree of Game 3's acceptance probability in `hFb`. -/
theorem isIndPoly_g3_hFb (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) :
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
    IsIndPoly (2 * A.qRO .H_fb) (fun hFb =>
      (measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  intro pv
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun hFb => implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_fb then 1 else 0) 0
    (fun j => hasIndPolyStep_multiXor_const .H_fb (Equiv.refl _)
      (fun hFb => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (by decide) (fun _ => rfl)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    (fun r => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord (implCompOutProj A pv) _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact `IsIndPoly (2 * A.qRO .H_ss)` degree of Game 3's acceptance probability in `hSs`. -/
theorem isIndPoly_g3_hSs (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) :
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
    IsIndPoly (2 * A.qRO .H_ss) (fun hSs =>
      (measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  intro pv
  let foOp : IOp (T := T) (m := m) (qD := qD) (W := W) := compO m
  let hssOp (hSs : LiveSsTbl T m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  have hxor_deg : HasIndPolyStep 1 (fun hSs : LiveSsTbl T m =>
      stdHssXorOpOpt (T := T) (qD := qD) (W := W)
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) := by
    let stepFn (s : ImplBasis T m qD W) (v? : Option (BitVec m)) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ := s
      let p := (reg .H_ss).1
      let y := (reg .H_ss).2
      let out := match v? with
        | some v => v
        | none =>
          match firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D p.1 p.2 with
          | none => 0#m
          | some j =>
            match D (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
            | none => 0#m
            | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) p.1)
      (a, b, ((Function.update reg .H_ss (p, y ^^^ out), w), rc), D)
    let pt? (s : ImplBasis T m qD W) : Option (T.Msg × T.CtHash) :=
      let ⟨_, _, ⟨⟨reg, _⟩, _⟩, D⟩ := s
      let p := (reg .H_ss).1
      match firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D p.1 p.2 with
      | none => some p
      | some j =>
        match D (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => some p
        | some _ => none
    have heq : (fun hSs : LiveSsTbl T m => stdHssXorOpOpt (T := T) (qD := qD) (W := W)
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) =
        fun hSs => involUnitary fun s => stepFn s ((pt? s).map hSs) := by
      funext hSs; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
      simp only [stdHssXorOpOpt, involUnitary_apply, ssFnRecOpt, stepFn, pt?,
        Bool.false_eq_true, ↓reduceIte]
      cases hidx : firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D (reg .H_ss).1.1 (reg .H_ss).1.2 with
      | none => rfl
      | some j =>
        cases hD : D ((reg .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => simp [hD]
        | some rB => simp [hD]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1_opt stepFn pt?
  have hhss_deg : HasIndPolyStep 1 hssOp := by
    have hd := HasIndPolyStep.const (α := T.Msg × T.CtHash) (Y := BitVec m)
      (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk none)
    simpa only [hssOp, implCompHssStepOpt, zero_add, add_zero] using hd.comp (hxor_deg.comp hd)
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun _ => implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (fun _ => foOp) hssOp
    (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_ss then 1 else 0) 0
    (fun j => by
      by_cases hss : j = .H_ss
      · subst hss
        simpa [mixedOracleStep2] using hhss_deg
      · simp only [hss, ↓reduceIte]
        have heq : (fun hSs : LiveSsTbl T m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp (hssOp hSs) j) =
            fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp
              (hssOp (fun _ => 0#m)) j := by
          funext hSs; by_cases hfo : j = .H_FO <;> simp [mixedOracleStep2, hfo, hss]
        rw [heq]; exact HasIndPolyStep.const _)
    (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord (implCompOutProj A pv) _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact `IsIndPoly (2 * (A.qRO .H_KDF + qD))` degree of Game 3's acceptance probability in `hKdf`. -/
theorem isIndPoly_g3_hKdf (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) :
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
    IsIndPoly (2 * (A.qRO .H_KDF + qD)) (fun hKdf =>
      (measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  intro pv
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  have hrec_deg : ∀ r : Fin qD, HasIndPolyStep 1 (fun hKdf : LiveKdfTbl T m =>
      implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r) := fun r => by
    let respWith (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m) (v : BitVec m) : U12Outcome T.Note :=
      decapRespG3 cfg pubKeys qStar hQ hPk (fun _ => v) q D
    let pt (st : ImplBasis T m qD W) : T.ClassicalSS × T.Epk × T.SharedSecret :=
      let q := (A.toInteractiveQAlg pv).queryExtract r st.2.2.1.1
      (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, cfg.codec.toSharedSecretEquiv (hQ q.ctX))
    let stepFn (st : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨s, rc⟩, D⟩ := st
      let q := (A.toInteractiveQAlg pv).queryExtract r s
      (a, b, (s, Function.update rc r (swapVal none (some (q, respWith q D v)) (rc r))), D)
    have heq : (fun hKdf : LiveKdfTbl T m =>
          implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r) =
        fun hKdf => involUnitary fun st => stepFn st (hKdf (pt st)) := by
      funext hKdf; ext ψ ⟨a, b, ⟨s, rc⟩, D⟩
      simp only [implRecUnitary, decapRespG3, implicitHqRecordedOracle, involUnitary_apply,
        stepFn, pt, respWith]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1 stepFn pt
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun hKdf => implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (fun r hKdf => implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_KDF then 1 else 0) 1
    (fun j => hasIndPolyStep_multiXor_const .H_KDF (Equiv.refl _)
      (fun hKdf => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (by decide) (fun _ => rfl)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    hrec_deg qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_one, sum_map_ite_eq_mul_count, one_mul, add_comm] at hst
  exact isIndPoly_measProb_of_coord (implCompOutProj A pv) _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact `IsIndPoly (2 * (A.qRO .H_ss + qD))` degree of Game 3's acceptance probability in `hQ`. -/
theorem isIndPoly_g3_hQ (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) :
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
    IsIndPoly (2 * (A.qRO .H_ss + qD)) (fun hQ =>
      (measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  intro pv
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  let foOp : IOp (T := T) (m := m) (qD := qD) (W := W) := compO m
  let hssOp (hQ : T.Ct → BitVec m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  have hxor_deg : HasIndPolyStep 1 (fun hQ : T.Ct → BitVec m =>
      stdHssXorOpOpt (T := T) (qD := qD) (W := W)
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) := by
    let stepFn (s : ImplBasis T m qD W) (v? : Option (BitVec m)) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ := s
      let p := (reg .H_ss).1
      let y := (reg .H_ss).2
      let out := match v? with | some v => v | none => hSs p
      (a, b, ((Function.update reg .H_ss (p, y ^^^ out), w), rc), D)
    let pt? (s : ImplBasis T m qD W) : Option T.Ct :=
      let ⟨_, _, ⟨⟨reg, _⟩, _⟩, D⟩ := s
      let p := (reg .H_ss).1
      match firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D p.1 p.2 with
      | none => none
      | some j =>
        match D (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => none
        | some rB => some (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) p.1)
    have heq : (fun hQ : T.Ct → BitVec m => stdHssXorOpOpt (T := T) (qD := qD) (W := W)
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) =
        fun hQ => involUnitary fun s => stepFn s ((pt? s).map hQ) := by
      funext hQ; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
      simp only [stdHssXorOpOpt, involUnitary_apply, ssFnRecOpt, stepFn, pt?,
        Bool.false_eq_true, ↓reduceIte]
      cases hidx : firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D (reg .H_ss).1.1 (reg .H_ss).1.2 with
      | none => rfl
      | some j =>
        cases hD : D ((reg .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => simp [hD]
        | some rB => simp [hD]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1_opt stepFn pt?
  have hhss_deg : HasIndPolyStep 1 hssOp := by
    have hd := HasIndPolyStep.const (α := T.Ct) (Y := BitVec m)
      (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk none)
    simpa only [hssOp, implCompHssStepOpt, zero_add, add_zero] using hd.comp (hxor_deg.comp hd)
  have hrec_deg : ∀ r : Fin qD, HasIndPolyStep 1 (fun hQ : T.Ct → BitVec m =>
      implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r) := fun r => by
    let stepFn (st : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨s, rc⟩, D⟩ := st
      let q := (A.toInteractiveQAlg pv).queryExtract r s
      (a, b, (s, Function.update rc r (swapVal none
        (some (q, decapRespG3 cfg pubKeys qStar (fun _ => v) hPk hKdf q D)) (rc r))), D)
    let pt (st : ImplBasis T m qD W) : T.Ct :=
      ((A.toInteractiveQAlg pv).queryExtract r st.2.2.1.1).ctX
    have heq : (fun hQ : T.Ct → BitVec m =>
          implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r) =
        fun hQ => involUnitary fun st => stepFn st (hQ (pt st)) := by
      funext hQ; ext ψ ⟨a, b, ⟨s, rc⟩, D⟩
      simp only [implRecUnitary, decapRespG3, implicitHqRecordedOracle, involUnitary_apply,
        stepFn, pt]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1 stepFn pt
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun _ => implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (fun _ => foOp) hssOp
    (fun r hQ => implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_ss then 1 else 0) 1
    (fun j => by
      by_cases hss : j = .H_ss
      · subst hss; simpa [mixedOracleStep2] using hhss_deg
      · simp only [hss, ↓reduceIte]
        have heq : (fun hQ : T.Ct → BitVec m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp (hssOp hQ) j) =
            fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp
              (hssOp (fun _ => 0#m)) j := by
          funext hQ; by_cases hfo : j = .H_FO <;> simp [mixedOracleStep2, hfo, hss]
        rw [heq]; exact HasIndPolyStep.const _)
    hrec_deg qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_one, sum_map_ite_eq_mul_count, one_mul, add_comm] at hst
  exact isIndPoly_measProb_of_coord (implCompOutProj A pv) _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact `IsIndPoly (2 * (A.qRO .H_ct + M * A.qRO .H_ss))` degree of Game 3's acceptance
probability in `hCt`. -/
theorem isIndPoly_g3_hCt (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) :
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
    IsIndPoly (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) (fun hCt =>
      (measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  intro pv
  let foOp : IOp (T := T) (m := m) (qD := qD) (W := W) := compO m
  let hssOp (hCt : T.Ct → BitVec m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  have hxor_deg : HasIndPolyStep M (fun hCt : T.Ct → BitVec m =>
      stdHssXorOpOpt (T := T) (qD := qD) (W := W)
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) := by
    let ctOf (D : DB (T.Msg × T.PkHash) m) (msg : T.Msg) (j : Fin M) : T.Ct :=
      match D (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
      | none => ctStar
      | some rB => cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) msg
    let idxWith (D : DB (T.Msg × T.PkHash) m) (msg : T.Msg) (cth : T.CtHash)
        (v : Fin M → BitVec m) : Option (Fin M) :=
      letI : DecidableEq T.Ct := T.decEqCt
      letI : DecidableEq T.CtHash := T.decEqCtHash
      (List.finRange M).find? fun j =>
        match D (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
        | none => false
        | some rB =>
          let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) msg
          decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (v j) = cth)
    have hidx_eq : ∀ (hCt : T.Ct → BitVec m) D msg cth,
        firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D msg cth =
          idxWith D msg cth (fun j => hCt (ctOf D msg j)) := fun hCt D msg cth => by
      dsimp only [firstPublishedIdxNotCtStarOpt, idxWith, ctOf]
      congr 1; funext j
      simp only [reduceCtorEq, ↓reduceIte]
      by_cases hnone : D (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = none
      · simp [hnone]
      · obtain ⟨rB, hrB⟩ := Option.ne_none_iff_exists'.mp hnone
        simp [hrB]
    let stepFn (s : ImplBasis T m qD W) (v : Fin M → BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ := s
      let p := (reg .H_ss).1
      let y := (reg .H_ss).2
      let out := match idxWith D p.1 p.2 v with
        | none => hSs p
        | some j =>
          match D (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
          | none => hSs p
          | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (pubKeys j) p.1)
      (a, b, ((Function.update reg .H_ss (p, y ^^^ out), w), rc), D)
    let pts (s : ImplBasis T m qD W) (j : Fin M) : T.Ct :=
      let ⟨_, _, ⟨⟨reg, _⟩, _⟩, D⟩ := s
      ctOf D (reg .H_ss).1.1 j
    have heq : (fun hCt : T.Ct → BitVec m => stdHssXorOpOpt (T := T) (qD := qD) (W := W)
          (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) =
        fun hCt => involUnitary fun s => stepFn s (fun j => hCt (pts s j)) := by
      funext hCt; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
      simp only [stdHssXorOpOpt, involUnitary_apply, ssFnRecOpt, stepFn, pts, hidx_eq,
        Bool.false_eq_true, ↓reduceIte]
      cases idxWith D (reg .H_ss).1.1 (reg .H_ss).1.2 (fun j => hCt (ctOf D (reg .H_ss).1.1 j)) with
      | none => rfl
      | some j => rfl
    rw [heq]; exact HasIndPolyStep.of_invol_eval_fin stepFn pts
  have hhss_deg : HasIndPolyStep M hssOp := by
    have hd := HasIndPolyStep.const (α := T.Ct) (Y := BitVec m)
      (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk none)
    simpa only [hssOp, implCompHssStepOpt, zero_add, add_zero] using hd.comp (hxor_deg.comp hd)
  let dStep : XiphosOracleId → ℕ := fun j => if j = .H_ct then 1 else if j = .H_ss then M else 0
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun hCt => implOtherTablesRaw hDiv hCt hFb hPk hKdf)
    (fun _ => foOp) hssOp
    (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    dStep 0
    (fun j => by
      by_cases hct : j = .H_ct
      · subst hct
        let stepFn (x : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
          let ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ := x
          (a, b, ((Function.update reg .H_ct ((reg .H_ct).1, (reg .H_ct).2 ^^^ v), w), rc), D)
        let pt (x : ImplBasis T m qD W) : T.Ct :=
          let ⟨_, _, ⟨⟨reg, _⟩, _⟩, _⟩ := x
          (reg .H_ct).1
        have heq : (fun hCt : T.Ct → BitVec m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp (hssOp hCt) .H_ct) =
            fun hCt => involUnitary fun x : ImplBasis T m qD W => stepFn x (hCt (pt x)) := by
          funext hCt; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩; rfl
        rw [heq]; simpa [dStep] using HasIndPolyStep.of_invol_eval1 stepFn pt
      · by_cases hss : j = .H_ss
        · subst hss; simpa [dStep, mixedOracleStep2] using hhss_deg
        · simp only [dStep, hct, hss, ↓reduceIte]
          have heq : (fun hCt : T.Ct → BitVec m =>
              mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp (hssOp hCt) j) =
              fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv (fun _ => 0#m) hFb hPk hKdf)
                foOp (hssOp (fun _ => 0#m)) j := by
            funext hCt; cases j <;> simp_all [mixedOracleStep2, implOtherTablesRaw]
          rw [heq]; exact HasIndPolyStep.const _)
    (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  have hsum_eq : (∑ b : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b).map dStep).sum) =
      A.qRO .H_ct + M * A.qRO .H_ss := by
    have hsplit : ∀ L : List XiphosOracleId,
        (L.map dStep).sum = (L.map fun j => if j = .H_ct then 1 else 0).sum +
          (L.map fun j => if j = .H_ss then M else 0).sum := fun L => by
      induction L with
      | nil => simp
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons, ih, dStep]
        cases a <;> simp <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, sum_map_ite_eq_mul_count, one_mul]; rfl
  rw [hfilt, mul_zero, zero_add, hsum_eq] at hst
  exact isIndPoly_measProb_of_coord (implCompOutProj A pv) _ hst

/-! ## Exact `0`-loss Zhandry `2q`-wise replacement across `Game 3` / `Game 4` -/

/-- Replace the uniform table binds in `implBind7Tables` for the 6 tables
`(H_div, H_ct, H_ss, H_fb, H_KDF, H_q)` with arbitrary `PMF`s, keeping `H_pk` uniform. -/
noncomputable def implBind7TablesPoly {β : Type*} (cfg : HonestQromConfig T M m)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μKdf : PMF (LiveKdfTbl T m)) (μQ : PMF (T.Ct → BitVec m))
    (f : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
         (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β) : PMF β :=
  let _ := cfg
  μDiv.bind fun hDiv =>
  μCt.bind fun hCt =>
  μSs.bind fun hSs =>
  μFb.bind fun hFb =>
  (uniform (T.Pk → BitVec m)).bind fun hPk =>
  μKdf.bind fun hKdf =>
  μQ.bind fun hQ =>
    f hDiv hCt hSs hFb hPk hKdf hQ

/-- Real expectation expansion for a `PMF.bind` returning `Bool`. -/
private theorem pmf_bind_true_toReal_sum {α : Type*} [Fintype α] (ν : PMF α) (g : α → PMF Bool) :
    ((ν.bind g) true).toReal = ∑ a : α, (ν a).toReal * (g a true).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one ν a))
      (pmf_apply_ne_top (g a) true)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul

/-- Two `PMF Bool`s agree when the real probabilities of `true` agree. -/
private theorem pmf_bool_ext_of_true_toReal {μ₁ μ₂ : PMF Bool}
    (h : (μ₁ true).toReal = (μ₂ true).toReal) : μ₁ = μ₂ := by
  have hs : ∀ ν : PMF Bool, (ν false).toReal + (ν true).toReal = 1 := fun ν => by
    have hsum := ν.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, add_comm] at hsum
    rw [← ENNReal.toReal_add (pmf_apply_ne_top ν false) (pmf_apply_ne_top ν true), hsum,
      ENNReal.toReal_one]
  ext b
  exact (ENNReal.toReal_eq_toReal_iff' (pmf_apply_ne_top μ₁ b) (pmf_apply_ne_top μ₂ b)).mp <| by
    cases b
    · linarith [hs μ₁, hs μ₂]
    · exact h

/-- Swap two `PMF` distributions in a nested real expectation by applying Fubini on the finite
product sum. -/
private theorem pmf_sum_swap_eq {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ μ₂ : PMF α) (ν : PMF β) (g : α → β → ℝ)
    (h : ∀ b, ∑ a, (μ₁ a).toReal * g a b = ∑ a, (μ₂ a).toReal * g a b) :
    ∑ a, (μ₁ a).toReal * ∑ b, (ν b).toReal * g a b =
      ∑ a, (μ₂ a).toReal * ∑ b, (ν b).toReal * g a b := by
  have hpull : ∀ (f : α → ℝ) (c : ℝ),
      (∑ a, (μ₁ a).toReal * f a = ∑ a, (μ₂ a).toReal * f a) →
      ∑ a, (μ₁ a).toReal * (c * f a) = ∑ a, (μ₂ a).toReal * (c * f a) := by
    intro f c hf
    have p : ∀ μ : PMF α, ∑ a, (μ a).toReal * (c * f a) = c * ∑ a, (μ a).toReal * f a :=
      fun μ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [p μ₁, p μ₂, hf]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
  exact Finset.sum_congr rfl fun b _ => hpull (fun a => g a b) (ν b).toReal (h b)

/-- Swap a finite `PMF` expectation of a `bernoulliPMF` with another `PMF` having equal real
expectation. -/
private theorem pmf_bind_bernoulli_congr_expect {α : Type*} [Fintype α]
    (μ₁ μ₂ : PMF α) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (heq : ∑ a : α, (μ₁ a).toReal * p a = ∑ a : α, (μ₂ a).toReal * p a) :
    (μ₁.bind fun a => bernoulliPMF (p a) (hp a).1 (hp a).2) =
      (μ₂.bind fun a => bernoulliPMF (p a) (hp a).1 (hp a).2) :=
  pmf_bool_ext_of_true_toReal <| by
    rw [pmfBind_bernoulli_true_toReal μ₁ p hp, pmfBind_bernoulli_true_toReal μ₂ p hp, heq]

/-- `implSampleRun` with the 6 auxiliary tables `(H_div, H_ct, H_ss, H_fb, H_KDF, H_q)` drawn from
`μDiv, μCt, μSs, μFb, μKdf, μQ`. -/
noncomputable def implSampleRunPoly (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μKdf : PMF (LiveKdfTbl T m)) (μQ : PMF (T.Ct → BitVec m))
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt) : PMF Bool :=
  let _ := b
  implBind7TablesPoly cfg μDiv μCt μSs μFb μKdf μQ fun hDiv hCt hSs hFb hPk hKdf hQ =>
    let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let p : ℝ := if pkHashNoCollPub cfg pubKeys hPk then
      measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
      else 0
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      dsimp only [p]; split_ifs
      · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
          dsimp only [implG3StateRaw]
          rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
            (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
            norm_mixedInitState_ihq])⟩
      · exact ⟨le_rfl, zero_le_one⟩
    bernoulliPMF p hp.1 hp.2

omit [Fintype T.FoRand] in
/-- **Exact `PMF Bool` equivalence under `k`-wise uniform tables.** Replacing the 6 non-`H_pk`,
non-`H_FO` tables in `implSampleRun` with independent `KWiseUniform` distributions of the exact
orders below produces the identical `PMF Bool` (zero error). -/
theorem implSampleRunPoly_eq (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt) :
    implSampleRunPoly cfg A b μDiv μCt μSs μFb μKdf μQ pubKeys ctStar cStar =
      implSampleRun cfg A b pubKeys ctStar cStar := by
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let pFn (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
      (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
      (hQ : T.Ct → BitVec m) : ℝ :=
    if pkHashNoCollPub cfg pubKeys hPk then
      measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
    else 0
  have hpFn : ∀ hDiv hCt hSs hFb hPk hKdf hQ,
      0 ≤ pFn hDiv hCt hSs hFb hPk hKdf hQ ∧ pFn hDiv hCt hSs hFb hPk hKdf hQ ≤ 1 := by
    intro hDiv hCt hSs hFb hPk hKdf hQ
    dsimp only [pFn]; split_ifs
    · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
        dsimp only [implG3StateRaw]
        rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
          norm_mixedInitState_ihq])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  -- Use `pmf_bind_true_toReal_sum` to expand and swap each of the 6 table distributions cleanly.
  have hbern_true : ∀ (νDiv : PMF (LiveDivTbl T m)) (νCt : PMF (T.Ct → BitVec m))
      (νSs : PMF (LiveSsTbl T m)) (νFb : PMF (LiveFbTbl T m))
      (νKdf : PMF (LiveKdfTbl T m)) (νQ : PMF (T.Ct → BitVec m)),
      ((implSampleRunPoly cfg A b νDiv νCt νSs νFb νKdf νQ pubKeys ctStar cStar) true).toReal =
        ∑ hDiv, (νDiv hDiv).toReal * ∑ hCt, (νCt hCt).toReal *
        ∑ hSs, (νSs hSs).toReal * ∑ hFb, (νFb hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (νKdf hKdf).toReal * ∑ hQ, (νQ hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ := by
    intro νDiv νCt νSs νFb νKdf νQ
    dsimp only [implSampleRunPoly, implBind7TablesPoly]
    rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hDiv _ => congrArg (_ * ·) ?_
    rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hCt _ => congrArg (_ * ·) ?_
    rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hSs _ => congrArg (_ * ·) ?_
    rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hFb _ => congrArg (_ * ·) ?_
    rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hPk _ => congrArg (_ * ·) ?_
    rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hKdf _ => congrArg (_ * ·) ?_
    exact pmfBind_bernoulli_true_toReal νQ _ (fun hQ => hpFn hDiv hCt hSs hFb hPk hKdf hQ)
  refine pmf_bool_ext_of_true_toReal ?_
  change ((implSampleRunPoly cfg A b μDiv μCt μSs μFb μKdf μQ pubKeys ctStar cStar) true).toReal =
    ((implSampleRunPoly cfg A b (uniform _) (uniform _) (uniform _) (uniform _) (uniform _)
      (uniform _) pubKeys ctStar cStar) true).toReal
  rw [hbern_true, hbern_true]
  -- Swap `μQ → uniform` at the innermost level.
  have eQ : ∀ hDiv hCt hSs hFb hPk hKdf,
      ∑ hQ, (μQ hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ =
      ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ := by
    intro hDiv hCt hSs hFb hPk hKdf
    dsimp only [pFn]; split_ifs
    · exact (isIndPoly_g3_hQ cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf).expect_re_eq hQU
    · simp
  simp_rw [eQ]
  -- Swap `μKdf → uniform`.
  have eKdf : ∀ hDiv hCt hSs hFb hPk,
      ∑ hKdf, (μKdf hKdf).toReal * ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
        pFn hDiv hCt hSs hFb hPk hKdf hQ =
      ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal * ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
        pFn hDiv hCt hSs hFb hPk hKdf hQ :=
    fun hDiv hCt hSs hFb hPk => pmf_sum_swap_eq μKdf (uniform _) (uniform _)
      (fun hKdf hQ => pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hQ => by
        dsimp only [pFn]; split_ifs
        · exact (isIndPoly_g3_hKdf cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hQ).expect_re_eq hKdfU
        · simp
  simp_rw [eKdf]
  -- Swap `μFb → uniform`.
  have eFb : ∀ hDiv hCt hSs,
      ∑ hFb, (μFb hFb).toReal * ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ =
      ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal * ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ :=
    fun hDiv hCt hSs =>
      pmf_sum_swap_eq μFb (uniform _) (uniform _)
        (fun hFb hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hPk =>
      pmf_sum_swap_eq μFb (uniform _) (uniform _)
        (fun hFb hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hKdf =>
      pmf_sum_swap_eq μFb (uniform _) (uniform _)
        (fun hFb hQ => pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hQ => by
        dsimp only [pFn]; split_ifs
        · exact (isIndPoly_g3_hFb cfg A pubKeys ctStar cStar hDiv hCt hSs hPk hKdf hQ).expect_re_eq hFbU
        · simp
  simp_rw [eFb]
  -- Swap `μSs → uniform`.
  have eSs : ∀ hDiv hCt,
      ∑ hSs, (μSs hSs).toReal * ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ =
      ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal * ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ :=
    fun hDiv hCt =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hFb => ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
          ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hFb =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hPk =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hKdf =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hQ => pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hQ => by
        dsimp only [pFn]; split_ifs
        · exact (isIndPoly_g3_hSs cfg A pubKeys ctStar cStar hDiv hCt hFb hPk hKdf hQ).expect_re_eq hSsU
        · simp
  simp_rw [eSs]
  -- Swap `μCt → uniform`.
  have eCt : ∀ hDiv,
      ∑ hCt, (μCt hCt).toReal * ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal *
        ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ =
      ∑ hCt, (uniform (T.Ct → BitVec m) hCt).toReal * ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal *
        ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ :=
    fun hDiv =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hSs => ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
          ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
          ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hSs =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hFb => ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
          ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hFb =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hPk =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hKdf =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hQ => pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hQ => by
        dsimp only [pFn]; split_ifs
        · exact (isIndPoly_g3_hCt cfg A pubKeys ctStar cStar hDiv hSs hFb hPk hKdf hQ).expect_re_eq hCtU
        · simp
  simp_rw [eCt]
  -- Swap `μDiv → uniform`.
  refine pmf_sum_swap_eq μDiv (uniform _) (uniform _)
    (fun hDiv hCt => ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal *
      ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
      ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
      ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
      ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hCt =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hSs => ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hSs =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hFb => ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hFb =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hPk =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
        pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hKdf =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hQ => pFn hDiv hCt hSs hFb hPk hKdf hQ) fun hQ => by
      dsimp only [pFn]; split_ifs
      · exact (isIndPoly_g3_hDiv cfg A pubKeys ctStar cStar hCt hSs hFb hPk hKdf hQ).expect_re_eq hDivU
      · simp

omit [Fintype T.FoRand] in
/-- **`probImplG3` with 6 `k`-wise uniform tables.** Exact `0`-loss equality with the
`implSampleRun`-based `probImplG3` expectation. -/
theorem probImplG3_poly_eq (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    honestSampleAvg cfg (fun smp =>
      (∑ hDiv, (μDiv hDiv).toReal * ∑ hCt, (μCt hCt).toReal *
      ∑ hSs, (μSs hSs).toReal * ∑ hFb, (μFb hFb).toReal *
      ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
      ∑ hKdf, (μKdf hKdf).toReal * ∑ hQ, (μQ hQ).toReal *
        if pkHashNoCollPub cfg (fun j => (smp.pubKeys cfg j).2) hPk then
          measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC,
            smp.challengeQuery cfg b⟩)
            (implG3StateRaw cfg A (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
              (smp.challengeAeadCt cfg b) hDiv hCt hSs hFb hPk hKdf hQ)
        else 0)) =
      honestSampleAvg cfg (fun smp =>
        ((implSampleRun cfg A b (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
          (smp.challengeAeadCt cfg b)) true).toReal) := by
  unfold honestSampleAvg
  refine tsum_congr fun smp => congrArg (_ * ·) ?_
  dsimp only
  have heq := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (implSampleRunPoly_eq cfg A b hDivU hCtU hSsU hFbU hKdfU hQU
      (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg) (smp.challengeAeadCt cfg b))
  refine Eq.trans ?_ heq
  dsimp only [implSampleRunPoly, implBind7TablesPoly]
  rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hDiv _ => congrArg (_ * ·) ?_
  rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hCt _ => congrArg (_ * ·) ?_
  rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hSs _ => congrArg (_ * ·) ?_
  rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hFb _ => congrArg (_ * ·) ?_
  rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hPk _ => congrArg (_ * ·) ?_
  rw [pmf_bind_true_toReal_sum]; refine Finset.sum_congr rfl fun hKdf _ => congrArg (_ * ·) ?_
  exact (pmfBind_bernoulli_true_toReal μQ _ (fun hQ => by
    split_ifs
    · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A _) (by
        dsimp only [implG3StateRaw]
        rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
          norm_mixedInitState_ihq])⟩
    · exact ⟨le_rfl, zero_le_one⟩)).symm

/-- Exact Game 3 `probImplG3` equality after replacing the 6 auxiliary tables by `k`-wise uniform
distributions (matches `probImplG3` directly with zero error). -/
theorem probImplG3_eq_poly_expect (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    probImplG3 cfg A b =
      (((mlwrRealDist (br.pke.keyCfg.ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          implSampleRunPoly cfg A b μDiv μCt μSs μFb μKdf μQ
            (fun j => br.encodePk (inst.1 j) (inst.2 j))
            (br.encodeCt (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar))
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) true).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  rw [probImplG3_eq_game3Gen cfg br A b]
  unfold probImplG3Gen
  simp_rw [implSampleRunPoly_eq cfg A b hDivU hCtU hSsU hFbU hKdfU hQU]

/-- Polynomial-table variant of `implGame34KeysDist`. -/
noncomputable def implGame34KeysDistPoly (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μKdf : PMF (LiveKdfTbl T m)) (μQ : PMF (T.Ct → BitVec m)) :
    MLWRDistinguisher T.Seed Sample M where
  run inst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (uniform T.Msg).bind fun mStar =>
    pke.encSecretDist.bind fun rStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRunPoly cfg A b μDiv μCt μSs μFb μKdf μQ
        (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          rStar mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

/-- Polynomial-table variant of `implGame34CtDist`. -/
noncomputable def implGame34CtDistPoly (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μKdf : PMF (LiveKdfTbl T m)) (μQ : PMF (T.Ct → BitVec m)) :
    MLWRDistinguisher (T.Seed × Sample) (CtU × CtMask) 1 where
  run ctInst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (mlwrUniformDist T.Seed Sample M).bind fun bg =>
    (uniform T.Msg).bind fun mStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRunPoly cfg A b μDiv μCt μSs μFb μKdf μQ
        (fun j => encodePk (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1 j)
          (Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2 j))
        (encodeCt ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

/-- Polynomial-table variant of `implAeadIndCpaAdv`. -/
noncomputable def implAeadIndCpaAdvPoly (cfg : HonestQromConfig T M m)
    {Sample CtU CtTag : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μKdf : PMF (LiveKdfTbl T m)) (μQ : PMF (T.Ct → BitVec m)) :
    AeadIndCpaAdversary (MLWRInstance T.Seed Sample M × CtU × CtTag ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m)) T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist T.Seed Sample M).bind fun inst =>
    (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
    implBind7TablesPoly cfg μDiv μCt μSs μFb μKdf μQ fun hDiv hCt hSs hFb hPk hKdf hQ =>
      PMF.pure (cfg.pt0, cfg.pt1, (inst, u, v, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ))
  guess := fun ⟨inst, u, v, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ⟩ cEnc =>
    let pubKeys := fun j => encodePk (inst.1 j) (inst.2 j)
    let ctStar := encodeCt (u, v)
    let qStar : DecapQuery T := ⟨cfg.epkStar, cEnc, ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let p : ℝ := if pkHashNoCollPub cfg pubKeys hPk then
      measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cEnc hDiv hCt hSs hFb hPk hKdf hQ)
      else 0
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      dsimp only [p]; split_ifs
      · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
          dsimp only [implG3StateRaw]
          rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
            (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
            norm_mixedInitState_ihq])⟩
      · exact ⟨le_rfl, zero_le_one⟩
    bernoulliPMF p hp.1 hp.2

omit [Fintype T.FoRand] in
/-- Exact `mlwrAdvantage` equality between `implGame34KeysDistPoly` and `implGame34KeysDist`. -/
theorem implGame34KeysDistPoly_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implGame34KeysDistPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μKdf μQ =
      implGame34KeysDist cfg pke genMat encodePk encodeCt A b := by
  cases hD : implGame34KeysDistPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μKdf μQ
  cases hD' : implGame34KeysDist cfg pke genMat encodePk encodeCt A b
  have hfun : ∀ inst,
      (implGame34KeysDistPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μKdf μQ).run inst =
      (implGame34KeysDist cfg pke genMat encodePk encodeCt A b).run inst := fun inst => by
    dsimp only [implGame34KeysDistPoly, implGame34KeysDist]
    simp_rw [implSampleRunPoly_eq cfg A b hDivU hCtU hSsU hFbU hKdfU hQU]
  simp only [hD, hD'] at hfun
  exact congrArg MLWRDistinguisher.mk (funext hfun)

omit [Fintype T.FoRand] in
/-- Exact `mlwrAdvantage` equality between `implGame34CtDistPoly` and `implGame34CtDist`. -/
theorem implGame34CtDistPoly_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implGame34CtDistPoly cfg pke encodePk encodeCt A b μDiv μCt μSs μFb μKdf μQ =
      implGame34CtDist cfg pke encodePk encodeCt A b := by
  have hfun : ∀ ctInst,
      (implGame34CtDistPoly cfg pke encodePk encodeCt A b μDiv μCt μSs μFb μKdf μQ).run ctInst =
      (implGame34CtDist cfg pke encodePk encodeCt A b).run ctInst := fun ctInst => by
    dsimp only [implGame34CtDistPoly, implGame34CtDist]
    simp_rw [implSampleRunPoly_eq cfg A b hDivU hCtU hSsU hFbU hKdfU hQU]
  cases hD : implGame34CtDistPoly cfg pke encodePk encodeCt A b μDiv μCt μSs μFb μKdf μQ
  cases hD' : implGame34CtDist cfg pke encodePk encodeCt A b
  simp only [hD, hD'] at hfun
  exact congrArg MLWRDistinguisher.mk (funext hfun)

omit [Fintype T.FoRand] in
/-- Exact Game 4 AEAD IND-CPA equality under `k`-wise uniform tables (zero loss). -/
theorem implAeadIndCpaAdvPoly_game_eq (cfg : HonestQromConfig T M m)
    {Sample CtU CtTag : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdvPoly cfg encodePk encodeCt A μDiv μCt μSs μFb μKdf μQ) b) true).toReal =
      probImplG4Mlwr cfg A encodePk encodeCt b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  unfold probImplG4Mlwr
  congr 1; congr 1
  unfold aeadIndCpaGame implAeadIndCpaAdvPoly
  simp only [PMF.bind_bind]
  refine congrArg ((mlwrUniformDist T.Seed Sample M).bind ·) (funext fun inst =>
    congrArg ((uniform CtU).bind ·) (funext fun u =>
    congrArg ((uniform CtTag).bind ·) (funext fun v => ?_)))
  trans ((uniform T.AeadKey).bind fun kStar =>
      implSampleRunPoly cfg A b μDiv μCt μSs μFb μKdf μQ
        (fun j => encodePk (inst.1 j) (inst.2 j)) (encodeCt (u, v))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)))
  · -- Pull `kStar` outside `implBind7TablesPoly` by swapping the independent binds.
    have hch : (if b = true then cfg.pt1 else cfg.pt0) = cfg.challengePt b := by
      cases b <;> rfl
    have pull_out : ∀ {α : Type} (μ : PMF α) (f : α → T.AeadKey → PMF Bool),
        (μ.bind fun a => (uniform T.AeadKey).bind (f a)) =
        (uniform T.AeadKey).bind fun k => μ.bind fun a => f a k :=
      fun μ f => PMF.bind_comm μ (uniform T.AeadKey) f
    dsimp only [implSampleRunPoly, implBind7TablesPoly]
    simp only [PMF.bind_bind, PMF.pure_bind, hch]
    simp_rw [pull_out]
  · exact congrArg ((uniform T.AeadKey).bind ·) (funext fun kStar =>
      implSampleRunPoly_eq cfg A b hDivU hCtU hSsU hFbU hKdfU hQU _ _ _)

/-- Concrete finite-field `bitVecPolyOraclePMF` instantiation for all 6 non-`H_pk`, non-`H_FO`
tables of Game 3 (`probImplG3`), taking explicit injective domain encodings into `GaloisField 2 d`. -/
theorem probImplG3_bitVecPolyOracle_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dKdf)] [DecidableEq (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)] [DecidableEq (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) {encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv}
    (hencDiv : Function.Injective encDiv)
    (hmCt : m ≤ dCt) {encCt : T.Ct → GaloisField 2 dCt}
    (hencCt : Function.Injective encCt)
    (hmSs : m ≤ dSs) {encSs : xiphosQDom T .H_ss → GaloisField 2 dSs}
    (hencSs : Function.Injective encSs)
    (hmFb : m ≤ dFb) {encFb : xiphosQDom T .H_fb → GaloisField 2 dFb}
    (hencFb : Function.Injective encFb)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf}
    (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ}
    (hencQ : Function.Injective encQ) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    probImplG3 cfg A b =
      (((mlwrRealDist (br.pke.keyCfg.ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          implSampleRunPoly cfg A b
            (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
            (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
            (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
            (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
            (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
            (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD)))
            (fun j => br.encodePk (inst.1 j) (inst.2 j))
            (br.encodeCt (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar))
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) true).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  exact probImplG3_eq_poly_expect cfg br A b
    (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
    (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
    (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
    (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
    (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
    (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)

end G3Degrees

/-! ## `Resampling`–`CollWeight` bridges (shared-`A` key-and-message-averaged only) -/

/-- **Masked-target resampling bridge.** Combines `Resampling.abs_pmf_tsum_sub_ite_mask_le` with a
pointwise collision-probability cap `εAdm` on admissible keys and a bad-key mass bound `εBad`,
bounding the masked expectation gap by `εAdm + εBad`. This concerns averaged collision weight, not
fixed-key seeded spreadness (`AdmissibleKeySeededSpreadAssumptionA4`). -/
theorem abs_pmf_tsum_sub_ite_mask_collWeight_le {Pk Sk Msg Nonce Ct : Type*}
    [DecidableEq Ct]
    (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg) (nonceDist : PMF Nonce)
    (enc : Pk → Msg → Nonce → Ct)
    (admissiblePk : Pk → Prop) [DecidablePred admissiblePk]
    {εAdm εBad : ℝ≥0∞}
    (hadm : ∀ pk, admissiblePk pk →
      ∀ m, collProb nonceDist enc pk m ≤ εAdm)
    (hbad : keyGen.toOuterMeasure {ks | ¬ admissiblePk ks.1} ≤ εBad)
    (hAdmNeTop : εAdm ≠ ∞) (hBadNeTop : εBad ≠ ∞)
    (F G : Pk × Sk → ℝ)
    (hF : ∀ ks, 0 ≤ F ks ∧ F ks ≤ 1) (hG : ∀ ks, 0 ≤ G ks ∧ G ks ≤ 1)
    (hpoint : ∀ ks, admissiblePk ks.1 →
      |F ks - G ks| ≤ (∑' m, (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal)) :
    |(∑' ks, (keyGen ks).toReal * F ks) -
      (∑' ks, (keyGen ks).toReal * if admissiblePk ks.1 then G ks else 0)| ≤
      (εAdm + εBad).toReal := by
  have hcw_le :
      (∑' ks, (keyGen ks).toReal * if admissiblePk ks.1 then |F ks - G ks| else 0) +
        (keyGen.toOuterMeasure {ks | ¬ admissiblePk ks.1}).toReal ≤
      (εAdm + εBad).toReal := by
    have h1 : ∀ ks : Pk × Sk, admissiblePk ks.1 →
        (∑' m, (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal) ≤ εAdm.toReal :=
      fun ks hks => by
        have hsum : Summable fun m => (msgDist m).toReal :=
          ENNReal.summable_toReal (by rw [msgDist.tsum_coe]; exact ENNReal.one_ne_top)
        have hone : ∑' m, (msgDist m).toReal = 1 := by
          rw [← ENNReal.tsum_toReal_eq fun m =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one msgDist m),
            msgDist.tsum_coe, ENNReal.toReal_one]
        have hle_m : ∀ m, (collProb nonceDist enc ks.1 m).toReal ≤ εAdm.toReal :=
          fun m => ENNReal.toReal_mono hAdmNeTop (hadm ks.1 hks m)
        have hs1 : Summable fun m => (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal :=
          Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (fun m => mul_le_mul_of_nonneg_left (hle_m m) ENNReal.toReal_nonneg) (hsum.mul_right _)
        calc ∑' m, (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal
            ≤ ∑' m, (msgDist m).toReal * εAdm.toReal :=
              hs1.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (hle_m m) ENNReal.toReal_nonneg)
                (hsum.mul_right _)
          _ = εAdm.toReal := by rw [tsum_mul_right, hone, one_mul]
    have hkg_sum : Summable fun ks => (keyGen ks).toReal :=
      ENNReal.summable_toReal (by rw [keyGen.tsum_coe]; exact ENNReal.one_ne_top)
    have hkg_one : ∑' ks, (keyGen ks).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq fun ks =>
        ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one keyGen ks),
        keyGen.tsum_coe, ENNReal.toReal_one]
    have hsP : Summable fun ks : Pk × Sk => (keyGen ks).toReal * if admissiblePk ks.1 then |F ks - G ks| else 0 :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
        (fun ks : Pk × Sk => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (by split_ifs
              · exact abs_le.mpr ⟨by linarith [(hF ks).1, (hG ks).2],
                  by linarith [(hF ks).2, (hG ks).1]⟩
              · exact zero_le_one)) hkg_sum
    have hpart1 : (∑' ks : Pk × Sk, (keyGen ks).toReal * if admissiblePk ks.1 then |F ks - G ks| else 0) ≤
        εAdm.toReal := by
      calc ∑' ks : Pk × Sk, (keyGen ks).toReal * (if admissiblePk ks.1 then |F ks - G ks| else 0)
          ≤ ∑' ks : Pk × Sk, (keyGen ks).toReal * εAdm.toReal :=
            hsP.tsum_le_tsum (fun ks : Pk × Sk => mul_le_mul_of_nonneg_left
              (by split_ifs with hk
                  · exact (hpoint ks hk).trans (h1 ks hk)
                  · exact ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg) (hkg_sum.mul_right _)
        _ = εAdm.toReal := by rw [tsum_mul_right, hkg_one, one_mul]
    have hpart2 : (keyGen.toOuterMeasure {ks | ¬ admissiblePk ks.1}).toReal ≤ εBad.toReal :=
      ENNReal.toReal_mono hBadNeTop hbad
    rw [ENNReal.toReal_add hAdmNeTop hBadNeTop]
    linarith
  exact (abs_pmf_tsum_sub_ite_mask_le keyGen (fun ks => admissiblePk ks.1) F G hF hG).trans hcw_le

/-- Private shared helper lifting any finite `collWeight` bound into a masked `Resampling` bound. -/
private theorem resampling_collWeight_of_le {Pk Sk Msg Nonce Ct : Type*}
    [DecidableEq Ct] (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg) (nonceDist : PMF Nonce)
    (enc : Pk → Msg → Nonce → Ct) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hcw : collWeight keyGen msgDist nonceDist enc ≤ B)
    (p : Pk × Sk → Prop) [DecidablePred p]
    (F G : Pk × Sk → ℝ)
    (hF : ∀ ks, 0 ≤ F ks ∧ F ks ≤ 1) (hG : ∀ ks, 0 ≤ G ks ∧ G ks ≤ 1)
    (hcoll : ∀ ks, p ks →
      |F ks - G ks| ≤ ∑' m, (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal) :
    |(∑' ks, (keyGen ks).toReal * F ks) -
      (∑' ks, (keyGen ks).toReal * if p ks then G ks else 0)| ≤
      B.toReal + (keyGen.toOuterMeasure {ks | ¬ p ks}).toReal := by
  have hcwR : (collWeight keyGen msgDist nonceDist enc).toReal ≤ B.toReal :=
    ENNReal.toReal_mono hB hcw
  have hkg_sum : Summable fun ks => (keyGen ks).toReal :=
    ENNReal.summable_toReal (by rw [keyGen.tsum_coe]; exact ENNReal.one_ne_top)
  have hcoll_le_one : ∀ pk m, collProb nonceDist enc pk m ≤ 1 := fun pk m => by
    unfold collProb
    exact PMF.coe_le_one _ true
  have hcw_eq : (collWeight keyGen msgDist nonceDist enc).toReal =
      ∑' ks, (keyGen ks).toReal *
        ∑' m, (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal := by
    unfold collWeight
    rw [ENNReal.tsum_toReal_eq fun ks => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one keyGen ks))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (by
        calc ∑' m, msgDist m * collProb nonceDist enc ks.1 m
            ≤ ∑' m, msgDist m * 1 := ENNReal.tsum_le_tsum fun m =>
              mul_le_mul_right (hcoll_le_one ks.1 m) _
          _ = 1 := by simp [msgDist.tsum_coe]))]
    refine tsum_congr fun ks => ?_
    rw [ENNReal.toReal_mul]; congr 1
    exact (ENNReal.tsum_toReal_eq fun m => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one msgDist m))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hcoll_le_one ks.1 m))).trans
      (tsum_congr fun _ => ENNReal.toReal_mul)
  have hsP : Summable fun ks => (keyGen ks).toReal * if p ks then |F ks - G ks| else 0 :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
      (fun ks => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (by split_ifs <;> [exact abs_le.mpr ⟨by linarith [(hF ks).1, (hG ks).2],
          by linarith [(hF ks).2, (hG ks).1]⟩; exact zero_le_one])) hkg_sum
  have hsC : Summable fun ks => (keyGen ks).toReal *
      ∑' m, (msgDist m).toReal * (collProb nonceDist enc ks.1 m).toReal :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      (fun ks => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        have hms : Summable fun m => (msgDist m).toReal :=
          ENNReal.summable_toReal (by rw [msgDist.tsum_coe]; exact ENNReal.one_ne_top)
        have hmo : ∑' m, (msgDist m).toReal = 1 := by
          rw [← ENNReal.tsum_toReal_eq fun m =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one msgDist m),
            msgDist.tsum_coe, ENNReal.toReal_one]
        have hcb : ∀ m, (collProb nonceDist enc ks.1 m).toReal ≤ 1 := fun m =>
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hcoll_le_one ks.1 m)
        exact (Summable.tsum_le_tsum (fun m => mul_le_of_le_one_right ENNReal.toReal_nonneg (hcb m))
          (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (fun m => mul_le_of_le_one_right ENNReal.toReal_nonneg (hcb m)) hms) hms).trans_eq hmo)) hkg_sum
  refine (abs_pmf_tsum_sub_ite_mask_le keyGen p F G hF hG).trans ?_
  have hle : (∑' ks : Pk × Sk, (keyGen ks).toReal * if p ks then |F ks - G ks| else 0) ≤ B.toReal :=
    (hsP.tsum_le_tsum (fun ks : Pk × Sk => mul_le_mul_of_nonneg_left (by
      split_ifs with hks
      · exact hcoll ks hks
      · exact tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) hsC).trans (hcw_eq ▸ hcwR)
  linarith

/-- **Kopis-768 `Resampling`–`CollWeight` bridge (`≤ 2 ^ (-1435)`).** Bounds the masked
expectation gap between two `[0, 1]`-valued observables whose difference on `p` is bounded pointwise
by the shared-`A` unseeded-CBD collision weight. Does not discharge
`AdmissibleKeySeededSpreadAssumptionA4`. -/
theorem kopis768_resampling_collWeight_error_bound (msgDist : PMF (Poly2 xiphos768Params))
    (p : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → Prop)
    [DecidablePred p]
    (F G : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → ℝ)
    (hF : ∀ ks, 0 ≤ F ks ∧ F ks ≤ 1) (hG : ∀ ks, 0 ≤ G ks ∧ G ks ≤ 1)
    (hcoll : ∀ ks, p ks →
      |F ks - G ks| ≤ ∑' m, (msgDist m).toReal *
        (collProb (cbdSecretPMF xiphos768Params)
          (pkeEncryptFromNonce xiphos768Params) ks.1 m).toReal) :
    |(∑' ks, (kopisKeyGenPMF xiphos768Params ks).toReal * F ks) -
      (∑' ks, (kopisKeyGenPMF xiphos768Params ks).toReal * if p ks then G ks else 0)| ≤
      (((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹).toReal +
        ((kopisKeyGenPMF xiphos768Params).toOuterMeasure {ks | ¬ p ks}).toReal :=
  resampling_collWeight_of_le (kopisKeyGenPMF xiphos768Params) msgDist
    (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero 1435 (by decide))))
    (kopis768_collWeight_error_bound msgDist) p F G hF hG hcoll

/-- **Kopis-1024 `Resampling`–`CollWeight` bridge (`≤ 2 ^ (-1717)`).** Same statement shape as
`kopis768_resampling_collWeight_error_bound` for `xiphos1024Params`. Does not discharge
`AdmissibleKeySeededSpreadAssumptionA4`. -/
theorem kopis1024_resampling_collWeight_error_bound (msgDist : PMF (Poly2 xiphos1024Params))
    (p : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → Prop)
    [DecidablePred p]
    (F G : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → ℝ)
    (hF : ∀ ks, 0 ≤ F ks ∧ F ks ≤ 1) (hG : ∀ ks, 0 ≤ G ks ∧ G ks ≤ 1)
    (hcoll : ∀ ks, p ks →
      |F ks - G ks| ≤ ∑' m, (msgDist m).toReal *
        (collProb (cbdSecretPMF xiphos1024Params)
          (pkeEncryptFromNonce xiphos1024Params) ks.1 m).toReal) :
    |(∑' ks, (kopisKeyGenPMF xiphos1024Params ks).toReal * F ks) -
      (∑' ks, (kopisKeyGenPMF xiphos1024Params ks).toReal * if p ks then G ks else 0)| ≤
      (((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹).toReal +
        ((kopisKeyGenPMF xiphos1024Params).toOuterMeasure {ks | ¬ p ks}).toReal :=
  resampling_collWeight_of_le (kopisKeyGenPMF xiphos1024Params) msgDist
    (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero 1717 (by decide))))
    (kopis1024_collWeight_error_bound msgDist) p F G hF hG hcoll

end Xiphos.QROM
