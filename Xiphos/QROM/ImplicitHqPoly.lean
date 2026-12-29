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

Replaces all seven non-`H_FO` oracle tables across all six `Xiphos.QROM.ImplicitHq` reductions
with independent `KWiseUniform` and explicit `bitVecPolyOraclePMF` distributions at zero loss,
keeping `H_FO` compressed as `D_FO` for online recording. Also provides conditional averaging
bridges between `Xiphos.QROM.Resampling` and the collision-weight bounds of
`Xiphos.Kopis.CollWeight`.

## Polynomial oracle replacement

* `HasIndPolyStep` packages the indicator-polynomial degree bump of an oracle-dependent linear
  operator on `QState S`, with closure under composition, constant operators, and `involUnitary`
  lookups (including `patchOnSet` helpers for pinning `M` published-key values).
* The first section builds the 6-table Game 3/4 replacement (`implSampleRunPoly_eq`,
  `probImplG3_poly_eq`, `probImplG3_eq_poly_expect`, `implGame34KeysDistPoly_eq`,
  `implGame34CtDistPoly_eq`, `implAeadIndCpaAdvPoly_game_eq`, and `probImplG3_bitVecPolyOracle_eq`).
* The complete 7-table lift adds `H_pk` (via `isIndPoly_g3_hPk` and `isIndPoly_g2bBefore_hPk_P`) and
  covers exact indicator-polynomial degrees for both `implG3StateRaw` and `implG2bStateBeforeRaw`:
  - `H_div`: `2 * A.qRO .H_div`,
  - `H_fb`: `2 * A.qRO .H_fb`,
  - `H_ss`: `2 * A.qRO .H_ss`,
  - `H_pk`: `2 * A.qRO .H_pk + M`,
  - `H_KDF`: `2 * (A.qRO .H_KDF + qD)`,
  - `H_q`: `2 * (A.qRO .H_ss + qD)`,
  - `H_ct`: `2 * (A.qRO .H_ct + M * A.qRO .H_ss)`.
  `H_FO` stays compressed as `D_FO` because `none`/`some` tagging requires online recording.
* `implBind7TablesAllPoly_eq_of_isIndPoly` lifts all seven tables simultaneously across all six
  reductions with zero statistical loss: `implOwCpaAdversaryAllPoly_eq`,
  `implIntCtxtAdversaryAllPoly_eq`, `implGame3GenSecretDistAllPoly_eq`,
  `implGame34KeysDistAllPoly_eq`, `implGame34CtDistAllPoly_eq`, and
  `implAeadIndCpaAdvAllPoly_adv_eq`, plus `implSampleRunAllPoly_eq` and the concrete
  `bitVecPolyOraclePMF` capstones `honest_implicit_hq_poly_ind_cca2_u12_prob_le` and
  `honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le`. Each `bitVecPolyOraclePMF` instantiation
  assumes `m ≤ d*` and an injective domain encoding into `GaloisField 2 d*`.

## `Resampling`–`CollWeight` bridges

* `abs_pmf_tsum_sub_ite_mask_collWeight_le` and `kopis{768,1024}_resampling_collWeight_error_bound`
  combine `abs_pmf_tsum_sub_ite_mask_le` with `CollWeight`, and
  `kopis{768,1024}_collWeight_markov_badKey_le` derive Markov bad-key bounds.
* `kopis{768,1024}_implSampleRun_bitVecPolyOracle_collWeight_bridge` are conditional averaging
  lemmas: they accept arbitrary `pubOf`, `ctOf`, `cStarOf`, `F`, and `p` and assume a pointwise
  collision comparison `hcoll` rather than instantiating Kopis resampling unconditionally. All
  `CollWeight` bounds concern shared-`A` key-and-message-averaged collision weight under uniform `A`
  and unseeded `cbdSecretPMF`; they do not discharge fixed-key seeded spreadness
  (`AdmissibleKeySeededSpreadAssumptionA4`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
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

/-- An `involUnitary` whose transition reads `f` via a conditional single point (`none` skips
`f`). -/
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

/-- Rewrites the schedule indicator sum as `d * totalQueryCount sched i`. -/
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
/-- Exact `IsIndPoly (2 * (A.qRO .H_KDF + qD))` degree of Game 3's acceptance probability in
`hKdf`. -/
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

/-- **Game 3 `probImplG3` with `k`-wise uniform tables.** Exact equality after replacing the 6
non-`H_pk`, non-`H_FO` tables with `KWiseUniform` distributions. -/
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
/-- Exact distinguisher equality between `implGame34KeysDistPoly` and `implGame34KeysDist`
(implying identical `mlwrAdvantage`). -/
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
/-- Exact distinguisher equality between `implGame34CtDistPoly` and `implGame34CtDist` (implying
identical `mlwrAdvantage`). -/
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
tables of Game 3 (`probImplG3`), taking explicit injective domain encodings into
`GaloisField 2 d`. -/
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

/-- Lifts any finite `collWeight` bound into a masked `Resampling` bound. -/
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

/-! ## Complete 7-oracle `KWiseUniform` / `bitVecPolyOraclePMF` lift and end-to-end `*Poly` capstones

Extends the 6-oracle Game 3/4 lift above to:
1. All **7** non-`H_FO` auxiliary tables `(H_div, H_ct, H_ss, H_fb, H_pk, H_KDF, H_q)`, including
   `H_pk` with exact degree `2 * A.qRO .H_pk + M` (even across `pkHashNoCollPub`, `decompPubOp`,
   `ssFnRecOpt`, and `implicitHqRecordedOracle`, by pinning the `M` published-key values via
   `patchOnSet`). `H_FO` remains compressed as `D_FO` for online recording (see `SparseDFO.lean`).
2. All **6** reductions (`implOwCpaAdversary`, `implIntCtxtAdversary`, `implGame3GenSecretDist`,
   `implGame34KeysDist`, `implGame34CtDist`, and `implAeadIndCpaAdv`) with `0` statistical loss.
3. End-to-end `*Poly` IND-CCA2 + U-12 capstones (`honest_implicit_hq_poly_ind_cca2_u12_prob_le`
   and `honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le`) with explicit injective domain
   encodings into `GaloisField 2 d*` for all 7 tables.
4. Concrete `Resampling`–`CollWeight` bridges wired directly to `implSampleRunAllPoly` and
   `implSampleRun` (still concerning shared-`A` key-and-message-averaged collision weight under
   uniform `A` and unseeded `cbdSecretPMF`, not `AdmissibleKeySeededSpreadAssumptionA4`).
-/

section AllSevenPoly

/-! ### `patchOnSet` helpers for `programAt` and `H_pk` -/

/-- Override `f` on a finite set `S` with fixed values `v : S → Y`. -/
private def patchOnSet {α Y : Type*} [DecidableEq α] (S : Finset α) (v : S → Y)
    (f : α → Y) : α → Y :=
  fun x => if hx : x ∈ S then v ⟨x, hx⟩ else f x

/-- An `involUnitary` reading `patchOnSet S v f (pt s)` has degree bump at most `1` in `f`. -/
private theorem hasIndPolyStep_of_invol_eval1_patch {α Y S' : Type*}
    [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y]
    (S : Finset α) (v : S → Y) (step : S' → Y → S') (pt : S' → α) :
    HasIndPolyStep (α := α) (Y := Y) 1
      (fun f => involUnitary fun s => step s (patchOnSet S v f (pt s))) := by
  intro k ψ hψ s
  by_cases hmem : pt s ∈ S
  · have heq : (fun f : α → Y => involUnitary (fun s' => step s' (patchOnSet S v f (pt s'))) (ψ f) s) =
        fun f => ψ f (step s (v ⟨pt s, hmem⟩)) := by
      funext f; simp [involUnitary_apply, patchOnSet, hmem]
    rw [heq]; exact (hψ _).mono (Nat.le_succ k)
  · have hexp : ∀ f : α → Y,
        involUnitary (fun s' => step s' (patchOnSet S v f (pt s'))) (ψ f) s =
          ∑ y : Y, (if f (pt s) = y then (1 : ℂ) else 0) * ψ f (step s y) := by
      intro f
      rw [Finset.sum_eq_single (f (pt s))]
      · simp [involUnitary_apply, patchOnSet, hmem]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa only [hexp] using IsIndPoly.sum fun y => IsIndPoly.indicator_mul (pt s) y (hψ (step s y))

/-- Expanding a function `F : (α → Y) → ℂ` over the restriction of `f` to `S` (`S.card ≤ M`) adds
at most `M` to its `IsIndPoly` degree. -/
private theorem isIndPoly_of_patchOnSet {α Y : Type*}
    [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y]
    (S : Finset α) {d M : ℕ} (hcard : S.card ≤ M) {F : (α → Y) → ℂ}
    (hF : ∀ v : S → Y, IsIndPoly d (fun f => F (patchOnSet S v f))) :
    IsIndPoly (d + M) F := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  have hexp : ∀ f : α → Y, F f = ∑ v : S → Y,
      (∏ i : Fin S.card, if f (e i).1 = v (e i) then (1 : ℂ) else 0) * F (patchOnSet S v f) := by
    intro f
    rw [Finset.sum_eq_single (fun x : S => f x.1)]
    · have hpeq : patchOnSet S (fun x : S => f x.1) f = f := by
        funext x; by_cases hx : x ∈ S <;> simp [patchOnSet, hx]
      simp [hpeq]
    · intro v _ hv
      have ⟨x, hx⟩ : ∃ x : S, f x.1 ≠ v x := by
        by_contra hall; push Not at hall; exact hv (funext fun x => (hall x).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ (e.symm x)) (by simp only [Equiv.apply_symm_apply]; simp [hx]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : IsIndPoly (d + S.card) (fun f : α → Y => ∑ v : S → Y,
      (∏ i : Fin S.card, if f (e i).1 = v (e i) then (1 : ℂ) else 0) * F (patchOnSet S v f)) :=
    IsIndPoly.sum fun v =>
      HasIndPolyStep.prod_indicator_mul (fun i => (e i).1) (fun i => v (e i)) (hF v)
  rw [show (fun f : α → Y => ∑ v : S → Y,
      (∏ i : Fin S.card, if f (e i).1 = v (e i) then (1 : ℂ) else 0) * F (patchOnSet S v f)) = F from
    funext fun f => (hexp f).symm] at hsum
  exact hsum.mono (Nat.add_le_add_left hcard d)

/-! ### Prefix degree bound for `mixedStateBeforePos` -/

variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact upper degree bound of `mixedStateBeforePos` against a constant init state: bounded by
the full-schedule degree `qD * dRec + ∑ b, (sched b).map dStep |>.sum`. -/
private theorem isIndPoly_mixedStateBeforePos {α Y : Type*}
    [Fintype α] [Fintype Y] [DecidableEq Y]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : (α → Y) → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : (α → Y) → IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → (α → Y) → IOp (T := T) (m := m) (qD := qD) (W := W))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    (dStep : XiphosOracleId → ℕ) (dRec : ℕ)
    (hstep : ∀ j, HasIndPolyStep (dStep j) (fun f => mixedOracleStep2 xStar (H_rest f) (foOp f) (hssOp f) j))
    (hrec : ∀ r, HasIndPolyStep dRec (recOp r))
    (pos : Fin (qD + 1) × ℕ) (s : ImplBasis T m qD W) :
    IsIndPoly (qD * dRec + ∑ b : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b).map dStep).sum)
      (fun f => mixedStateBeforePos A pv xStar (H_rest f) (foOp f) (hssOp f)
        (fun r' => recOp r' f) init pos s) := by
  unfold mixedStateBeforePos
  rcases pos with ⟨⟨pv1, hlt1⟩, pv2⟩
  dsimp only
  let prevDeg := match pv1, hlt1 with
    | 0, _ => 0
    | k + 1, _ => k * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ k),
        (((A.toInteractiveQAlg pv).sched b).map dStep).sum + dRec
  let ψprev (f : α → Y) := match pv1, hlt1 with
    | 0, _ => init
    | k + 1, _ => recOp ⟨k, by omega⟩ f
        (mixedStateAtAux2 A pv xStar (H_rest f) (foOp f) (hssOp f)
          (fun r' => recOp r' f) init k (by omega))
  have hprev_le : prevDeg + (((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).map dStep).sum ≤
      qD * dRec + ∑ b : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b).map dStep).sum := by
    cases pv1 with
    | zero =>
      change 0 + (((A.toInteractiveQAlg pv).sched ⟨0, hlt1⟩).map dStep).sum ≤ _
      have hsingle : (((A.toInteractiveQAlg pv).sched ⟨0, hlt1⟩).map dStep).sum ≤
          ∑ b : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b).map dStep).sum :=
        Finset.single_le_sum (f := fun b : Fin (qD + 1) =>
          (((A.toInteractiveQAlg pv).sched b).map dStep).sum)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hlt1⟩ : Fin (qD + 1)))
      exact (zero_add _).le.trans (hsingle.trans (Nat.le_add_left _ _))
    | succ k =>
      change k * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ k),
            (((A.toInteractiveQAlg pv).sched b).map dStep).sum + dRec +
            (((A.toInteractiveQAlg pv).sched ⟨k + 1, hlt1⟩).map dStep).sum ≤ _
      have hnotmem : (⟨k + 1, hlt1⟩ : Fin (qD + 1)) ∉
          univ.filter (fun b : Fin (qD + 1) => b.val ≤ k) := by simp
      have hsub : (∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ k),
            (((A.toInteractiveQAlg pv).sched b).map dStep).sum) +
            (((A.toInteractiveQAlg pv).sched ⟨k + 1, hlt1⟩).map dStep).sum ≤
          ∑ b : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b).map dStep).sum := by
        have h := Finset.sum_le_univ_sum_of_nonneg (s := insert (⟨k + 1, hlt1⟩ : Fin (qD + 1))
          (univ.filter (fun b : Fin (qD + 1) => b.val ≤ k)))
          (f := fun b : Fin (qD + 1) => (((A.toInteractiveQAlg pv).sched b).map dStep).sum)
          (fun _ => Nat.zero_le _)
        rw [Finset.sum_insert hnotmem, add_comm] at h
        exact h
      have hk_mul : k * dRec + dRec ≤ qD * dRec := by
        have hk : k + 1 ≤ qD := Nat.le_of_lt_succ hlt1
        calc k * dRec + dRec = (k + 1) * dRec := by ring
          _ ≤ qD * dRec := Nat.mul_le_mul_right dRec hk
      calc k * dRec + ∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ k),
              (((A.toInteractiveQAlg pv).sched b).map dStep).sum + dRec +
              (((A.toInteractiveQAlg pv).sched ⟨k + 1, hlt1⟩).map dStep).sum
          = (k * dRec + dRec) + ((∑ b ∈ univ.filter (fun b : Fin (qD + 1) => b.val ≤ k),
              (((A.toInteractiveQAlg pv).sched b).map dStep).sum) +
              (((A.toInteractiveQAlg pv).sched ⟨k + 1, hlt1⟩).map dStep).sum) := by ring
        _ ≤ qD * dRec + ∑ b : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b).map dStep).sum :=
            Nat.add_le_add hk_mul hsub
  have hprev' : ∀ s', IsIndPoly prevDeg (fun f => ψprev f s') := by
    intro s'; dsimp only [ψprev, prevDeg]
    cases pv1 with
    | zero => exact IsIndPoly.const (init s')
    | succ k =>
      exact hrec ⟨k, by omega⟩ _ _
        (isIndPoly_mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init dStep dRec
          hstep hrec k (by omega)) s'
  split_ifs with hn
  · have hb := hasIndPolyStep_mixedBlockOpAux2_sum A pv xStar H_rest foOp hssOp dStep hstep
      ⟨pv1, hlt1⟩ pv2 (Nat.le_of_lt hn) prevDeg ψprev hprev' s
    have htake_le : ((((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).take pv2).map dStep).sum ≤
        (((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).map dStep).sum :=
      ((List.take_sublist _ _).map dStep).sum_le_sum fun _ _ => Nat.zero_le _
    exact hb.mono ((Nat.add_le_add_left htake_le prevDeg).trans hprev_le)
  · exact (hprev' s).mono ((Nat.le_add_right prevDeg _).trans hprev_le)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] [DecidableEq W] in
/-- Variant of `hasIndPolyStep_multiXor_const` allowing `H_rest f i = patchOnSet S v f ∘ e.symm`. -/
private theorem hasIndPolyStep_multiXor_patch {α : Type*} [Fintype α] [DecidableEq α]
    (i : XiphosOracleId) (e : α ≃ xiphosQDom T i)
    (S : Finset α) (v : S → BitVec m)
    (H_rest : (α → BitVec m) → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (hHi : i ≠ .H_FO)
    (hSelf : ∀ f, H_rest f ⟨i, hHi⟩ = fun x => patchOnSet S v f (e.symm x))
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
    let stepFn (x : ImplBasis T m qD W) (y : BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ := x
      (a, b, ((Function.update reg j ((reg j).1, (reg j).2 ^^^ y), w), rc), D)
    let pt (x : ImplBasis T m qD W) : α :=
      let ⟨_, _, ⟨⟨reg, _⟩, _⟩, _⟩ := x
      e.symm (reg j).1
    have heq : (fun f : α → BitVec m => mixedOracleStep2 xStar (H_rest f) foOp hssOp j) =
        fun f => involUnitary fun x : ImplBasis T m qD W => stepFn x (patchOnSet S v f (pt x)) := by
      funext f; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
      simp only [mixedOracleStep2, hHi, hHssNe, ↓reduceDIte, ↓reduceIte, hSelf, stepFn, pt]
      rfl
    rw [heq]
    exact hasIndPolyStep_of_invol_eval1_patch S v stepFn pt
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

/-! ### Exact 7-table degrees for `implG3StateRaw` (arbitrary linear measurement `P`) -/

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Indicator-polynomial degree bound for `implG3StateRaw` in `hPk` (`2 * A.qRO .H_pk + M`), masked
by `pkHashNoCollPub`. -/
theorem isIndPoly_g3_hPk (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_pk + M) (fun hPk =>
      if pkHashNoCollPub cfg pubKeys hPk then
        (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)
      else 0) := by
  classical
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  let S : Finset T.Pk := univ.image pubKeys
  have hS_card : S.card ≤ M := Finset.card_image_le.trans (by simp)
  refine isIndPoly_of_patchOnSet S hS_card fun v => ?_
  have hpk_eq : ∀ (hPk : T.Pk → BitVec m) (j : Fin M),
      patchOnSet S v hPk (pubKeys j) = v ⟨pubKeys j, Finset.mem_image_of_mem pubKeys (Finset.mem_univ j)⟩ :=
    fun hPk j => by
      dsimp only [patchOnSet]
      exact dite_eq_left (Finset.mem_image_of_mem pubKeys (Finset.mem_univ j))
  let pkFix : T.Pk → BitVec m := patchOnSet S v (fun _ => 0#m)
  have hpkFix_eq : ∀ j : Fin M,
      pkFix (pubKeys j) = v ⟨pubKeys j, Finset.mem_image_of_mem pubKeys (Finset.mem_univ j)⟩ :=
    fun j => hpk_eq (fun _ => 0#m) j
  have hnc_const : ∀ hPk : T.Pk → BitVec m,
      pkHashNoCollPub cfg pubKeys (patchOnSet S v hPk) ↔ pkHashNoCollPub cfg pubKeys pkFix := by
    intro hPk; unfold pkHashNoCollPub; simp_rw [hpk_eq, hpkFix_eq]
  have hhss_const : ∀ hPk : T.Pk → BitVec m,
      implCompHssStepOpt (qD := qD) (W := W) cfg pubKeys (patchOnSet S v hPk) none
        (ssFnRecOpt cfg pubKeys ctStar hCt (patchOnSet S v hPk) hSs hQ none none) =
      implCompHssStepOpt cfg pubKeys pkFix none
        (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none) := by
    intro hPk
    have hdp : decompPubOp (qD := qD) (W := W) cfg pubKeys (patchOnSet S v hPk) none =
        decompPubOp cfg pubKeys pkFix none := by
      unfold decompPubOp pubCoordList pubCoordFn; simp_rw [hpk_eq, hpkFix_eq]
    have hss : ssFnRecOpt cfg pubKeys ctStar hCt (patchOnSet S v hPk) hSs hQ none none =
        ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none := by
      funext p D; unfold ssFnRecOpt firstPublishedIdxNotCtStarOpt; simp_rw [hpk_eq, hpkFix_eq]
    unfold implCompHssStepOpt; rw [hdp, hss]
  have hrec_const : ∀ hPk : T.Pk → BitVec m,
      decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ (patchOnSet S v hPk) hKdf =
      decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ pkFix hKdf := by
    intro hPk; funext q D; unfold decapRespG3 implicitHqRecordedOracle; simp_rw [hpk_eq, hpkFix_eq]
  by_cases hnc : pkHashNoCollPub cfg pubKeys pkFix
  · have hsimp : (fun hPk : T.Pk → BitVec m =>
        if pkHashNoCollPub cfg pubKeys (patchOnSet S v hPk) then
          (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb
            (patchOnSet S v hPk) hKdf hQ) : ℂ)
        else 0) =
      fun hPk => (measProb P (mixedStateAtAux2 A pv (dummyAnchor cfg)
        (implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) hKdf)
        (compO m)
        (implCompHssStepOpt cfg pubKeys pkFix none
          (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none))
        (fun r => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ pkFix hKdf) r)
        (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)) qD (le_refl qD)) : ℂ) := by
      funext hPk
      rw [ite_eq_left ((hnc_const hPk).mpr hnc)]
      dsimp only [implG3StateRaw]; rw [hhss_const hPk, hrec_const hPk]
    rw [hsimp]
    have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
      (fun hPk => implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) hKdf)
      (fun _ => compO m)
      (fun _ => implCompHssStepOpt cfg pubKeys pkFix none
        (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none))
      (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ pkFix hKdf) r)
      (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
      (fun j => if j = .H_pk then 1 else 0) 0
      (fun j => hasIndPolyStep_multiXor_patch .H_pk (Equiv.refl _) S v
        (fun hPk => implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) hKdf)
        (by decide) (fun _ => rfl)
        (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
        (dummyAnchor cfg) _ _ (by decide) j)
      (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
    have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
      ext b; simp [Nat.le_of_lt_succ b.isLt]
    rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
    exact isIndPoly_measProb_of_coord P _ hst
  · have hsimp : (fun hPk : T.Pk → BitVec m =>
        if pkHashNoCollPub cfg pubKeys (patchOnSet S v hPk) then
          (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb
            (patchOnSet S v hPk) hKdf hQ) : ℂ)
        else 0) = fun _ => 0 := by
      funext hPk; rw [ite_eq_right (mt (hnc_const hPk).mp hnc)]
    rw [hsimp]; exact (IsIndPoly.const 0).mono (Nat.zero_le _)

omit [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Arbitrary-measurement version of `isIndPoly_g3_hDiv`. -/
private theorem isIndPoly_g3_hDiv_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_div) (fun hDiv =>
      (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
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
    (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem isIndPoly_g3_hFb_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_fb) (fun hFb =>
      (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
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
    (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] [DecidableEq W] in
private theorem hasIndPolyStep_implCompHssStepOpt_hSs (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (hCt : T.Ct → BitVec m)
    (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) :
    HasIndPolyStep 1 (fun hSs : LiveSsTbl T m =>
      implCompHssStepOpt (qD := qD) (W := W) cfg pubKeys hPk none
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) := by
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
        | some _ => simp [hD]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1_opt stepFn pt?
  have hd := HasIndPolyStep.const (α := T.Msg × T.CtHash) (Y := BitVec m)
    (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk none)
  simpa only [implCompHssStepOpt, zero_add, add_zero] using hd.comp (hxor_deg.comp hd)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] [DecidableEq W] in
private theorem hasIndPolyStep_implCompHssStepOpt_hQ (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (hCt : T.Ct → BitVec m)
    (hPk : T.Pk → BitVec m) (hSs : LiveSsTbl T m) :
    HasIndPolyStep 1 (fun hQ : T.Ct → BitVec m =>
      implCompHssStepOpt (qD := qD) (W := W) cfg pubKeys hPk none
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) := by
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
        | some _ => simp [hD]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1_opt stepFn pt?
  have hd := HasIndPolyStep.const (α := T.Ct) (Y := BitVec m)
    (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk none)
  simpa only [implCompHssStepOpt, zero_add, add_zero] using hd.comp (hxor_deg.comp hd)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] [DecidableEq W] in
private theorem hasIndPolyStep_implCompHssStepOpt_hCt (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (hPk : T.Pk → BitVec m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) :
    HasIndPolyStep M (fun hCt : T.Ct → BitVec m =>
      implCompHssStepOpt (qD := qD) (W := W) cfg pubKeys hPk none
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)) := by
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
  have hd := HasIndPolyStep.const (α := T.Ct) (Y := BitVec m)
    (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk none)
  simpa only [implCompHssStepOpt, zero_add, add_zero] using hd.comp (hxor_deg.comp hd)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem isIndPoly_g3_hSs_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_ss) (fun hSs =>
      (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  let hssOp (hSs : LiveSsTbl T m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun _ => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (fun _ => compO m) hssOp
    (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys ⟨cfg.epkStar, cStar, ctStar⟩ hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_ss then 1 else 0) 0
    (fun j => by
      by_cases hss : j = .H_ss
      · subst hss; simpa [mixedOracleStep2] using hasIndPolyStep_implCompHssStepOpt_hSs cfg pubKeys ctStar hCt hPk hQ
      · simp only [hss, ↓reduceIte]
        have heq : (fun hSs : LiveSsTbl T m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
              (compO m) (hssOp hSs) j) =
            fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
              (compO m) (hssOp (fun _ => 0#m)) j := by
          funext hSs; by_cases hfo : j = .H_FO <;> simp [mixedOracleStep2, hfo, hss]
        rw [heq]; exact HasIndPolyStep.const _)
    (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem isIndPoly_g3_hKdf_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * (A.qRO .H_KDF + qD)) (fun hKdf =>
      (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  have hrec_deg : ∀ r : Fin qD, HasIndPolyStep 1 (fun hKdf : LiveKdfTbl T m =>
      implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r) := fun r => by
    let pt (st : ImplBasis T m qD W) : T.ClassicalSS × T.Epk × T.SharedSecret :=
      let q := (A.toInteractiveQAlg pv).queryExtract r st.2.2.1.1
      (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, cfg.codec.toSharedSecretEquiv (hQ q.ctX))
    let stepFn (st : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b, ⟨s, rc⟩, D⟩ := st
      let q := (A.toInteractiveQAlg pv).queryExtract r s
      (a, b, (s, Function.update rc r (swapVal none
        (some (q, decapRespG3 cfg pubKeys qStar hQ hPk (fun _ => v) q D)) (rc r))), D)
    have heq : (fun hKdf : LiveKdfTbl T m =>
          implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r) =
        fun hKdf => involUnitary fun st => stepFn st (hKdf (pt st)) := by
      funext hKdf; ext ψ ⟨a, b, ⟨s, rc⟩, D⟩
      simp only [implRecUnitary, decapRespG3, implicitHqRecordedOracle, involUnitary_apply,
        stepFn, pt]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1 stepFn pt
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun hKdf => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (fun _ => compO m)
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
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem isIndPoly_g3_hQ_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * (A.qRO .H_ss + qD)) (fun hQ =>
      (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  let hssOp (hQ : T.Ct → BitVec m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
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
    (fun _ => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (fun _ => compO m) hssOp
    (fun r hQ => implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_ss then 1 else 0) 1
    (fun j => by
      by_cases hss : j = .H_ss
      · subst hss; simpa [mixedOracleStep2] using hasIndPolyStep_implCompHssStepOpt_hQ cfg pubKeys ctStar hCt hPk hSs
      · simp only [hss, ↓reduceIte]
        have heq : (fun hQ : T.Ct → BitVec m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
              (compO m) (hssOp hQ) j) =
            fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
              (compO m) (hssOp (fun _ => 0#m)) j := by
          funext hQ; by_cases hfo : j = .H_FO <;> simp [mixedOracleStep2, hfo, hss]
        rw [heq]; exact HasIndPolyStep.const _)
    hrec_deg qD (le_refl qD)
  have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
    ext b; simp [Nat.le_of_lt_succ b.isLt]
  rw [hfilt, mul_one, sum_map_ite_eq_mul_count, one_mul, add_comm] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem isIndPoly_g3_hCt_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) (fun hCt =>
      (measProb P (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)) := by
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, ⟨cfg.epkStar, cStar, ctStar⟩⟩
  let hssOp (hCt : T.Ct → BitVec m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let dStep : XiphosOracleId → ℕ := fun j => if j = .H_ct then 1 else if j = .H_ss then M else 0
  have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
    (fun hCt => implOtherTablesRaw hDiv hCt hFb hPk hKdf) (fun _ => compO m) hssOp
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
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
              (compO m) (hssOp hCt) .H_ct) =
            fun hCt => involUnitary fun x : ImplBasis T m qD W => stepFn x (hCt (pt x)) := by
          funext hCt; ext ψ ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩; rfl
        rw [heq]; simpa [dStep] using HasIndPolyStep.of_invol_eval1 stepFn pt
      · by_cases hss : j = .H_ss
        · subst hss; simpa [dStep, mixedOracleStep2] using hasIndPolyStep_implCompHssStepOpt_hCt cfg pubKeys ctStar hPk hSs hQ
        · simp only [dStep, hct, hss, ↓reduceIte]
          have heq : (fun hCt : T.Ct → BitVec m =>
              mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk hKdf)
                (compO m) (hssOp hCt) j) =
              fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv (fun _ => 0#m) hFb hPk hKdf)
                (compO m) (hssOp (fun _ => 0#m)) j := by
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
  exact isIndPoly_measProb_of_coord P _ hst

/-! ### Exact 7-table degrees for `implG2bStateBeforeRaw` (used by `implOwCpaAdversary`) -/

omit [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hDiv_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_div) (fun hDiv =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun hDiv => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (fun r _ => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_div then 1 else 0) 0
    (fun j => hasIndPolyStep_multiXor_const .H_div (Equiv.refl _)
      (fun hDiv => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (by decide) (fun _ => rfl)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    (fun _ => HasIndPolyStep.const _) pos
  rw [mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hFb_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_fb) (fun hFb =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun hFb => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (fun r _ => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_fb then 1 else 0) 0
    (fun j => hasIndPolyStep_multiXor_const .H_fb (Equiv.refl _)
      (fun hFb => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (by decide) (fun _ => rfl)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    (fun _ => HasIndPolyStep.const _) pos
  rw [mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hSs_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_ss) (fun hSs =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let hssOp (hSs : LiveSsTbl T m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun _ => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (fun _ => compO m) hssOp
    (fun r _ => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_ss then 1 else 0) 0
    (fun j => by
      by_cases hss : j = .H_ss
      · subst hss; simpa [mixedOracleStep2] using hasIndPolyStep_implCompHssStepOpt_hSs cfg pubKeys ctStar hCt hPk hQ
      · simp only [hss, ↓reduceIte]
        have heq : (fun hSs : LiveSsTbl T m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
              (compO m) (hssOp hSs) j) =
            fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
              (compO m) (hssOp (fun _ => 0#m)) j := by
          funext hSs; by_cases hfo : j = .H_FO <;> simp [mixedOracleStep2, hfo, hss]
        rw [heq]; exact HasIndPolyStep.const _)
    (fun _ => HasIndPolyStep.const _) pos
  rw [mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hKdf_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * (A.qRO .H_KDF + qD)) (fun hKdf =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let k0 : T.ClassicalSS × T.Epk × T.SharedSecret :=
    (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar)
  have hprog_eq : ∀ hKdf : LiveKdfTbl T m,
      programAt k0 kStarBits hKdf = patchOnSet {k0} (fun _ => kStarBits) hKdf := by
    intro hKdf; funext x
    by_cases hx : x = k0
    · subst hx; simp [programAt, patchOnSet]
    · simp [programAt, patchOnSet, hx]
  have hrec_deg : ∀ r : Fin qD, HasIndPolyStep 1 (fun hKdf : LiveKdfTbl T m =>
      implRecUnitary A pv (decapRespRec cfg pubKeys qStar
        (decapU12CtStarOracle cfg qStar kStar ssStar (programAt k0 kStarBits hKdf))
        hQ hPk (programAt k0 kStarBits hKdf)) r) := fun r => by
    let pt (st : ImplBasis T m qD W) : T.ClassicalSS × T.Epk × T.SharedSecret :=
      let q := (A.toInteractiveQAlg pv).queryExtract r st.2.2.1.1
      let ss := if q.ctX = qStar.ctX then ssStar else cfg.codec.toSharedSecretEquiv (hQ q.ctX)
      (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss)
    let stepFn (st : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
      let ⟨a, b', ⟨s, rc⟩, D⟩ := st
      let q := (A.toInteractiveQAlg pv).queryExtract r s
      (a, b', (s, Function.update rc r (swapVal none
        (some (q, decapRespRec cfg pubKeys qStar
          (decapU12CtStarOracle cfg qStar kStar ssStar (fun _ => v))
          hQ hPk (fun _ => v) q D)) (rc r))), D)
    have heq : (fun hKdf : LiveKdfTbl T m =>
          implRecUnitary A pv (decapRespRec cfg pubKeys qStar
            (decapU12CtStarOracle cfg qStar kStar ssStar (programAt k0 kStarBits hKdf))
            hQ hPk (programAt k0 kStarBits hKdf)) r) =
        fun hKdf => involUnitary fun st => stepFn st (patchOnSet {k0} (fun _ => kStarBits) hKdf (pt st)) := by
      funext hKdf; ext ψ ⟨a, b', ⟨s, rc⟩, D⟩
      simp only [implRecUnitary, involUnitary_apply, stepFn, pt, hprog_eq]
      let q := (A.toInteractiveQAlg pv).queryExtract r s
      by_cases hct : q.ctX = qStar.ctX
      · by_cases hepk : q.epk = qStar.epk <;>
          simp [decapRespRec, decapU12CtStarOracle, hct, hepk, q]
      · simp [decapRespRec, implicitHqRecordedOracle, hct, q]
    rw [heq]; exact hasIndPolyStep_of_invol_eval1_patch {k0} (fun _ => kStarBits) stepFn pt
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun hKdf => implOtherTablesRaw hDiv hCt hFb hPk (programAt k0 kStarBits hKdf))
    (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none))
    (fun r hKdf => implRecUnitary A pv (decapRespRec cfg pubKeys qStar
      (decapU12CtStarOracle cfg qStar kStar ssStar (programAt k0 kStarBits hKdf))
      hQ hPk (programAt k0 kStarBits hKdf)) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_KDF then 1 else 0) 1
    (fun j => hasIndPolyStep_multiXor_patch .H_KDF (Equiv.refl _) {k0} (fun _ => kStarBits)
      (fun hKdf => implOtherTablesRaw hDiv hCt hFb hPk (programAt k0 kStarBits hKdf))
      (by decide) (fun hKdf => hprog_eq hKdf)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    hrec_deg pos
  rw [mul_one, sum_map_ite_eq_mul_count, one_mul, add_comm] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hQ_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * (A.qRO .H_ss + qD)) (fun hQ =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let hssOp (hQ : T.Ct → BitVec m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  have hrec_deg : ∀ r : Fin qD, HasIndPolyStep 1 (fun hQ : T.Ct → BitVec m =>
      implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r) := fun r => by
    let stepFn (st : ImplBasis T m qD W) (v? : Option (BitVec m)) : ImplBasis T m qD W :=
      let ⟨a, b', ⟨s, rc⟩, D⟩ := st
      let q := (A.toInteractiveQAlg pv).queryExtract r s
      let resp := match v? with
        | none => ctStarD q
        | some v => implicitHqRecordedOracle cfg pubKeys qStar (fun _ => v) hPk kdfProg D q
      (a, b', (s, Function.update rc r (swapVal none (some (q, resp)) (rc r))), D)
    let pt? (st : ImplBasis T m qD W) : Option T.Ct :=
      let q := (A.toInteractiveQAlg pv).queryExtract r st.2.2.1.1
      if q.ctX = qStar.ctX then none else some q.ctX
    have heq : (fun hQ : T.Ct → BitVec m =>
          implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r) =
        fun hQ => involUnitary fun st => stepFn st ((pt? st).map hQ) := by
      funext hQ; ext ψ ⟨a, b', ⟨s, rc⟩, D⟩
      simp only [implRecUnitary, involUnitary_apply, stepFn, pt?]
      by_cases hct : ((A.toInteractiveQAlg pv).queryExtract r s).ctX = qStar.ctX
      · simp [decapRespRec, hct]
      · simp [decapRespRec, implicitHqRecordedOracle, hct]
    rw [heq]; exact HasIndPolyStep.of_invol_eval1_opt stepFn pt?
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun _ => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (fun _ => compO m) hssOp
    (fun r hQ => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_ss then 1 else 0) 1
    (fun j => by
      by_cases hss : j = .H_ss
      · subst hss; simpa [mixedOracleStep2] using hasIndPolyStep_implCompHssStepOpt_hQ cfg pubKeys ctStar hCt hPk hSs
      · simp only [hss, ↓reduceIte]
        have heq : (fun hQ : T.Ct → BitVec m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
              (compO m) (hssOp hQ) j) =
            fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
              (compO m) (hssOp (fun _ => 0#m)) j := by
          funext hQ; by_cases hfo : j = .H_FO <;> simp [mixedOracleStep2, hfo, hss]
        rw [heq]; exact HasIndPolyStep.const _)
    hrec_deg pos
  rw [mul_one, sum_map_ite_eq_mul_count, one_mul, add_comm] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hCt_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) (fun hCt =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let hssOp (hCt : T.Ct → BitVec m) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    implCompHssStepOpt cfg pubKeys hPk none (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let dStep : XiphosOracleId → ℕ := fun j => if j = .H_ct then 1 else if j = .H_ss then M else 0
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun hCt => implOtherTablesRaw hDiv hCt hFb hPk kdfProg) (fun _ => compO m) hssOp
    (fun r _ => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    dStep 0
    (fun j => by
      by_cases hct : j = .H_ct
      · subst hct
        let stepFn (x : ImplBasis T m qD W) (v : BitVec m) : ImplBasis T m qD W :=
          let ⟨a, b', ⟨⟨reg, w⟩, rc⟩, D⟩ := x
          (a, b', ((Function.update reg .H_ct ((reg .H_ct).1, (reg .H_ct).2 ^^^ v), w), rc), D)
        let pt (x : ImplBasis T m qD W) : T.Ct :=
          let ⟨_, _, ⟨⟨reg, _⟩, _⟩, _⟩ := x
          (reg .H_ct).1
        have heq : (fun hCt : T.Ct → BitVec m =>
            mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
              (compO m) (hssOp hCt) .H_ct) =
            fun hCt => involUnitary fun x : ImplBasis T m qD W => stepFn x (hCt (pt x)) := by
          funext hCt; ext ψ ⟨a, b', ⟨⟨reg, w⟩, rc⟩, D⟩; rfl
        rw [heq]; simpa [dStep] using HasIndPolyStep.of_invol_eval1 stepFn pt
      · by_cases hss : j = .H_ss
        · subst hss; simpa [dStep, mixedOracleStep2] using hasIndPolyStep_implCompHssStepOpt_hCt cfg pubKeys ctStar hPk hSs hQ
        · simp only [dStep, hct, hss, ↓reduceIte]
          have heq : (fun hCt : T.Ct → BitVec m =>
              mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv hCt hFb hPk kdfProg)
                (compO m) (hssOp hCt) j) =
              fun _ => mixedOracleStep2 (dummyAnchor cfg) (implOtherTablesRaw hDiv (fun _ => 0#m) hFb hPk kdfProg)
                (compO m) (hssOp (fun _ => 0#m)) j := by
            funext hCt; cases j <;> simp_all [mixedOracleStep2, implOtherTablesRaw]
          rw [heq]; exact HasIndPolyStep.const _)
    (fun _ => HasIndPolyStep.const _) pos
  have hsum_eq : (∑ b' : Fin (qD + 1), (((A.toInteractiveQAlg pv).sched b').map dStep).sum) =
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
  rw [mul_zero, zero_add, hsum_eq] at hst
  exact isIndPoly_measProb_of_coord P _ hst

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem isIndPoly_g2bBefore_hPk_P (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m)
    (pos : Fin (qD + 1) × ℕ) (P : IOp (T := T) (m := m) (qD := qD) (W := W)) :
    IsIndPoly (2 * A.qRO .H_pk + M) (fun hPk =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb hPk hKdf hQ pos) : ℂ)) := by
  classical
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let S : Finset T.Pk := univ.image pubKeys
  have hS_card : S.card ≤ M := Finset.card_image_le.trans (by simp)
  refine isIndPoly_of_patchOnSet S hS_card fun v => ?_
  have hpk_eq : ∀ (hPk : T.Pk → BitVec m) (j : Fin M),
      patchOnSet S v hPk (pubKeys j) = v ⟨pubKeys j, Finset.mem_image_of_mem pubKeys (Finset.mem_univ j)⟩ :=
    fun hPk j => by
      dsimp only [patchOnSet]
      exact dite_eq_left (Finset.mem_image_of_mem pubKeys (Finset.mem_univ j))
  let pkFix : T.Pk → BitVec m := patchOnSet S v (fun _ => 0#m)
  have hpkFix_eq : ∀ j : Fin M,
      pkFix (pubKeys j) = v ⟨pubKeys j, Finset.mem_image_of_mem pubKeys (Finset.mem_univ j)⟩ :=
    fun j => hpk_eq (fun _ => 0#m) j
  have hhss_const : ∀ hPk : T.Pk → BitVec m,
      implCompHssStepOpt (qD := qD) (W := W) cfg pubKeys (patchOnSet S v hPk) none
        (ssFnRecOpt cfg pubKeys ctStar hCt (patchOnSet S v hPk) hSs hQ none none) =
      implCompHssStepOpt cfg pubKeys pkFix none
        (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none) := by
    intro hPk
    have hdp : decompPubOp (qD := qD) (W := W) cfg pubKeys (patchOnSet S v hPk) none =
        decompPubOp cfg pubKeys pkFix none := by
      unfold decompPubOp pubCoordList pubCoordFn; simp_rw [hpk_eq, hpkFix_eq]
    have hss : ssFnRecOpt cfg pubKeys ctStar hCt (patchOnSet S v hPk) hSs hQ none none =
        ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none := by
      funext p D; unfold ssFnRecOpt firstPublishedIdxNotCtStarOpt; simp_rw [hpk_eq, hpkFix_eq]
    unfold implCompHssStepOpt; rw [hdp, hss]
  have hrec_const : ∀ hPk : T.Pk → BitVec m,
      decapRespRec cfg pubKeys qStar ctStarD hQ (patchOnSet S v hPk) kdfProg =
      decapRespRec cfg pubKeys qStar ctStarD hQ pkFix kdfProg := by
    intro hPk; funext q D; unfold decapRespRec implicitHqRecordedOracle; simp_rw [hpk_eq, hpkFix_eq]
  have hsimp : (fun hPk : T.Pk → BitVec m =>
      (measProb P (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
        hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ pos) : ℂ)) =
    fun hPk => (measProb P (mixedStateBeforePos A pv (dummyAnchor cfg)
      (implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) kdfProg) (compO m)
      (implCompHssStepOpt cfg pubKeys pkFix none (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none))
      (fun r => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ pkFix kdfProg) r)
      (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)) pos) : ℂ) := by
    funext hPk; dsimp only [implG2bStateBeforeRaw]; rw [hhss_const hPk, hrec_const hPk]
  rw [hsimp]
  have hst := isIndPoly_mixedStateBeforePos A pv (dummyAnchor cfg)
    (fun hPk => implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) kdfProg)
    (fun _ => compO m)
    (fun _ => implCompHssStepOpt cfg pubKeys pkFix none (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none))
    (fun r _ => implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ pkFix kdfProg) r)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
    (fun j => if j = .H_pk then 1 else 0) 0
    (fun j => hasIndPolyStep_multiXor_patch .H_pk (Equiv.refl _) S v
      (fun hPk => implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) kdfProg)
      (by decide) (fun _ => rfl)
      (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
      (dummyAnchor cfg) _ _ (by decide) j)
    (fun _ => HasIndPolyStep.const _) pos
  rw [mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
  exact isIndPoly_measProb_of_coord P _ hst

/-! ### Master 7-table `PMF` swap lemma -/

/-- Replace all 7 auxiliary table binds in `implBind7Tables` (`H_div, H_ct, H_ss, H_fb, H_pk,
H_KDF, H_q`) with arbitrary `PMF`s. `H_FO` stays compressed as `D_FO`. -/
noncomputable def implBind7TablesAllPoly {β : Type*} (cfg : HonestQromConfig T M m)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m))
    (f : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
         (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β) : PMF β :=
  let _ := cfg
  μDiv.bind fun hDiv =>
  μCt.bind fun hCt =>
  μSs.bind fun hSs =>
  μFb.bind fun hFb =>
  μPk.bind fun hPk =>
  μKdf.bind fun hKdf =>
  μQ.bind fun hQ =>
    f hDiv hCt hSs hFb hPk hKdf hQ

/-- Real probability expansion for a `PMF.bind` on a finite domain at any output `y : β`. -/
private theorem pmf_bind_apply_toReal_sum {α β : Type*} [Fintype α]
    (ν : PMF α) (g : α → PMF β) (y : β) :
    ((ν.bind g) y).toReal = ∑ a : α, (ν a).toReal * (g a y).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one ν a))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (g a) y))]
  exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul

/-- Two `PMF β` distributions agree when their real probabilities agree at every `y : β`. -/
private theorem pmf_ext_of_toReal {β : Type*} {μ₁ μ₂ : PMF β}
    (h : ∀ y : β, (μ₁ y).toReal = (μ₂ y).toReal) : μ₁ = μ₂ := by
  ext y
  exact (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ₁ y))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ₂ y))).mp (h y)

omit [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.PkHash] [Fintype T.FoRand] in
/-- **Master 7-table `KWiseUniform` equivalence.** Replaces all 7 tables in `implBind7Tables`
simultaneously with zero error whenever every output probability `(g ... y).toReal` is an
indicator polynomial of the corresponding degree in each table. -/
theorem implBind7TablesAllPoly_eq_of_isIndPoly {β : Type*} (cfg : HonestQromConfig T M m)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform dDiv μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform dCt μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform dSs μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform dFb μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform dPk μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform dKdf μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform dQ μQ)
    (g : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
         (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β)
    (hDivP : ∀ hCt hSs hFb hPk hKdf hQ y, IsIndPoly dDiv (fun hDiv => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ)))
    (hCtP : ∀ hDiv hSs hFb hPk hKdf hQ y, IsIndPoly dCt (fun hCt => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ)))
    (hSsP : ∀ hDiv hCt hFb hPk hKdf hQ y, IsIndPoly dSs (fun hSs => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ)))
    (hFbP : ∀ hDiv hCt hSs hPk hKdf hQ y, IsIndPoly dFb (fun hFb => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ)))
    (hPkP : ∀ hDiv hCt hSs hFb hKdf hQ y, IsIndPoly dPk (fun hPk => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ)))
    (hKdfP : ∀ hDiv hCt hSs hFb hPk hQ y, IsIndPoly dKdf (fun hKdf => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ)))
    (hQP : ∀ hDiv hCt hSs hFb hPk hKdf y, IsIndPoly dQ (fun hQ => ((g hDiv hCt hSs hFb hPk hKdf hQ y).toReal : ℂ))) :
    implBind7TablesAllPoly cfg μDiv μCt μSs μFb μPk μKdf μQ g = implBind7Tables cfg g := by
  refine pmf_ext_of_toReal fun y => ?_
  have hexp : ∀ (νDiv : PMF (LiveDivTbl T m)) (νCt : PMF (T.Ct → BitVec m))
      (νSs : PMF (LiveSsTbl T m)) (νFb : PMF (LiveFbTbl T m))
      (νPk : PMF (T.Pk → BitVec m)) (νKdf : PMF (LiveKdfTbl T m))
      (νQ : PMF (T.Ct → BitVec m)),
      ((implBind7TablesAllPoly cfg νDiv νCt νSs νFb νPk νKdf νQ g) y).toReal =
        ∑ hDiv, (νDiv hDiv).toReal * ∑ hCt, (νCt hCt).toReal *
        ∑ hSs, (νSs hSs).toReal * ∑ hFb, (νFb hFb).toReal *
        ∑ hPk, (νPk hPk).toReal * ∑ hKdf, (νKdf hKdf).toReal *
        ∑ hQ, (νQ hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal := by
    intro νDiv νCt νSs νFb νPk νKdf νQ
    dsimp only [implBind7TablesAllPoly]
    rw [pmf_bind_apply_toReal_sum]; refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    rw [pmf_bind_apply_toReal_sum]; refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    rw [pmf_bind_apply_toReal_sum]; refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    rw [pmf_bind_apply_toReal_sum]; refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    rw [pmf_bind_apply_toReal_sum]; refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    rw [pmf_bind_apply_toReal_sum]; refine Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
    exact pmf_bind_apply_toReal_sum _ _ y
  change ((implBind7TablesAllPoly cfg μDiv μCt μSs μFb μPk μKdf μQ g) y).toReal =
    ((implBind7TablesAllPoly cfg (uniform _) (uniform _) (uniform _) (uniform _)
      (uniform _) (uniform _) (uniform _) g) y).toReal
  rw [hexp, hexp]
  have eQ : ∀ hDiv hCt hSs hFb hPk hKdf,
      ∑ hQ, (μQ hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal =
      ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal :=
    fun hDiv hCt hSs hFb hPk hKdf => (hQP hDiv hCt hSs hFb hPk hKdf y).expect_re_eq hQU
  simp_rw [eQ]
  have eKdf : ∀ hDiv hCt hSs hFb hPk,
      ∑ hKdf, (μKdf hKdf).toReal * ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
        (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal =
      ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal * ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
        (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal :=
    fun hDiv hCt hSs hFb hPk => pmf_sum_swap_eq μKdf (uniform _) (uniform _)
      (fun hKdf hQ => (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal)
      fun hQ => (hKdfP hDiv hCt hSs hFb hPk hQ y).expect_re_eq hKdfU
  simp_rw [eKdf]
  have ePk : ∀ hDiv hCt hSs hFb,
      ∑ hPk, (μPk hPk).toReal * ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal =
      ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal * ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal :=
    fun hDiv hCt hSs hFb =>
      pmf_sum_swap_eq μPk (uniform _) (uniform _)
        (fun hPk hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hKdf =>
      pmf_sum_swap_eq μPk (uniform _) (uniform _)
        (fun hPk hQ => (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal)
        fun hQ => (hPkP hDiv hCt hSs hFb hKdf hQ y).expect_re_eq hPkU
  simp_rw [ePk]
  have eFb : ∀ hDiv hCt hSs,
      ∑ hFb, (μFb hFb).toReal * ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal =
      ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal * ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal :=
    fun hDiv hCt hSs =>
      pmf_sum_swap_eq μFb (uniform _) (uniform _)
        (fun hFb hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hPk =>
      pmf_sum_swap_eq μFb (uniform _) (uniform _)
        (fun hFb hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hKdf =>
      pmf_sum_swap_eq μFb (uniform _) (uniform _)
        (fun hFb hQ => (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal)
        fun hQ => (hFbP hDiv hCt hSs hPk hKdf hQ y).expect_re_eq hFbU
  simp_rw [eFb]
  have eSs : ∀ hDiv hCt,
      ∑ hSs, (μSs hSs).toReal * ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal =
      ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal * ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal :=
    fun hDiv hCt =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hFb => ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
          ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hFb =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hPk =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hKdf =>
      pmf_sum_swap_eq μSs (uniform _) (uniform _)
        (fun hSs hQ => (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal)
        fun hQ => (hSsP hDiv hCt hFb hPk hKdf hQ y).expect_re_eq hSsU
  simp_rw [eSs]
  have eCt : ∀ hDiv,
      ∑ hCt, (μCt hCt).toReal * ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal *
        ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal =
      ∑ hCt, (uniform (T.Ct → BitVec m) hCt).toReal * ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal *
        ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal :=
    fun hDiv =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hSs => ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
          ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
          ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hSs =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hFb => ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
          ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hFb =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
          ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hPk =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
          (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hKdf =>
      pmf_sum_swap_eq μCt (uniform _) (uniform _)
        (fun hCt hQ => (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal)
        fun hQ => (hCtP hDiv hSs hFb hPk hKdf hQ y).expect_re_eq hCtU
  simp_rw [eCt]
  refine pmf_sum_swap_eq μDiv (uniform _) (uniform _)
    (fun hDiv hCt => ∑ hSs, (uniform (LiveSsTbl T m) hSs).toReal *
      ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
      ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
      ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
      ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hCt =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hSs => ∑ hFb, (uniform (LiveFbTbl T m) hFb).toReal *
        ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hSs =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hFb => ∑ hPk, (uniform (T.Pk → BitVec m) hPk).toReal *
        ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hFb =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hPk => ∑ hKdf, (uniform (LiveKdfTbl T m) hKdf).toReal *
        ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal * (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hPk =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hKdf => ∑ hQ, (uniform (T.Ct → BitVec m) hQ).toReal *
        (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal) fun hKdf =>
    pmf_sum_swap_eq μDiv (uniform _) (uniform _)
      (fun hDiv hQ => (g hDiv hCt hSs hFb hPk hKdf hQ y).toReal)
      fun hQ => (hDivP hCt hSs hFb hPk hKdf hQ y).expect_re_eq hDivU

/-- Helper: `bernoulliPMF p` probability at `y : Bool` is `p` at `true` and `1 - p` at `false`. -/
private theorem isIndPoly_bernoulli_apply {α Y : Type*}
    [Fintype α] [Fintype Y] [DecidableEq Y] {d : ℕ}
    (p : (α → Y) → ℝ) {hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1}
    (hP : IsIndPoly d (fun f => (p f : ℂ))) (y : Bool) :
    IsIndPoly d (fun f => ((bernoulliPMF (p f) (hp f).1 (hp f).2 y).toReal : ℂ)) := by
  cases y
  · have heq : (fun f => ((bernoulliPMF (p f) (hp f).1 (hp f).2 false).toReal : ℂ)) =
        fun f => (1 : ℂ) + (-1 : ℂ) * (p f : ℂ) := by
      funext f
      have hf : (bernoulliPMF (p f) (hp f).1 (hp f).2 false).toReal = 1 - p f := by
        change (ENNReal.ofReal (1 - p f)).toReal = 1 - p f
        exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hp f).2)
      rw [hf]; push_cast; ring
    rw [heq]
    exact ((IsIndPoly.const (1 : ℂ)).mono (Nat.zero_le d)).add (IsIndPoly.smul (-1) hP)
  · have heq : (fun f => ((bernoulliPMF (p f) (hp f).1 (hp f).2 true).toReal : ℂ)) =
        fun f => (p f : ℂ) := by
      funext f
      have hf : (bernoulliPMF (p f) (hp f).1 (hp f).2 true).toReal = p f := by
        change (ENNReal.ofReal (p f)).toReal = p f
        exact ENNReal.toReal_ofReal (hp f).1
      rw [hf]
    rwa [heq]

/-- Helper: `if cond then (measProb P ψ : ℂ) else 0` preserves `IsIndPoly` when `cond` is constant. -/
private theorem isIndPoly_ite_const {α Y : Type*}
    [Fintype α] [Fintype Y] [DecidableEq Y] {d : ℕ} (c : Prop) [Decidable c]
    {F : (α → Y) → ℂ} (hF : IsIndPoly d F) :
    IsIndPoly d (fun f => if c then F f else 0) := by
  by_cases hc : c
  · simpa [hc] using hF
  · simpa [hc] using (IsIndPoly.const (0 : ℂ)).mono (Nat.zero_le d)

/-! ### All 7-oracle `*AllPoly` definitions and `0`-loss equalities -/

/-- `implSampleRun` with ALL 7 non-`H_FO` tables `(H_div, H_ct, H_ss, H_fb, H_pk, H_KDF, H_q)`
drawn from `μDiv, μCt, μSs, μFb, μPk, μKdf, μQ`. -/
noncomputable def implSampleRunAllPoly (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m))
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt) : PMF Bool :=
  let _ := b
  implBind7TablesAllPoly cfg μDiv μCt μSs μFb μPk μKdf μQ fun hDiv hCt hSs hFb hPk hKdf hQ =>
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
/-- **Exact `PMF Bool` equivalence with all 7 non-`H_FO` tables `k`-wise uniform.** -/
theorem implSampleRunAllPoly_eq (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt) :
    implSampleRunAllPoly cfg A b μDiv μCt μSs μFb μPk μKdf μQ pubKeys ctStar cStar =
      implSampleRun cfg A b pubKeys ctStar cStar := by
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  have hp_fn : ∀ hDiv hCt hSs hFb hPk hKdf hQ,
      let p : ℝ := if pkHashNoCollPub cfg pubKeys hPk then
        measProb (implCompOutProj A pv) (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
        else 0
      0 ≤ p ∧ p ≤ 1 := by
    intro hDiv hCt hSs hFb hPk hKdf hQ p
    dsimp only [p]; split_ifs
    · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
        dsimp only [implG3StateRaw]
        rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
          norm_mixedInitState_ihq])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hcast : ∀ {α Y : Type} [Fintype α] [Fintype Y] [DecidableEq Y] {d : ℕ}
      (c : Prop) [Decidable c] (f : (α → Y) → ℝ),
      IsIndPoly d (fun x => if c then (f x : ℂ) else 0) →
      IsIndPoly d (fun x => ((if c then f x else 0 : ℝ) : ℂ)) := by
    intro α Y _ _ _ d c _ f h
    have heq : (fun x => ((if c then f x else 0 : ℝ) : ℂ)) = fun x => if c then (f x : ℂ) else 0 :=
      funext fun x => by by_cases hc : c <;> simp [hc]
    rwa [heq]
  refine implBind7TablesAllPoly_eq_of_isIndPoly cfg hDivU hCtU hSsU hFbU hPkU hKdfU hQU _
    (fun hCt hSs hFb hPk hKdf hQ y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn f hCt hSs hFb hPk hKdf hQ)
      (hcast _ _ (isIndPoly_ite_const _ (isIndPoly_g3_hDiv_P cfg A pubKeys ctStar cStar hCt hSs hFb hPk hKdf hQ (implCompOutProj A pv)))) y)
    (fun hDiv hSs hFb hPk hKdf hQ y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn hDiv f hSs hFb hPk hKdf hQ)
      (hcast _ _ (isIndPoly_ite_const _ (isIndPoly_g3_hCt_P cfg A pubKeys ctStar cStar hDiv hSs hFb hPk hKdf hQ (implCompOutProj A pv)))) y)
    (fun hDiv hCt hFb hPk hKdf hQ y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn hDiv hCt f hFb hPk hKdf hQ)
      (hcast _ _ (isIndPoly_ite_const _ (isIndPoly_g3_hSs_P cfg A pubKeys ctStar cStar hDiv hCt hFb hPk hKdf hQ (implCompOutProj A pv)))) y)
    (fun hDiv hCt hSs hPk hKdf hQ y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn hDiv hCt hSs f hPk hKdf hQ)
      (hcast _ _ (isIndPoly_ite_const _ (isIndPoly_g3_hFb_P cfg A pubKeys ctStar cStar hDiv hCt hSs hPk hKdf hQ (implCompOutProj A pv)))) y)
    (fun hDiv hCt hSs hFb hKdf hQ y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn hDiv hCt hSs hFb f hKdf hQ) (by
      have h := isIndPoly_g3_hPk cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hKdf hQ (implCompOutProj A pv)
      have heq : (fun hPk => ((if pkHashNoCollPub cfg pubKeys hPk then
          measProb (implCompOutProj A pv) (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
          else 0 : ℝ) : ℂ)) =
        fun hPk => if pkHashNoCollPub cfg pubKeys hPk then
          (measProb (implCompOutProj A pv) (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ) : ℂ)
          else 0 := funext fun hPk => by by_cases hc : pkHashNoCollPub cfg pubKeys hPk <;> simp [hc]
      rwa [heq]) y)
    (fun hDiv hCt hSs hFb hPk hQ y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn hDiv hCt hSs hFb hPk f hQ)
      (hcast _ _ (isIndPoly_ite_const _ (isIndPoly_g3_hKdf_P cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hQ (implCompOutProj A pv)))) y)
    (fun hDiv hCt hSs hFb hPk hKdf y => isIndPoly_bernoulli_apply _
      (hp := fun f => hp_fn hDiv hCt hSs hFb hPk hKdf f)
      (hcast _ _ (isIndPoly_ite_const _ (isIndPoly_g3_hQ_P cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf (implCompOutProj A pv)))) y)

/-- 7-oracle polynomial-table variant of `implOwCpaAdversary`. -/
noncomputable def implOwCpaAdversaryAllPoly {Sample CtU CtTag : Type}
    (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m)) :
    MKeyOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M := by
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  exact
    { challengeIdx := cfg.challengeIdx
      guess := fun inst ctRaw =>
        let pubKeys := fun j => encodePk (inst.1 j) (inst.2 j)
        let ctStar := encodeCt ctRaw
        (uniform (BitVec m)).bind fun ssStarBits =>
        (uniform (BitVec m)).bind fun kStarBits =>
        implBind7TablesAllPoly cfg μDiv μCt μSs μFb μPk μKdf μQ
          fun hDiv hCt hSs hFb hPk hKdf hQ =>
            let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
            let kStar := cfg.codec.toAeadKeyEquiv kStarBits
            let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
            let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
            let hlen := schedMatchingPos_foSs_length A pv
            (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
              let pos := (schedMatchingPos A pv isFoOrSs)[kIdx.val]'(by omega)
              let j := schedIdAt A pv pos
              let φ := implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
                hDiv hCt hSs hFb hPk hKdf hQ pos
              have hφ : ‖φ‖ = 1 := by
                dsimp only [φ, implG2bStateBeforeRaw]
                rw [mixedStateBeforePos_norm A _ _ _ (compO_isUnitary m)
                  (implCompHssStepOpt_isUnitary _ _ _ _ _)
                  (fun r => implRecUnitary_isUnitary _ _ _ r),
                  norm_mixedInitState_ihq]
              measureFoSsMsgPMF j φ hφ }

omit [Fintype T.FoRand] in
/-- Exact equality `implOwCpaAdversaryAllPoly = implOwCpaAdversary` under 7 `KWiseUniform`
tables (`0` loss on every `(inst, ctRaw)`). -/
theorem implOwCpaAdversaryAllPoly_eq {Sample CtU CtTag : Type}
    (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implOwCpaAdversaryAllPoly cfg encodePk encodeCt A b hqPos μDiv μCt μSs μFb μPk μKdf μQ =
      implOwCpaAdversary cfg encodePk encodeCt A b hqPos := by
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  have hguess : ∀ inst ctRaw,
      (implOwCpaAdversaryAllPoly cfg encodePk encodeCt A b hqPos μDiv μCt μSs μFb μPk μKdf μQ).guess inst ctRaw =
      (implOwCpaAdversary cfg encodePk encodeCt A b hqPos).guess inst ctRaw := by
    intro inst ctRaw
    dsimp only [implOwCpaAdversaryAllPoly, implOwCpaAdversary]
    refine congrArg ((uniform (BitVec m)).bind ·) (funext fun ssStarBits =>
      congrArg ((uniform (BitVec m)).bind ·) (funext fun kStarBits => ?_))
    let pubKeys := fun j => encodePk (inst.1 j) (inst.2 j)
    let ctStar := encodeCt ctRaw
    let kStar := cfg.codec.toAeadKeyEquiv kStarBits
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let hlen := schedMatchingPos_foSs_length A pv
    have hmeas_eq : ∀ (j : XiphosOracleId) (φ : ISt (T := T) (m := m) (qD := qD) (W := W))
        (hφ : ‖φ‖ = 1) (msg : T.Msg),
        ((measureFoSsMsgPMF j φ hφ msg).toReal : ℂ) = (measProb (foSsMsgProj msg j) φ : ℂ) := by
      intro j φ hφ msg
      have : measureFoSsMsgPMF j φ hφ msg = ENNReal.ofReal (‖foSsMsgProj msg j φ‖ ^ 2) := rfl
      rw [this, ENNReal.toReal_ofReal (sq_nonneg _)]; rfl
    have hsum_deg : ∀ {α Y : Type} [Fintype α] [Fintype Y] [DecidableEq Y] {d : ℕ}
        (φFn : (α → Y) → Fin (A.qRO .H_FO + A.qRO .H_ss) → ISt (T := T) (m := m) (qD := qD) (W := W))
        (hφFn : ∀ f kIdx, ‖φFn f kIdx‖ = 1)
        (jFn : Fin (A.qRO .H_FO + A.qRO .H_ss) → XiphosOracleId) (msg : T.Msg),
        (∀ kIdx, IsIndPoly d (fun f => (measProb (foSsMsgProj msg (jFn kIdx)) (φFn f kIdx) : ℂ))) →
        IsIndPoly d (fun f => ((((uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
          measureFoSsMsgPMF (jFn kIdx) (φFn f kIdx) (hφFn f kIdx)) msg).toReal : ℂ)) := by
      intro α Y _ _ _ d φFn hφFn jFn msg hdeg
      have heq : (fun f => ((((uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
            measureFoSsMsgPMF (jFn kIdx) (φFn f kIdx) (hφFn f kIdx)) msg).toReal : ℂ)) =
          fun f => ∑ kIdx : Fin (A.qRO .H_FO + A.qRO .H_ss),
            (((uniform (Fin (A.qRO .H_FO + A.qRO .H_ss)) kIdx).toReal : ℂ)) *
              (measProb (foSsMsgProj msg (jFn kIdx)) (φFn f kIdx) : ℂ) := by
        funext f
        rw [pmf_bind_apply_toReal_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun kIdx _ => ?_
        rw [Complex.ofReal_mul, hmeas_eq]
      rw [heq]
      exact IsIndPoly.sum fun kIdx => IsIndPoly.smul _ (hdeg kIdx)
    exact implBind7TablesAllPoly_eq_of_isIndPoly cfg hDivU hCtU hSsU hFbU hPkU hKdfU hQU _
      (fun hCt hSs hFb hPk hKdf hQ msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hDiv_P cfg A b pubKeys ctStar ssStarBits kStarBits hCt hSs hFb hPk hKdf hQ _ _)
      (fun hDiv hSs hFb hPk hKdf hQ msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hCt_P cfg A b pubKeys ctStar ssStarBits kStarBits hDiv hSs hFb hPk hKdf hQ _ _)
      (fun hDiv hCt hFb hPk hKdf hQ msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hSs_P cfg A b pubKeys ctStar ssStarBits kStarBits hDiv hCt hFb hPk hKdf hQ _ _)
      (fun hDiv hCt hSs hPk hKdf hQ msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hFb_P cfg A b pubKeys ctStar ssStarBits kStarBits hDiv hCt hSs hPk hKdf hQ _ _)
      (fun hDiv hCt hSs hFb hKdf hQ msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hPk_P cfg A b pubKeys ctStar ssStarBits kStarBits hDiv hCt hSs hFb hKdf hQ _ _)
      (fun hDiv hCt hSs hFb hPk hQ msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hKdf_P cfg A b pubKeys ctStar ssStarBits kStarBits hDiv hCt hSs hFb hPk hQ _ _)
      (fun hDiv hCt hSs hFb hPk hKdf msg => hsum_deg _ _ _ msg fun kIdx =>
        isIndPoly_g2bBefore_hQ_P cfg A b pubKeys ctStar ssStarBits kStarBits hDiv hCt hSs hFb hPk hKdf _ _)
  cases h1 : implOwCpaAdversaryAllPoly cfg encodePk encodeCt A b hqPos μDiv μCt μSs μFb μPk μKdf μQ
  cases h2 : implOwCpaAdversary cfg encodePk encodeCt A b hqPos
  have hidx : (implOwCpaAdversaryAllPoly cfg encodePk encodeCt A b hqPos μDiv μCt μSs μFb μPk μKdf μQ).challengeIdx =
      (implOwCpaAdversary cfg encodePk encodeCt A b hqPos).challengeIdx := rfl
  simp only [h1, h2] at hguess hidx
  cases hidx
  have hgf : _ = _ := funext fun inst => funext fun ctRaw => hguess inst ctRaw
  rw [hgf]

/-- 7-oracle polynomial-table variant of `implIntCtxtAdversary`. -/
noncomputable def implIntCtxtAdversaryAllPoly (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m)) : AeadIntCtxtAdversary T.AeadCt where
  forge cStar :=
    cfg.secretDist.bind fun s =>
    (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar =>
    (uniform (BitVec m)).bind fun rBits =>
    implBind7TablesAllPoly cfg μDiv μCt μSs μFb μPk μKdf μQ fun hDiv hCt hSs hFb hPk hKdf hQ =>
      let pubKeys := fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))
      let ctStar := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits)
        (pubKeys cfg.challengeIdx) mStar
      let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
      if pkHashNoCollPub cfg pubKeys hPk then
        measureRecForgeriesPMF qStar
          (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
          (by
            dsimp only [implG3StateRaw]
            rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])
      else PMF.pure []
  maxQueries := qD
  forge_len_le := fun cStar L hL => by
    unfold implBind7TablesAllPoly at hL
    simp only [PMF.mem_support_bind_iff] at hL
    rcases hL with ⟨s, _, rhoOf, _, mStar, _, rBits, _, hDiv, _, hCt, _, hSs, _, hFb, _,
      hPk, _, hKdf, _, hQ, _, hL'⟩
    split_ifs at hL' with hnc
    · unfold measureRecForgeriesPMF at hL'
      obtain ⟨rc, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL'
      exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
    · rw [PMF.mem_support_pure_iff] at hL'; simp [hL']

omit [Fintype T.FoRand] in
/-- Exact equality `implIntCtxtAdversaryAllPoly = implIntCtxtAdversary` under 7 `KWiseUniform`
tables (`0` loss for every `cStar`, hence identical `aeadIntCtxtAdvantage`). -/
theorem implIntCtxtAdversaryAllPoly_eq (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implIntCtxtAdversaryAllPoly cfg A μDiv μCt μSs μFb μPk μKdf μQ =
      implIntCtxtAdversary cfg A := by
  have hforge : ∀ cStar,
      (implIntCtxtAdversaryAllPoly cfg A μDiv μCt μSs μFb μPk μKdf μQ).forge cStar =
      (implIntCtxtAdversary cfg A).forge cStar := by
    intro cStar
    dsimp only [implIntCtxtAdversaryAllPoly, implIntCtxtAdversary]
    refine congrArg (cfg.secretDist.bind ·) (funext fun s =>
      congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf =>
      congrArg ((uniform T.Msg).bind ·) (funext fun mStar =>
      congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits => ?_))))
    let pubKeys := fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))
    let ctStar := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys cfg.challengeIdx) mStar
    let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
    let filtOf (rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note)) : List T.AeadCt :=
      letI : DecidableEq T.Ct := T.decEqCt
      letI : DecidableEq T.Epk := T.decEqEpk
      letI : DecidableEq T.AeadCt := T.decEqAeadCt
      (List.finRange qD).filterMap fun r =>
        match rc r with
        | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
        | none => none
    have hrec_eq : ∀ (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hψ : ‖ψ‖ = 1) (L : List T.AeadCt),
        ((measureRecForgeriesPMF qStar ψ hψ L).toReal : ℂ) =
          ∑ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
            (if L = filtOf rc then (1 : ℂ) else 0) * (measProb (recPredOp (· = rc)) ψ : ℂ) := by
      intro ψ hψ L
      unfold measureRecForgeriesPMF
      rw [PMF.map_apply, tsum_fintype]
      have hterm : ∀ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
          (@ite ℝ≥0∞ (L = (List.finRange qD).filterMap (fun r =>
              match rc r with
              | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
              | none => none)) (Classical.propDecidable _) (measureRcPMF ψ hψ rc) 0) =
            if L = filtOf rc then measureRcPMF ψ hψ rc else 0 := fun rc => by
        by_cases hL : L = filtOf rc
        · have hL' : L = (List.finRange qD).filterMap (fun r =>
              match rc r with
              | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
              | none => none) := by
            convert hL using 2
          rw [ite_eq_left hL', ite_eq_left hL]
        · have hL' : ¬ L = (List.finRange qD).filterMap (fun r =>
              match rc r with
              | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
              | none => none) := by
            intro h; exact hL (by convert h using 2)
          rw [ite_eq_right hL', ite_eq_right hL]
      have hsum_eq : (∑ b : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
          @ite ℝ≥0∞ (L = (List.finRange qD).filterMap (fun r =>
              match b r with
              | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
              | none => none)) (Classical.propDecidable _) (measureRcPMF ψ hψ b) 0) =
          ∑ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
            if L = filtOf rc then measureRcPMF ψ hψ rc else 0 :=
        Finset.sum_congr rfl fun rc _ => hterm rc
      have hcast_eq : (((∑ b : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
          @ite ℝ≥0∞ (L = (List.finRange qD).filterMap (fun r =>
              match b r with
              | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
              | none => none)) (Classical.propDecidable _) (measureRcPMF ψ hψ b) 0).toReal) : ℂ) =
          (((∑ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
            if L = filtOf rc then measureRcPMF ψ hψ rc else 0).toReal) : ℂ) :=
        congrArg (fun x : ℝ≥0∞ => (x.toReal : ℂ)) hsum_eq
      refine hcast_eq.trans ?_
      rw [ENNReal.toReal_sum fun rc _ => by
        by_cases hL : L = filtOf rc
        · rw [ite_eq_left hL]; exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ rc)
        · rw [ite_eq_right hL]; exact ENNReal.zero_ne_top, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun rc _ => ?_
      by_cases hL : L = filtOf rc
      · rw [ite_eq_left hL, ite_eq_left hL, one_mul]
        have hrc : measureRcPMF ψ hψ rc = ENNReal.ofReal (‖recPredOp (· = rc) ψ‖ ^ 2) := rfl
        rw [hrc, ENNReal.toReal_ofReal (sq_nonneg _)]; rfl
      · rw [ite_eq_right hL, ite_eq_right hL, zero_mul, ENNReal.toReal_zero, Complex.ofReal_zero]
    have hrc_deg_ite : ∀ {α Y : Type} [Fintype α] [Fintype Y] [DecidableEq Y] {d : ℕ}
        (ψFn : (α → Y) → ISt (T := T) (m := m) (qD := qD) (W := W))
        (hψFn : ∀ f, ‖ψFn f‖ = 1) (L : List T.AeadCt) (c : Prop) [Decidable c]
        (hdeg : ∀ rc, IsIndPoly d (fun f => if c then (measProb (recPredOp (· = rc)) (ψFn f) : ℂ) else 0)),
        IsIndPoly d (fun f => (((if c then measureRecForgeriesPMF qStar (ψFn f) (hψFn f) else PMF.pure []) L).toReal : ℂ)) := by
      intro α Y _ _ _ d ψFn hψFn L c _ hdeg
      by_cases hc : c
      · simp only [hc, ↓reduceIte]
        have heq : (fun f => ((measureRecForgeriesPMF qStar (ψFn f) (hψFn f) L).toReal : ℂ)) =
            fun f => ∑ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
              (if L = filtOf rc then (1 : ℂ) else 0) * (measProb (recPredOp (· = rc)) (ψFn f) : ℂ) :=
          funext fun f => hrec_eq (ψFn f) (hψFn f) L
        rw [heq]
        exact IsIndPoly.sum fun rc => IsIndPoly.smul _ (by simpa [hc] using hdeg rc)
      · simp only [hc, ↓reduceIte]
        exact (IsIndPoly.const _).mono (Nat.zero_le d)
    have hrec_deg_pk : ∀ (hDiv hCt hSs hFb hKdf hQ) (L : List T.AeadCt),
        IsIndPoly (2 * A.qRO .H_pk + M) (fun hPk =>
          (((if pkHashNoCollPub cfg pubKeys hPk then
            measureRecForgeriesPMF qStar
              (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
              (by dsimp only [implG3StateRaw]; rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
                    (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
                    norm_mixedInitState_ihq])
            else PMF.pure []) L).toReal : ℂ)) := by
      intro hDiv hCt hSs hFb hKdf hQ L
      classical
      let S : Finset T.Pk := univ.image pubKeys
      have hS_card : S.card ≤ M := Finset.card_image_le.trans (by simp)
      refine isIndPoly_of_patchOnSet S hS_card fun v => ?_
      have hpk_eq : ∀ (hPk : T.Pk → BitVec m) (j : Fin M),
          patchOnSet S v hPk (pubKeys j) = v ⟨pubKeys j, Finset.mem_image_of_mem pubKeys (Finset.mem_univ j)⟩ :=
        fun hPk j => by
          dsimp only [patchOnSet]
          exact dite_eq_left (Finset.mem_image_of_mem pubKeys (Finset.mem_univ j))
      let pkFix : T.Pk → BitVec m := patchOnSet S v (fun _ => 0#m)
      have hpkFix_eq : ∀ j : Fin M,
          pkFix (pubKeys j) = v ⟨pubKeys j, Finset.mem_image_of_mem pubKeys (Finset.mem_univ j)⟩ :=
        fun j => hpk_eq (fun _ => 0#m) j
      have hnc_const : ∀ hPk : T.Pk → BitVec m,
          pkHashNoCollPub cfg pubKeys (patchOnSet S v hPk) ↔ pkHashNoCollPub cfg pubKeys pkFix := by
        intro hPk; unfold pkHashNoCollPub; simp_rw [hpk_eq, hpkFix_eq]
      have hnorm_p : ∀ hPk : T.Pk → BitVec m,
          ‖implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ‖ = 1 :=
        fun hPk => by
          dsimp only [implG3StateRaw]
          rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
            (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
            norm_mixedInitState_ihq]
      by_cases hnc : pkHashNoCollPub cfg pubKeys pkFix
      · have hconst_ite : ∀ hPk : T.Pk → BitVec m,
            (if pkHashNoCollPub cfg pubKeys (patchOnSet S v hPk) then
              measureRecForgeriesPMF qStar
                (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ)
                (hnorm_p hPk)
              else PMF.pure []) L =
            measureRecForgeriesPMF qStar
              (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ)
              (hnorm_p hPk) L :=
          fun hPk => by rw [ite_eq_left ((hnc_const hPk).mpr hnc)]
        simp_rw [hconst_ite]
        have heq : (fun hPk => ((measureRecForgeriesPMF qStar
              (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ)
              (hnorm_p hPk) L).toReal : ℂ)) =
            fun hPk => ∑ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
              (if L = filtOf rc then (1 : ℂ) else 0) *
                (measProb (recPredOp (· = rc))
                  (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ) : ℂ) :=
          funext fun hPk => hrec_eq _ (hnorm_p hPk) L
        rw [heq]
        refine IsIndPoly.sum fun rc => IsIndPoly.smul _ ?_
        have hhss_const : ∀ hPk : T.Pk → BitVec m,
            implCompHssStepOpt (qD := qD) (W := W) cfg pubKeys (patchOnSet S v hPk) none
              (ssFnRecOpt cfg pubKeys ctStar hCt (patchOnSet S v hPk) hSs hQ none none) =
            implCompHssStepOpt cfg pubKeys pkFix none
              (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none) := by
          intro hPk
          have hdp : decompPubOp (qD := qD) (W := W) cfg pubKeys (patchOnSet S v hPk) none =
              decompPubOp cfg pubKeys pkFix none := by
            unfold decompPubOp pubCoordList pubCoordFn; simp_rw [hpk_eq, hpkFix_eq]
          have hss : ssFnRecOpt cfg pubKeys ctStar hCt (patchOnSet S v hPk) hSs hQ none none =
              ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none := by
            funext p D; unfold ssFnRecOpt firstPublishedIdxNotCtStarOpt; simp_rw [hpk_eq, hpkFix_eq]
          unfold implCompHssStepOpt; rw [hdp, hss]
        have hrec_const : ∀ hPk : T.Pk → BitVec m,
            decapRespG3 cfg pubKeys qStar hQ (patchOnSet S v hPk) hKdf =
            decapRespG3 cfg pubKeys qStar hQ pkFix hKdf := by
          intro hPk; funext q D; unfold decapRespG3 implicitHqRecordedOracle; simp_rw [hpk_eq, hpkFix_eq]
        let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
        have hsimp : (fun hPk : T.Pk → BitVec m => (measProb (recPredOp (· = rc))
            (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ) : ℂ)) =
          fun hPk => (measProb (recPredOp (· = rc)) (mixedStateAtAux2 A pv (dummyAnchor cfg)
            (implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) hKdf) (compO m)
            (implCompHssStepOpt cfg pubKeys pkFix none (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none))
            (fun r => implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ pkFix hKdf) r)
            (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg)) qD (le_refl qD)) : ℂ) := by
          funext hPk; dsimp only [implG3StateRaw]; rw [hhss_const hPk, hrec_const hPk]
        rw [hsimp]
        have hst := isIndPoly_mixedStateAtAux2 A pv (dummyAnchor cfg)
          (fun hPk => implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) hKdf)
          (fun _ => compO m)
          (fun _ => implCompHssStepOpt cfg pubKeys pkFix none (ssFnRecOpt cfg pubKeys ctStar hCt pkFix hSs hQ none none))
          (fun r _ => implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ pkFix hKdf) r)
          (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
          (fun j => if j = .H_pk then 1 else 0) 0
          (fun j => hasIndPolyStep_multiXor_patch .H_pk (Equiv.refl _) S v
            (fun hPk => implOtherTablesRaw hDiv hCt hFb (patchOnSet S v hPk) hKdf)
            (by decide) (fun _ => rfl)
            (fun j hj hne _ _ => by cases j <;> simp_all [implOtherTablesRaw])
            (dummyAnchor cfg) _ _ (by decide) j)
          (fun _ => HasIndPolyStep.const _) qD (le_refl qD)
        have hfilt : (univ.filter fun b : Fin (qD + 1) => b.val ≤ qD) = univ := by
          ext b; simp [Nat.le_of_lt_succ b.isLt]
        rw [hfilt, mul_zero, zero_add, sum_map_ite_eq_mul_count, one_mul] at hst
        exact isIndPoly_measProb_of_coord (recPredOp (· = rc)) _ hst
      · have hconst_ite : ∀ hPk : T.Pk → BitVec m,
            (((if pkHashNoCollPub cfg pubKeys (patchOnSet S v hPk) then
              measureRecForgeriesPMF qStar
                (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb (patchOnSet S v hPk) hKdf hQ)
                (hnorm_p hPk)
              else PMF.pure []) L).toReal : ℂ) = (((PMF.pure [] : PMF (List T.AeadCt)) L).toReal : ℂ) :=
          fun hPk => by rw [ite_eq_right (mt (hnc_const hPk).mp hnc)]
        simp_rw [hconst_ite]; exact (IsIndPoly.const _).mono (Nat.zero_le _)
    exact implBind7TablesAllPoly_eq_of_isIndPoly cfg hDivU hCtU hSsU hFbU hPkU hKdfU hQU _
      (fun hCt hSs hFb hPk hKdf hQ L => hrc_deg_ite _ _ L (pkHashNoCollPub cfg pubKeys hPk) fun rc =>
        isIndPoly_ite_const _ (isIndPoly_g3_hDiv_P cfg A pubKeys ctStar cStar hCt hSs hFb hPk hKdf hQ _))
      (fun hDiv hSs hFb hPk hKdf hQ L => hrc_deg_ite _ _ L (pkHashNoCollPub cfg pubKeys hPk) fun rc =>
        isIndPoly_ite_const _ (isIndPoly_g3_hCt_P cfg A pubKeys ctStar cStar hDiv hSs hFb hPk hKdf hQ _))
      (fun hDiv hCt hFb hPk hKdf hQ L => hrc_deg_ite _ _ L (pkHashNoCollPub cfg pubKeys hPk) fun rc =>
        isIndPoly_ite_const _ (isIndPoly_g3_hSs_P cfg A pubKeys ctStar cStar hDiv hCt hFb hPk hKdf hQ _))
      (fun hDiv hCt hSs hPk hKdf hQ L => hrc_deg_ite _ _ L (pkHashNoCollPub cfg pubKeys hPk) fun rc =>
        isIndPoly_ite_const _ (isIndPoly_g3_hFb_P cfg A pubKeys ctStar cStar hDiv hCt hSs hPk hKdf hQ _))
      (fun hDiv hCt hSs hFb hKdf hQ L => hrec_deg_pk hDiv hCt hSs hFb hKdf hQ L)
      (fun hDiv hCt hSs hFb hPk hQ L => hrc_deg_ite _ _ L (pkHashNoCollPub cfg pubKeys hPk) fun rc =>
        isIndPoly_ite_const _ (isIndPoly_g3_hKdf_P cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hQ _))
      (fun hDiv hCt hSs hFb hPk hKdf L => hrc_deg_ite _ _ L (pkHashNoCollPub cfg pubKeys hPk) fun rc =>
        isIndPoly_ite_const _ (isIndPoly_g3_hQ_P cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf _))
  have hmq : (implIntCtxtAdversaryAllPoly cfg A μDiv μCt μSs μFb μPk μKdf μQ).maxQueries =
      (implIntCtxtAdversary cfg A).maxQueries := rfl
  cases h1 : implIntCtxtAdversaryAllPoly cfg A μDiv μCt μSs μFb μPk μKdf μQ
  cases h2 : implIntCtxtAdversary cfg A
  simp only [h1, h2] at hforge hmq
  subst hmq
  have hff : _ = _ := funext hforge
  subst hff
  rfl

/-- 7-oracle polynomial-table variant of `implGame3GenSecretDist`. -/
noncomputable def implGame3GenSecretDistAllPoly (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m)) : EncSecret → PMF Bool :=
  fun rStar =>
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
      (uniform T.AeadKey).bind fun kStar =>
        implSampleRunAllPoly cfg A b μDiv μCt μSs μFb μPk μKdf μQ
          (fun j => encodePk (inst.1 j) (inst.2 j))
          (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
            rStar mStar))
          (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

omit [Fintype T.FoRand] in
/-- Exact equality `implGame3GenSecretDistAllPoly = implGame3GenSecretDist` (`0` loss). -/
theorem implGame3GenSecretDistAllPoly_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implGame3GenSecretDistAllPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ =
      implGame3GenSecretDist cfg pke genMat encodePk encodeCt A b := by
  funext rStar
  dsimp only [implGame3GenSecretDistAllPoly, implGame3GenSecretDist]
  simp_rw [implSampleRunAllPoly_eq cfg A b hDivU hCtU hSsU hFbU hPkU hKdfU hQU]

/-- 7-oracle polynomial-table variant of `implGame34KeysDist`. -/
noncomputable def implGame34KeysDistAllPoly (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m)) : MLWRDistinguisher T.Seed Sample M where
  run inst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (uniform T.Msg).bind fun mStar =>
    pke.encSecretDist.bind fun rStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRunAllPoly cfg A b μDiv μCt μSs μFb μPk μKdf μQ
        (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          rStar mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

omit [Fintype T.FoRand] in
/-- Exact equality `implGame34KeysDistAllPoly = implGame34KeysDist` (`0` loss). -/
theorem implGame34KeysDistAllPoly_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implGame34KeysDistAllPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ =
      implGame34KeysDist cfg pke genMat encodePk encodeCt A b := by
  have hfun : ∀ inst,
      (implGame34KeysDistAllPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ).run inst =
      (implGame34KeysDist cfg pke genMat encodePk encodeCt A b).run inst := fun inst => by
    dsimp only [implGame34KeysDistAllPoly, implGame34KeysDist]
    simp_rw [implSampleRunAllPoly_eq cfg A b hDivU hCtU hSsU hFbU hPkU hKdfU hQU]
  cases h1 : implGame34KeysDistAllPoly cfg pke genMat encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ
  cases h2 : implGame34KeysDist cfg pke genMat encodePk encodeCt A b
  simp only [h1, h2] at hfun
  exact congrArg MLWRDistinguisher.mk (funext hfun)

/-- 7-oracle polynomial-table variant of `implGame34CtDist`. -/
noncomputable def implGame34CtDistAllPoly (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m)) : MLWRDistinguisher (T.Seed × Sample) (CtU × CtMask) 1 where
  run ctInst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (mlwrUniformDist T.Seed Sample M).bind fun bg =>
    (uniform T.Msg).bind fun mStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRunAllPoly cfg A b μDiv μCt μSs μFb μPk μKdf μQ
        (fun j => encodePk (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1 j)
          (Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2 j))
        (encodeCt ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

omit [Fintype T.FoRand] in
/-- Exact equality `implGame34CtDistAllPoly = implGame34CtDist` (`0` loss). -/
theorem implGame34CtDistAllPoly_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    implGame34CtDistAllPoly cfg pke encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ =
      implGame34CtDist cfg pke encodePk encodeCt A b := by
  have hfun : ∀ ctInst,
      (implGame34CtDistAllPoly cfg pke encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ).run ctInst =
      (implGame34CtDist cfg pke encodePk encodeCt A b).run ctInst := fun ctInst => by
    dsimp only [implGame34CtDistAllPoly, implGame34CtDist]
    simp_rw [implSampleRunAllPoly_eq cfg A b hDivU hCtU hSsU hFbU hPkU hKdfU hQU]
  cases h1 : implGame34CtDistAllPoly cfg pke encodePk encodeCt A b μDiv μCt μSs μFb μPk μKdf μQ
  cases h2 : implGame34CtDist cfg pke encodePk encodeCt A b
  simp only [h1, h2] at hfun
  exact congrArg MLWRDistinguisher.mk (funext hfun)

/-- 7-oracle polynomial-table variant of `implAeadIndCpaAdv`. -/
noncomputable def implAeadIndCpaAdvAllPoly (cfg : HonestQromConfig T M m)
    {Sample CtU CtTag : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W)
    (μDiv : PMF (LiveDivTbl T m)) (μCt : PMF (T.Ct → BitVec m))
    (μSs : PMF (LiveSsTbl T m)) (μFb : PMF (LiveFbTbl T m))
    (μPk : PMF (T.Pk → BitVec m)) (μKdf : PMF (LiveKdfTbl T m))
    (μQ : PMF (T.Ct → BitVec m)) :
    AeadIndCpaAdversary (MLWRInstance T.Seed Sample M × CtU × CtTag ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m)) T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist T.Seed Sample M).bind fun inst =>
    (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
    implBind7TablesAllPoly cfg μDiv μCt μSs μFb μPk μKdf μQ fun hDiv hCt hSs hFb hPk hKdf hQ =>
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
/-- Exact Game 4 AEAD IND-CPA equality under all 7 `KWiseUniform` tables (`0` loss). -/
theorem implAeadIndCpaAdvAllPoly_game_eq (cfg : HonestQromConfig T M m)
    {Sample CtU CtTag : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdvAllPoly cfg encodePk encodeCt A μDiv μCt μSs μFb μPk μKdf μQ) b) true).toReal =
      probImplG4Mlwr cfg A encodePk encodeCt b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  unfold probImplG4Mlwr
  congr 1; congr 1
  unfold aeadIndCpaGame implAeadIndCpaAdvAllPoly
  simp only [PMF.bind_bind]
  refine congrArg ((mlwrUniformDist T.Seed Sample M).bind ·) (funext fun inst =>
    congrArg ((uniform CtU).bind ·) (funext fun u =>
    congrArg ((uniform CtTag).bind ·) (funext fun v => ?_)))
  trans ((uniform T.AeadKey).bind fun kStar =>
      implSampleRunAllPoly cfg A b μDiv μCt μSs μFb μPk μKdf μQ
        (fun j => encodePk (inst.1 j) (inst.2 j)) (encodeCt (u, v))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)))
  · have hch : (if b = true then cfg.pt1 else cfg.pt0) = cfg.challengePt b := by
      cases b <;> rfl
    have pull_out : ∀ {α : Type} (μ : PMF α) (f : α → T.AeadKey → PMF Bool),
        (μ.bind fun a => (uniform T.AeadKey).bind (f a)) =
        (uniform T.AeadKey).bind fun k => μ.bind fun a => f a k :=
      fun μ f => PMF.bind_comm μ (uniform T.AeadKey) f
    dsimp only [implSampleRunAllPoly, implBind7TablesAllPoly]
    simp only [PMF.bind_bind, PMF.pure_bind, hch]
    simp_rw [pull_out]
  · exact congrArg ((uniform T.AeadKey).bind ·) (funext fun kStar =>
      implSampleRunAllPoly_eq cfg A b hDivU hCtU hSsU hFbU hPkU hKdfU hQU _ _ _)

omit [Fintype T.FoRand] in
/-- Exact equality of `aeadIndCpaAdvantage` between `implAeadIndCpaAdvAllPoly` and
`implAeadIndCpaAdv` (`0` loss). -/
theorem implAeadIndCpaAdvAllPoly_adv_eq (cfg : HonestQromConfig T M m)
    {Sample CtU CtTag : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtTag] [Nonempty CtTag]
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W)
    {μDiv : PMF (LiveDivTbl T m)} (hDivU : KWiseUniform (2 * A.qRO .H_div) μDiv)
    {μCt : PMF (T.Ct → BitVec m)} (hCtU : KWiseUniform (2 * (A.qRO .H_ct + M * A.qRO .H_ss)) μCt)
    {μSs : PMF (LiveSsTbl T m)} (hSsU : KWiseUniform (2 * A.qRO .H_ss) μSs)
    {μFb : PMF (LiveFbTbl T m)} (hFbU : KWiseUniform (2 * A.qRO .H_fb) μFb)
    {μPk : PMF (T.Pk → BitVec m)} (hPkU : KWiseUniform (2 * A.qRO .H_pk + M) μPk)
    {μKdf : PMF (LiveKdfTbl T m)} (hKdfU : KWiseUniform (2 * (A.qRO .H_KDF + qD)) μKdf)
    {μQ : PMF (T.Ct → BitVec m)} (hQU : KWiseUniform (2 * (A.qRO .H_ss + qD)) μQ) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdvAllPoly cfg encodePk encodeCt A μDiv μCt μSs μFb μPk μKdf μQ) =
    aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩ (implAeadIndCpaAdv cfg encodePk encodeCt A) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hbit : ∀ b : Bool,
      aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdvAllPoly cfg encodePk encodeCt A μDiv μCt μSs μFb μPk μKdf μQ) b =
      aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩ (implAeadIndCpaAdv cfg encodePk encodeCt A) b := by
    intro b
    refine pmf_bool_ext_of_true_toReal ?_
    rw [implAeadIndCpaAdvAllPoly_game_eq cfg encodePk encodeCt A b hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      impl_game4_aead_indCpa_prob_eq cfg encodePk encodeCt A b]
  unfold aeadIndCpaAdvantage
  rw [hbit false, hbit true]

/-! ### Concrete `bitVecPolyOraclePMF` corollaries and end-to-end `*Poly` capstones -/

/-- **All-7 `bitVecPolyOraclePMF` equivalence for Game 3 (`probImplG3`).** Replaces all 7
non-`H_FO` tables (including `H_pk` with degree `2 * A.qRO .H_pk + M`) with explicit
`bitVecPolyOraclePMF` distributions given injective encodings into `GaloisField 2 d*`. -/
theorem probImplG3_all7_bitVecPolyOracle_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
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
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk}
    (hencPk : Function.Injective encPk)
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
          implSampleRunAllPoly cfg A b
            (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
            (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
            (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
            (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
            (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
            (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
            (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD)))
            (fun j => br.encodePk (inst.1 j) (inst.2 j))
            (br.encodeCt (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar))
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) true).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  rw [probImplG3_eq_game3Gen cfg br A b]
  unfold probImplG3Gen
  simp_rw [implSampleRunAllPoly_eq cfg A b
    (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
    (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
    (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
    (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
    (bitVecPolyOraclePMF_kWiseUniform hmPk hencPk _)
    (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
    (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)]

omit [Fintype T.FoRand] in
/-- **Explicit `bitVecPolyOraclePMF` equality for `implOwCpaAdversary`.** Replaces all 7
non-`H_FO` auxiliary tables with explicit `bitVecPolyOraclePMF` distributions with zero loss. -/
theorem implOwCpaAdversary_bitVecPolyOracle_eq {Sample CtU CtTag : Type}
    (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
    [Fintype (GaloisField 2 dKdf)] [DecidableEq (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)] [DecidableEq (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) {encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv} (hencDiv : Function.Injective encDiv)
    (hmCt : m ≤ dCt) {encCt : T.Ct → GaloisField 2 dCt} (hencCt : Function.Injective encCt)
    (hmSs : m ≤ dSs) {encSs : xiphosQDom T .H_ss → GaloisField 2 dSs} (hencSs : Function.Injective encSs)
    (hmFb : m ≤ dFb) {encFb : xiphosQDom T .H_fb → GaloisField 2 dFb} (hencFb : Function.Injective encFb)
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk} (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf} (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ} (hencQ : Function.Injective encQ) :
    implOwCpaAdversaryAllPoly cfg encodePk encodeCt A b hqPos
      (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
      (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
      (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
      (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
      (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
      (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
      (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))) =
    implOwCpaAdversary cfg encodePk encodeCt A b hqPos :=
  implOwCpaAdversaryAllPoly_eq cfg encodePk encodeCt A b hqPos
    (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
    (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
    (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
    (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
    (bitVecPolyOraclePMF_kWiseUniform hmPk hencPk _)
    (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
    (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)

omit [Fintype T.FoRand] in
/-- **Explicit `bitVecPolyOraclePMF` equality for `implIntCtxtAdversary`.** Replaces all 7
non-`H_FO` auxiliary tables with explicit `bitVecPolyOraclePMF` distributions with zero loss. -/
theorem implIntCtxtAdversary_bitVecPolyOracle_eq (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
    [Fintype (GaloisField 2 dKdf)] [DecidableEq (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)] [DecidableEq (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) {encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv} (hencDiv : Function.Injective encDiv)
    (hmCt : m ≤ dCt) {encCt : T.Ct → GaloisField 2 dCt} (hencCt : Function.Injective encCt)
    (hmSs : m ≤ dSs) {encSs : xiphosQDom T .H_ss → GaloisField 2 dSs} (hencSs : Function.Injective encSs)
    (hmFb : m ≤ dFb) {encFb : xiphosQDom T .H_fb → GaloisField 2 dFb} (hencFb : Function.Injective encFb)
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk} (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf} (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ} (hencQ : Function.Injective encQ) :
    implIntCtxtAdversaryAllPoly cfg A
      (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
      (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
      (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
      (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
      (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
      (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
      (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))) =
    implIntCtxtAdversary cfg A :=
  implIntCtxtAdversaryAllPoly_eq cfg A
    (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
    (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
    (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
    (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
    (bitVecPolyOraclePMF_kWiseUniform hmPk hencPk _)
    (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
    (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)

omit [Fintype T.FoRand] in
/-- **Explicit `bitVecPolyOraclePMF` equality for `implGame3GenSecretDist`.** Replaces all 7
non-`H_FO` auxiliary tables with explicit `bitVecPolyOraclePMF` distributions with zero loss. -/
theorem implGame3GenSecretDist_bitVecPolyOracle_eq (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype EncSecret] [Nonempty EncSecret] [Fintype Sample] [Nonempty Sample]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
    [Fintype (GaloisField 2 dKdf)] [DecidableEq (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)] [DecidableEq (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) {encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv} (hencDiv : Function.Injective encDiv)
    (hmCt : m ≤ dCt) {encCt : T.Ct → GaloisField 2 dCt} (hencCt : Function.Injective encCt)
    (hmSs : m ≤ dSs) {encSs : xiphosQDom T .H_ss → GaloisField 2 dSs} (hencSs : Function.Injective encSs)
    (hmFb : m ≤ dFb) {encFb : xiphosQDom T .H_fb → GaloisField 2 dFb} (hencFb : Function.Injective encFb)
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk} (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf} (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ} (hencQ : Function.Injective encQ) :
    implGame3GenSecretDistAllPoly cfg pke genMat encodePk encodeCt A b
      (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
      (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
      (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
      (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
      (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
      (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
      (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))) =
    implGame3GenSecretDist cfg pke genMat encodePk encodeCt A b :=
  implGame3GenSecretDistAllPoly_eq cfg pke genMat encodePk encodeCt A b
    (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
    (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
    (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
    (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
    (bitVecPolyOraclePMF_kWiseUniform hmPk hencPk _)
    (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
    (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)

/-- Per-bit bound matching `implicitHqPerBitBound` with all 5 inner reductions replaced by their
explicit 7-oracle `bitVecPolyOraclePMF` versions. -/
noncomputable def implicitHqPolyPerBitBound (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [Fintype (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [Fintype (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [Fintype (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) (encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv)
    (hmCt : m ≤ dCt) (encCt : T.Ct → GaloisField 2 dCt)
    (hmSs : m ≤ dSs) (encSs : xiphosQDom T .H_ss → GaloisField 2 dSs)
    (hmFb : m ≤ dFb) (encFb : xiphosQDom T .H_fb → GaloisField 2 dFb)
    (hmPk : m ≤ dPk) (encPk : T.Pk → GaloisField 2 dPk)
    (hmKdf : m ≤ dKdf) (encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf)
    (hmQ : m ≤ dQ) (encQ : T.Ct → GaloisField 2 dQ)
    (εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ) : ℝ :=
  let μDiv := bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div)
  let μCt := bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss))
  let μSs := bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss)
  let μFb := bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb)
  let μPk := bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M)
  let μKdf := bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD))
  let μQ := bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))
  let Qct : ℕ := A.qRO .H_ct + 2 * (M + 1) * A.qRO .H_ss
  (2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
    (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub) +
    (pkeChallengeDfr cfg + 16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) +
      144 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)) +
    (εBadKey + pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread) +
    (εBadKey + (qD : ℝ) * εSpread) +
    (εBadKey + 2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) +
    (pkeChallengeDfr cfg +
      4 * ((A.qRO .H_ss : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * ((A.qRO .H_ss : ℝ) + 1)) +
        (qD : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * (A.qRO .H_ss : ℝ))) * Real.sqrt (2 * εDfr)) +
    (if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt ((((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            ((implOwCpaAdversaryAllPoly cfg br.encodePk br.encodeCt A b hqOwPos
              μDiv μCt μSs μFb μPk μKdf μQ).guess inst
              (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
                (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal)
    else 0) +
    (2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
      10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
    (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
      (implIntCtxtAdversaryAllPoly cfg A μDiv μCt μSs μFb μPk μKdf μQ)).toReal +
    (samplerDistAdvantage br.genSecret br.pke.encSecretDist
      (implGame3GenSecretDistAllPoly cfg br.pke br.genMat br.encodePk br.encodeCt A b
        μDiv μCt μSs μFb μPk μKdf μQ)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg M
      (implGame34KeysDistAllPoly cfg br.pke br.genMat br.encodePk br.encodeCt A b
        μDiv μCt μSs μFb μPk μKdf μQ)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (implGame34CtDistAllPoly cfg br.pke br.encodePk br.encodeCt A b
        μDiv μCt μSs μFb μPk μKdf μQ)).toReal

/-- Per-bit bound matching `implicitHqGoodCoinsPerBitBound` with all 5 inner reductions replaced
by their explicit 7-oracle `bitVecPolyOraclePMF` versions. -/
noncomputable def implicitHqGoodCoinsPolyPerBitBound (cfg : HonestQromConfig T M m)
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [Fintype (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [Fintype (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [Fintype (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) (encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv)
    (hmCt : m ≤ dCt) (encCt : T.Ct → GaloisField 2 dCt)
    (hmSs : m ≤ dSs) (encSs : xiphosQDom T .H_ss → GaloisField 2 dSs)
    (hmFb : m ≤ dFb) (encFb : xiphosQDom T .H_fb → GaloisField 2 dFb)
    (hmPk : m ≤ dPk) (encPk : T.Pk → GaloisField 2 dPk)
    (hmKdf : m ≤ dKdf) (encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf)
    (hmQ : m ≤ dQ) (encQ : T.Ct → GaloisField 2 dQ)
    (εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ) : ℝ :=
  let μDiv := bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div)
  let μCt := bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss))
  let μSs := bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss)
  let μFb := bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb)
  let μPk := bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M)
  let μKdf := bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD))
  let μQ := bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))
  let Qct : ℕ := A.qRO .H_ct + 2 * (M + 1) * A.qRO .H_ss
  (2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
    (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub) +
    (pkeChallengeDfr cfg + 16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) +
      144 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)) +
    (εBadKey + pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread) +
    (εBadKey + (qD : ℝ) * εSpread) +
    (εBadKey + 2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) +
    (pkeChallengeDfr cfg +
      48 * (M : ℝ) * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) ^ 2 * εDfr) +
    (if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt ((((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            ((implOwCpaAdversaryAllPoly cfg br.encodePk br.encodeCt A b hqOwPos
              μDiv μCt μSs μFb μPk μKdf μQ).guess inst
              (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
                (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal)
    else 0) +
    (2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
      10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
    (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b)
      (implIntCtxtAdversaryAllPoly cfg A μDiv μCt μSs μFb μPk μKdf μQ)).toReal +
    (samplerDistAdvantage br.genSecret br.pke.encSecretDist
      (implGame3GenSecretDistAllPoly cfg br.pke br.genMat br.encodePk br.encodeCt A b
        μDiv μCt μSs μFb μPk μKdf μQ)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg M
      (implGame34KeysDistAllPoly cfg br.pke br.genMat br.encodePk br.encodeCt A b
        μDiv μCt μSs μFb μPk μKdf μQ)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (implGame34CtDistAllPoly cfg br.pke br.encodePk br.encodeCt A b
        μDiv μCt μSs μFb μPk μKdf μQ)).toReal

/-- **End-to-end `*Poly` implicit-`H_q(ct)` IND-CCA2 + Berik U-12 Capstone.**
Matches `honest_implicit_hq_ind_cca2_u12_prob_le` with `0` statistical loss while replacing ALL 7
non-`H_FO` oracle tables in ALL 6 reductions (`implOwCpaAdversary`, `implIntCtxtAdversary`,
`implGame3GenSecretDist`, `implGame34KeysDist`, `implGame34CtDist`, and `implAeadIndCpaAdv`) by
explicit `bitVecPolyOraclePMF` distributions (`H_FO` stays compressed as `D_FO`). -/
theorem honest_implicit_hq_poly_ind_cca2_u12_prob_le
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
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
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk}
    (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf}
    (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ}
    (hencQ : Function.Injective encQ)
    {admissiblePk : T.Pk → Prop}
    {εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (hbadKey : badPublishedKeyProb cfg admissiblePk ≤ εBadKey)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqPolyPerBitBound cfg br A false hmDiv encDiv hmCt encCt hmSs encSs hmFb encFb
        hmPk encPk hmKdf encKdf hmQ encQ εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqPolyPerBitBound cfg br A true hmDiv encDiv hmCt encCt hmSs encSs hmFb encFb
        hmPk encPk hmKdf encKdf hmQ encQ εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdvAllPoly cfg br.encodePk br.encodeCt A
          (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
          (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
          (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
          (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
          (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
          (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
          (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))))).toReal := by
  have hDivU := bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv (2 * A.qRO .H_div)
  have hCtU := bitVecPolyOraclePMF_kWiseUniform hmCt hencCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss))
  have hSsU := bitVecPolyOraclePMF_kWiseUniform hmSs hencSs (2 * A.qRO .H_ss)
  have hFbU := bitVecPolyOraclePMF_kWiseUniform hmFb hencFb (2 * A.qRO .H_fb)
  have hPkU := bitVecPolyOraclePMF_kWiseUniform hmPk hencPk (2 * A.qRO .H_pk + M)
  have hKdfU := bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf (2 * (A.qRO .H_KDF + qD))
  have hQU := bitVecPolyOraclePMF_kWiseUniform hmQ hencQ (2 * (A.qRO .H_ss + qD))
  have hper : ∀ b, implicitHqPolyPerBitBound cfg br A b hmDiv encDiv hmCt encCt hmSs encSs
        hmFb encFb hmPk encPk hmKdf encKdf hmQ encQ εSpreadUnpub εSpread εBadKey εDfr εFresh =
      implicitHqPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh := fun b => by
    unfold implicitHqPolyPerBitBound implicitHqPerBitBound
    have hOw : ∀ hqPos,
        implOwCpaAdversaryAllPoly cfg br.encodePk br.encodeCt A b hqPos
          (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
          (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
          (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
          (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
          (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
          (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
          (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))) =
        implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqPos :=
      fun hqPos => implOwCpaAdversaryAllPoly_eq cfg br.encodePk br.encodeCt A b hqPos
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU
    simp_rw [hOw,
      implIntCtxtAdversaryAllPoly_eq cfg A hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      implGame3GenSecretDistAllPoly_eq cfg br.pke br.genMat br.encodePk br.encodeCt A b
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      implGame34KeysDistAllPoly_eq cfg br.pke br.genMat br.encodePk br.encodeCt A b
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      implGame34CtDistAllPoly_eq cfg br.pke br.encodePk br.encodeCt A b
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU]
  rw [hper false, hper true,
    implAeadIndCpaAdvAllPoly_adv_eq cfg br.encodePk br.encodeCt A hDivU hCtU hSsU hFbU hPkU hKdfU hQU]
  exact honest_implicit_hq_ind_cca2_u12_prob_le cfg br A hspreadUnpub hspread hbadKey hdfr hfresh

/-- **End-to-end `*Poly` implicit-`H_q(ct)` IND-CCA2 + Berik U-12 Capstone (linear in `δ`).**
Matches `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le` with `0` statistical loss while
replacing ALL 7 non-`H_FO` oracle tables in ALL 6 reductions by explicit `bitVecPolyOraclePMF`
distributions (`H_FO` stays compressed as `D_FO`). -/
theorem honest_implicit_hq_goodCoins_poly_ind_cca2_u12_prob_le
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Secret] [Nonempty Secret] [Fintype EncSecret] [Nonempty EncSecret]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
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
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk}
    (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf}
    (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ}
    (hencQ : Function.Injective encQ)
    {admissiblePk : T.Pk → Prop}
    {εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (hbadKey : badPublishedKeyProb cfg admissiblePk ≤ εBadKey)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqGoodCoinsPolyPerBitBound cfg br A false hmDiv encDiv hmCt encCt hmSs encSs hmFb encFb
        hmPk encPk hmKdf encKdf hmQ encQ εSpreadUnpub εSpread εBadKey εDfr εFresh +
      implicitHqGoodCoinsPolyPerBitBound cfg br A true hmDiv encDiv hmCt encCt hmSs encSs hmFb encFb
        hmPk encPk hmKdf encKdf hmQ encQ εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdvAllPoly cfg br.encodePk br.encodeCt A
          (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
          (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
          (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
          (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
          (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
          (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
          (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))))).toReal := by
  have hDivU := bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv (2 * A.qRO .H_div)
  have hCtU := bitVecPolyOraclePMF_kWiseUniform hmCt hencCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss))
  have hSsU := bitVecPolyOraclePMF_kWiseUniform hmSs hencSs (2 * A.qRO .H_ss)
  have hFbU := bitVecPolyOraclePMF_kWiseUniform hmFb hencFb (2 * A.qRO .H_fb)
  have hPkU := bitVecPolyOraclePMF_kWiseUniform hmPk hencPk (2 * A.qRO .H_pk + M)
  have hKdfU := bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf (2 * (A.qRO .H_KDF + qD))
  have hQU := bitVecPolyOraclePMF_kWiseUniform hmQ hencQ (2 * (A.qRO .H_ss + qD))
  have hper : ∀ b, implicitHqGoodCoinsPolyPerBitBound cfg br A b hmDiv encDiv hmCt encCt hmSs encSs
        hmFb encFb hmPk encPk hmKdf encKdf hmQ encQ εSpreadUnpub εSpread εBadKey εDfr εFresh =
      implicitHqGoodCoinsPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh := fun b => by
    unfold implicitHqGoodCoinsPolyPerBitBound implicitHqGoodCoinsPerBitBound
    have hOw : ∀ hqPos,
        implOwCpaAdversaryAllPoly cfg br.encodePk br.encodeCt A b hqPos
          (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
          (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
          (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
          (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
          (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
          (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
          (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD))) =
        implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqPos :=
      fun hqPos => implOwCpaAdversaryAllPoly_eq cfg br.encodePk br.encodeCt A b hqPos
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU
    simp_rw [hOw,
      implIntCtxtAdversaryAllPoly_eq cfg A hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      implGame3GenSecretDistAllPoly_eq cfg br.pke br.genMat br.encodePk br.encodeCt A b
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      implGame34KeysDistAllPoly_eq cfg br.pke br.genMat br.encodePk br.encodeCt A b
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU,
      implGame34CtDistAllPoly_eq cfg br.pke br.encodePk br.encodeCt A b
        hDivU hCtU hSsU hFbU hPkU hKdfU hQU]
  rw [hper false, hper true,
    implAeadIndCpaAdvAllPoly_adv_eq cfg br.encodePk br.encodeCt A hDivU hCtU hSsU hFbU hPkU hKdfU hQU]
  exact honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le cfg br A hspreadUnpub hspread hbadKey hdfr hfresh

/-! ### Wiring `kopis{768,1024}_resampling_collWeight_error_bound` into `ImplicitHqPoly` -/

/-- Generic Markov bad-key bound from a finite `collWeight` bound on the message-averaged
collision probability. -/
private theorem markov_badKey_of_collWeight_le {Pk Sk Msg Nonce Ct : Type*}
    [DecidableEq Ct] (keyGen : PMF (Pk × Sk)) (msgDist : PMF Msg) (nonceDist : PMF Nonce)
    (enc : Pk → Msg → Nonce → Ct) {B τ : ℝ≥0∞} (_hB : B ≠ ∞) (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞)
    (hcw : collWeight keyGen msgDist nonceDist enc ≤ B) :
    keyGen.toOuterMeasure {ks | τ < ∑' m, msgDist m * collProb nonceDist enc ks.1 m} ≤ B / τ := by
  have hmul : τ * keyGen.toOuterMeasure {ks | τ < ∑' m, msgDist m * collProb nonceDist enc ks.1 m} ≤
      collWeight keyGen msgDist nonceDist enc := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    unfold collWeight
    refine ENNReal.tsum_le_tsum fun ks => ?_
    by_cases h : τ < ∑' m, msgDist m * collProb nonceDist enc ks.1 m
    · rw [Set.indicator_of_mem (show ks ∈ {ks | τ < ∑' m, msgDist m * collProb nonceDist enc ks.1 m} from h),
        mul_comm]
      exact mul_le_mul_right h.le (keyGen ks)
    · rw [Set.indicator_of_notMem (show ks ∉ {ks | τ < ∑' m, msgDist m * collProb nonceDist enc ks.1 m} from h),
        mul_zero]; exact bot_le
  exact (ENNReal.le_div_iff_mul_le (Or.inl hτ0) (Or.inl hτtop)).mpr
    (by rw [mul_comm]; exact hmul.trans hcw)

/-- **Kopis-768 `collWeight` Markov bad-key bound (`≤ 2 ^ (-1435) / τ`).** Bounds the probability
over `kopisKeyGenPMF xiphos768Params` that the message-averaged unseeded-CBD collision probability
exceeds `τ`. Does not discharge `AdmissibleKeySeededSpreadAssumptionA4`. -/
theorem kopis768_collWeight_markov_badKey_le (msgDist : PMF (Poly2 xiphos768Params))
    {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    (kopisKeyGenPMF xiphos768Params).toOuterMeasure
      {ks | τ < ∑' m, msgDist m *
        collProb (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params) ks.1 m} ≤
      ((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹ / τ :=
  markov_badKey_of_collWeight_le (kopisKeyGenPMF xiphos768Params) msgDist
    (cbdSecretPMF xiphos768Params) (pkeEncryptFromNonce xiphos768Params)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero 1435 (by decide))))
    hτ0 hτtop (kopis768_collWeight_error_bound msgDist)

/-- **Kopis-1024 `collWeight` Markov bad-key bound (`≤ 2 ^ (-1717) / τ`).** Same statement shape as
`kopis768_collWeight_markov_badKey_le` for `xiphos1024Params`. -/
theorem kopis1024_collWeight_markov_badKey_le (msgDist : PMF (Poly2 xiphos1024Params))
    {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) :
    (kopisKeyGenPMF xiphos1024Params).toOuterMeasure
      {ks | τ < ∑' m, msgDist m *
        collProb (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params) ks.1 m} ≤
      ((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹ / τ :=
  markov_badKey_of_collWeight_le (kopisKeyGenPMF xiphos1024Params) msgDist
    (cbdSecretPMF xiphos1024Params) (pkeEncryptFromNonce xiphos1024Params)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero 1717 (by decide))))
    hτ0 hτtop (kopis1024_collWeight_error_bound msgDist)

omit [Fintype T.FoRand] in
/-- **Kopis-768 conditional averaging bridge into `implSampleRunAllPoly` (`≤ 2 ^ (-1435)`).**
Conditional averaging lemma, not an unconditional Kopis resampling instantiation: for arbitrary
`pubOf`, `ctOf`, `cStarOf`, `[0, 1]`-valued `F`, and predicate `p`, it assumes the pointwise
comparison `hcoll` against `implSampleRunAllPoly` (taking `p := False` makes `hcoll` vacuous and
the failure-probability term `1`). Rewrites `implSampleRunAllPoly` to `implSampleRun` via
`implSampleRunAllPoly_eq` and applies `kopis768_resampling_collWeight_error_bound` (shared-`A`
unseeded-CBD collision weight, not `AdmissibleKeySeededSpreadAssumptionA4`). -/
theorem kopis768_implSampleRun_bitVecPolyOracle_collWeight_bridge
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
    [Fintype (GaloisField 2 dKdf)] [DecidableEq (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)] [DecidableEq (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) {encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv} (hencDiv : Function.Injective encDiv)
    (hmCt : m ≤ dCt) {encCt : T.Ct → GaloisField 2 dCt} (hencCt : Function.Injective encCt)
    (hmSs : m ≤ dSs) {encSs : xiphosQDom T .H_ss → GaloisField 2 dSs} (hencSs : Function.Injective encSs)
    (hmFb : m ≤ dFb) {encFb : xiphosQDom T .H_fb → GaloisField 2 dFb} (hencFb : Function.Injective encFb)
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk} (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf} (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ} (hencQ : Function.Injective encQ)
    (msgDist : PMF (Poly2 xiphos768Params))
    (pubOf : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → Fin M → T.Pk)
    (ctOf : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → T.Ct)
    (cStarOf : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → T.AeadCt)
    (p : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → Prop)
    [DecidablePred p]
    (F : PkePublicKey xiphos768Params × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ → ℝ)
    (hF : ∀ ks, 0 ≤ F ks ∧ F ks ≤ 1)
    (hcoll : ∀ ks, p ks →
      |F ks - ((implSampleRunAllPoly cfg A b
        (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
        (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
        (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
        (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
        (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
        (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
        (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD)))
        (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal| ≤
        ∑' m', (msgDist m').toReal *
          (collProb (cbdSecretPMF xiphos768Params)
            (pkeEncryptFromNonce xiphos768Params) ks.1 m').toReal) :
    |(∑' ks, (kopisKeyGenPMF xiphos768Params ks).toReal * F ks) -
      (∑' ks, (kopisKeyGenPMF xiphos768Params ks).toReal *
        if p ks then ((implSampleRun cfg A b (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal else 0)| ≤
      (((2 ^ 1435 : ℕ) : ℝ≥0∞)⁻¹).toReal +
        ((kopisKeyGenPMF xiphos768Params).toOuterMeasure {ks | ¬ p ks}).toReal := by
  have heq : ∀ ks,
      ((implSampleRunAllPoly cfg A b
        (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
        (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
        (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
        (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
        (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
        (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
        (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD)))
        (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal =
      ((implSampleRun cfg A b (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal := fun ks =>
    congrArg (fun ν : PMF Bool => (ν true).toReal) <|
      implSampleRunAllPoly_eq cfg A b
        (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
        (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
        (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
        (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
        (bitVecPolyOraclePMF_kWiseUniform hmPk hencPk _)
        (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
        (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)
        (pubOf ks) (ctOf ks) (cStarOf ks)
  exact kopis768_resampling_collWeight_error_bound msgDist p F
    (fun ks => ((implSampleRun cfg A b (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal)
    hF (fun ks => ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)⟩)
    (fun ks hks => by simpa only [heq ks] using hcoll ks hks)

omit [Fintype T.FoRand] in
/-- **Kopis-1024 conditional averaging bridge into `implSampleRunAllPoly` (`≤ 2 ^ (-1717)`).**
`kopis768_implSampleRun_bitVecPolyOracle_collWeight_bridge` specialized to `xiphos1024Params`; same
conditional `hcoll` hypothesis (setting `p := False` makes `hcoll` vacuous and the failure term
`1`). -/
theorem kopis1024_implSampleRun_bitVecPolyOracle_collWeight_bridge
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {dDiv dCt dSs dFb dPk dKdf dQ : ℕ}
    [Fintype (GaloisField 2 dDiv)] [DecidableEq (GaloisField 2 dDiv)]
    [Fintype (GaloisField 2 dCt)] [DecidableEq (GaloisField 2 dCt)]
    [Fintype (GaloisField 2 dSs)] [DecidableEq (GaloisField 2 dSs)]
    [Fintype (GaloisField 2 dFb)] [DecidableEq (GaloisField 2 dFb)]
    [Fintype (GaloisField 2 dPk)] [DecidableEq (GaloisField 2 dPk)]
    [Fintype (GaloisField 2 dKdf)] [DecidableEq (GaloisField 2 dKdf)]
    [Fintype (GaloisField 2 dQ)] [DecidableEq (GaloisField 2 dQ)]
    (hmDiv : m ≤ dDiv) {encDiv : xiphosQDom T .H_div → GaloisField 2 dDiv} (hencDiv : Function.Injective encDiv)
    (hmCt : m ≤ dCt) {encCt : T.Ct → GaloisField 2 dCt} (hencCt : Function.Injective encCt)
    (hmSs : m ≤ dSs) {encSs : xiphosQDom T .H_ss → GaloisField 2 dSs} (hencSs : Function.Injective encSs)
    (hmFb : m ≤ dFb) {encFb : xiphosQDom T .H_fb → GaloisField 2 dFb} (hencFb : Function.Injective encFb)
    (hmPk : m ≤ dPk) {encPk : T.Pk → GaloisField 2 dPk} (hencPk : Function.Injective encPk)
    (hmKdf : m ≤ dKdf) {encKdf : xiphosQDom T .H_KDF → GaloisField 2 dKdf} (hencKdf : Function.Injective encKdf)
    (hmQ : m ≤ dQ) {encQ : T.Ct → GaloisField 2 dQ} (hencQ : Function.Injective encQ)
    (msgDist : PMF (Poly2 xiphos1024Params))
    (pubOf : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → Fin M → T.Pk)
    (ctOf : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → T.Ct)
    (cStarOf : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → T.AeadCt)
    (p : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → Prop)
    [DecidablePred p]
    (F : PkePublicKey xiphos1024Params × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ → ℝ)
    (hF : ∀ ks, 0 ≤ F ks ∧ F ks ≤ 1)
    (hcoll : ∀ ks, p ks →
      |F ks - ((implSampleRunAllPoly cfg A b
        (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
        (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
        (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
        (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
        (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
        (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
        (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD)))
        (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal| ≤
        ∑' m', (msgDist m').toReal *
          (collProb (cbdSecretPMF xiphos1024Params)
            (pkeEncryptFromNonce xiphos1024Params) ks.1 m').toReal) :
    |(∑' ks, (kopisKeyGenPMF xiphos1024Params ks).toReal * F ks) -
      (∑' ks, (kopisKeyGenPMF xiphos1024Params ks).toReal *
        if p ks then ((implSampleRun cfg A b (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal else 0)| ≤
      (((2 ^ 1717 : ℕ) : ℝ≥0∞)⁻¹).toReal +
        ((kopisKeyGenPMF xiphos1024Params).toOuterMeasure {ks | ¬ p ks}).toReal := by
  have heq : ∀ ks,
      ((implSampleRunAllPoly cfg A b
        (bitVecPolyOraclePMF hmDiv encDiv (2 * A.qRO .H_div))
        (bitVecPolyOraclePMF hmCt encCt (2 * (A.qRO .H_ct + M * A.qRO .H_ss)))
        (bitVecPolyOraclePMF hmSs encSs (2 * A.qRO .H_ss))
        (bitVecPolyOraclePMF hmFb encFb (2 * A.qRO .H_fb))
        (bitVecPolyOraclePMF hmPk encPk (2 * A.qRO .H_pk + M))
        (bitVecPolyOraclePMF hmKdf encKdf (2 * (A.qRO .H_KDF + qD)))
        (bitVecPolyOraclePMF hmQ encQ (2 * (A.qRO .H_ss + qD)))
        (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal =
      ((implSampleRun cfg A b (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal := fun ks =>
    congrArg (fun ν : PMF Bool => (ν true).toReal) <|
      implSampleRunAllPoly_eq cfg A b
        (bitVecPolyOraclePMF_kWiseUniform hmDiv hencDiv _)
        (bitVecPolyOraclePMF_kWiseUniform hmCt hencCt _)
        (bitVecPolyOraclePMF_kWiseUniform hmSs hencSs _)
        (bitVecPolyOraclePMF_kWiseUniform hmFb hencFb _)
        (bitVecPolyOraclePMF_kWiseUniform hmPk hencPk _)
        (bitVecPolyOraclePMF_kWiseUniform hmKdf hencKdf _)
        (bitVecPolyOraclePMF_kWiseUniform hmQ hencQ _)
        (pubOf ks) (ctOf ks) (cStarOf ks)
  exact kopis1024_resampling_collWeight_error_bound msgDist p F
    (fun ks => ((implSampleRun cfg A b (pubOf ks) (ctOf ks) (cStarOf ks)) true).toReal)
    hF (fun ks => ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ true)⟩)
    (fun ks hks => by simpa only [heq ks] using hcoll ks hks)

end AllSevenPoly

end Xiphos.QROM
