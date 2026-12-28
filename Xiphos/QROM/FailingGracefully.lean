module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.Oracle
public import Xiphos.QROM.O2H
public import Xiphos.QROM.CompressedOracle
public import Xiphos.QROM.FailureReduction
public import Xiphos.Security.Model

@[expose] public section

/-!
# Canonical Multi-Key HHM22 `M-FFP-NG` Game, Swapped-Expectation Bound, and DFMS22 Extraction

Provides the canonical multi-key non-generic decryption-failure game (`CanonicalMFfpNgGame`)
following Hövelmanns–Hülsing–Majenz (ePrint 2022/365, Fig. 15 and Thm. 10), together with
straight-line compressed-oracle candidate matching (DFMS22, ePrint 2021/280) aligned with
`CandidateExtraction.firstCandidate`'s keys-first `(j, msg)` order.

* **Canonical `M-FFP-NG` game**: `CanonicalMFfpNgGame` builds `corrDist` and `indDist` from two
  independently sampled honest key families `(s, rho)`, a public-only projection `pubOf`, and the
  actual PKE decryption-failure predicate.
* **Tight independent-key bound**: `mFfpNgStopProbAt_prod_eq` swaps `secDist` inside the output
  state sum because `B.run pub i` is independent of `sec` under `pubDist.prod secDist`, giving
  `mFfpNgGameIndProb ≤ δInd` and `(qD + 1) * δInd` with no `8 * qFO ^ 2 * G t` cliff.
* **Legacy fixed-key helpers**: the older single-key absolute failure-finding quantity is retained
  under the `legacyFixedKeyFfp*` prefix for reference only; it is not the HHM22 `M-FFP-NG` game.
* **Wave 2 cleanup**: the orphaned Wave 2 `closureFoSimBound`, `QromClosureFoHybrid`, and
  `qrom_closure_fo_sim_prob_le` chain has been removed in favor of `LiveCapstone`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security

/-! ## HHM22 / DFMS22 `γ`-spread and Zhandry collision error formulas -/

/-- Exact HHM22 / DFMS22 `γ`-spread error term:
`24 * qD * (qG + 2 * qD) * 2 ^ (-γ / 2) + 4 * qD * 2 ^ (-γ)`. -/
noncomputable def gammaSpreadError (qD qG γ : ℕ) : ℝ :=
  24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ +
    4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹

/-- `Real.sqrt ((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k`. -/
theorem sqrt_two_pow_two_mul (k : ℕ) : Real.sqrt ((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k := by
  rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
    Real.sqrt_sq (by positivity)]

/-- `gammaSpreadError` evaluated at even spread parameter `γ = 2 * k`. -/
theorem gammaSpreadError_even (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  unfold gammaSpreadError; rw [sqrt_two_pow_two_mul]

/-- `gammaSpreadError` is monotone in both query budgets `qD` and `qG`. -/
theorem gammaSpreadError_mono_queries {qD₁ qD₂ qG₁ qG₂ γ : ℕ}
    (hD : qD₁ ≤ qD₂) (hG : qG₁ ≤ qG₂) :
    gammaSpreadError qD₁ qG₁ γ ≤ gammaSpreadError qD₂ qG₂ γ := by
  unfold gammaSpreadError
  have : (qD₁ : ℝ) ≤ qD₂ := Nat.cast_le.mpr hD
  have : (qG₁ : ℝ) ≤ qG₂ := Nat.cast_le.mpr hG; gcongr

/-- Zhandry's quantum collision bound `8 * q ^ 3 / 2 ^ m`. -/
noncomputable def qromCollBound (q m : ℕ) : ℝ := 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ)

/-- `qromCollBound` is monotone in `q`. -/
theorem qromCollBound_mono {q₁ q₂ m : ℕ} (hq : q₁ ≤ q₂) :
    qromCollBound q₁ m ≤ qromCollBound q₂ m := by
  unfold qromCollBound; have : (q₁ : ℝ) ≤ q₂ := Nat.cast_le.mpr hq; gcongr

/-! ## `FinDist` pushforward and product constructors -/

namespace FinDist

/-- Push forward a finite distribution `μ` along `f : α → β`. -/
def map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) : FinDist β where
  w b := ∑ a : α, if f a = b then μ.w a else 0
  w_nonneg b := Finset.sum_nonneg fun a _ => by split_ifs; exact μ.w_nonneg a; exact le_rfl
  sum_w_eq_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ a : α, (∑ b : β, if f a = b then μ.w a else 0) = μ.w a := fun a => by
      rw [Finset.sum_eq_single (f a)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ (f a)) h
    simp_rw [hinner]; exact μ.sum_w_eq_one

/-- Product distribution of two independent finite distributions `μ` and `ν`. -/
def prod {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  w ab := μ.w ab.1 * ν.w ab.2
  w_nonneg ab := mul_nonneg (μ.w_nonneg ab.1) (ν.w_nonneg ab.2)
  sum_w_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_w_eq_one, mul_one]
    exact μ.sum_w_eq_one

/-- Expectation under `μ.map f` equals expectation of `g ∘ f` under `μ`. -/
theorem expect_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (f : α → β) (g : β → ℝ) :
    (μ.map f).expect g = μ.expect (fun a => g (f a)) := by
  unfold expect map; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ (f a)) h

/-- Expectation under `μ.prod ν` factors as an iterated expectation. -/
theorem expect_prod {α β : Type*} [Fintype α] [Fintype β]
    (μ : FinDist α) (ν : FinDist β) (f : α × β → ℝ) :
    (μ.prod ν).expect f = μ.expect fun a => ν.expect fun b => f (a, b) := by
  unfold expect prod; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _

end FinDist

/-! ## Swapped-expectation independent-key `M-FFP-NG` bound -/

section SwappedExpectation

variable {PubData SecData KeyIdx Msg Rand State : Type*}
  [Fintype PubData] [Fintype SecData] [Fintype State] {qD : ℕ}
  (Gm : MFfpNgGame PubData SecData KeyIdx Msg Rand)
  (B : MFfpNgAdv PubData KeyIdx Msg Rand State qD)

/-- **Swapped expectation identity for product `indDist`.** Under `pubDist.prod secDist`,
`B.run pub i` is independent of `sec`, so the failure check averages over `sec` *after* `B`
outputs its candidate state `st`. -/
theorem mFfpNgStopProbAt_prod_eq
    (pubDist : FinDist PubData) (secDist : FinDist SecData) (i : Fin (qD + 1)) :
    mFfpNgStopProbAt Gm B (pubDist.prod secDist) i =
      pubDist.expect fun pub => ∑ st : State,
        ‖B.run pub i st‖ ^ 2 *
          secDist.prob (fun sec => mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true) := by
  unfold mFfpNgStopProbAt
  rw [FinDist.expect_prod]
  refine Finset.sum_congr rfl fun pub _ => congrArg (pubDist.w pub * ·) ?_
  have hmeas : ∀ sec : SecData,
      measProb (mFfpNgCheckProj Gm B.readCandidate pub sec) (B.run pub i) =
        ∑ st : State,
          if mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true then ‖B.run pub i st‖ ^ 2 else 0 := by
    intro sec
    simp only [measProb, QState.norm_sq_eq]
    refine Finset.sum_congr rfl fun st _ => ?_
    change ‖(if mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true then B.run pub i st else 0)‖ ^ 2 = _
    by_cases h : mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true <;> simp [h]
  unfold FinDist.expect FinDist.prob
  simp_rw [hmeas, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  refine Finset.sum_congr rfl fun sec _ => ?_
  by_cases h : mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true <;> simp [h, mul_comm]

/-- **Per-stopping-index tight independent-key bound.** If every fixed `(pub, cand)` fails under
`secDist` with probability at most `δInd`, then `mFfpNgStopProbAt Gm B (pubDist.prod secDist) i ≤ δInd`. -/
theorem mFfpNgStopProbAt_prod_le
    (pubDist : FinDist PubData) (secDist : FinDist SecData) (i : Fin (qD + 1))
    {δInd : ℝ} (hδ0 : 0 ≤ δInd)
    (hfail : ∀ pub c, secDist.prob (fun sec => Gm.failCheck pub sec c = true) ≤ δInd) :
    mFfpNgStopProbAt Gm B (pubDist.prod secDist) i ≤ δInd := by
  rw [mFfpNgStopProbAt_prod_eq]
  refine pubDist.expect_le_const fun pub => ?_
  have hst : ∀ st : State,
      secDist.prob (fun sec => mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true) ≤ δInd := by
    intro st
    cases hc : B.readCandidate st with
    | none =>
      have : secDist.prob (fun sec => mFfpNgFailOpt Gm pub sec none = true) = 0 := by
        simp [FinDist.prob, mFfpNgFailOpt]
      linarith
    | some c =>
      exact (Finset.sum_congr rfl fun sec _ => by
        by_cases h : Gm.failCheck pub sec c = true <;> simp [mFfpNgFailOpt, h]).trans_le (hfail pub c)
  calc ∑ st : State,
        ‖B.run pub i st‖ ^ 2 *
          secDist.prob (fun sec => mFfpNgFailOpt Gm pub sec (B.readCandidate st) = true)
      ≤ ∑ st : State, ‖B.run pub i st‖ ^ 2 * δInd :=
        Finset.sum_le_sum fun st _ => mul_le_mul_of_nonneg_left (hst st) (sq_nonneg _)
    _ = ‖B.run pub i‖ ^ 2 * δInd := by rw [← Finset.sum_mul, QState.norm_sq_eq]
    _ ≤ 1 * δInd := mul_le_mul_of_nonneg_right
        (by nlinarith [B.run_norm_le pub i, norm_nonneg (B.run pub i)]) hδ0
    _ = δInd := one_mul δInd

/-- **Tight independent-key `M-FFP-NG` bound.** When `Gm.indDist = pubDist.prod secDist` and
every fixed `(pub, cand)` fails under `secDist` with probability at most `δInd`, we have
`mFfpNgGameIndProb Gm B ≤ δInd` with no `qFO ^ 2 * G t` overhead. -/
theorem mFfpNgGameIndProb_prod_le
    (pubDist : FinDist PubData) (secDist : FinDist SecData)
    (hind : Gm.indDist = pubDist.prod secDist)
    {δInd : ℝ} (hδ0 : 0 ≤ δInd)
    (hfail : ∀ pub c, secDist.prob (fun sec => Gm.failCheck pub sec c = true) ≤ δInd) :
    mFfpNgGameIndProb Gm B ≤ δInd := by
  unfold mFfpNgGameIndProb; rw [hind, div_le_iff₀ (by positivity)]
  calc ∑ i : Fin (qD + 1), mFfpNgStopProbAt Gm B (pubDist.prod secDist) i
      ≤ ∑ _i : Fin (qD + 1), δInd :=
        Finset.sum_le_sum fun i _ => mFfpNgStopProbAt_prod_le Gm B pubDist secDist i hδ0 hfail
    _ = δInd * ((qD : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]; ring

/-- **HHM22 Thm. 10 failure-sum bound with tight `(qD + 1) * δInd` term.** -/
theorem sum_ffp_le_ng_add_δInd {p : Fin qD → ℝ} {δStar δInd : ℝ}
    (pubDist : FinDist PubData) (secDist : FinDist SecData)
    (hind : Gm.indDist = pubDist.prod secDist)
    (hδ0 : 0 ≤ δInd)
    (hfail : ∀ pub c, secDist.prob (fun sec => Gm.failCheck pub sec c = true) ≤ δInd)
    (L : StoppingSimLink Gm B p δStar) :
    δStar + ∑ i : Fin qD, p i ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv Gm B + ((qD : ℝ) + 1) * δInd := by
  have h1 := sum_ffp_le_ng_add_ind L
  have h2 := mFfpNgGameIndProb_prod_le Gm B pubDist secDist hind hδ0 hfail
  nlinarith [show (0 : ℝ) ≤ (qD : ℝ) + 1 by positivity]

/-- **Recorded-hybrid failure bound with tight `(qD + 1) * δInd` term** (eliminating the
`8 * qFO ^ 2 * G t` cliff). -/
theorem recorded_hybrid_le_mFfpNg_δInd {ι : Type*} [Fintype ι]
    (C : RecordedHybridChain ι qD)
    (pubDist : FinDist PubData) (secDist : FinDist SecData)
    (hind : Gm.indDist = pubDist.prod secDist)
    {δStar δInd : ℝ} (hδStar : 0 ≤ δStar) (hδInd : 0 ≤ δInd)
    (hfail : ∀ pub c, secDist.prob (fun sec => Gm.failCheck pub sec c = true) ≤ δInd)
    (L : StoppingSimLink Gm B C.roundFailProb δStar) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv Gm B + ((qD : ℝ) + 1) * δInd := by
  have h1 := recorded_hybrid_le_mFfpNg_add_ind C hδStar L
  have h2 := mFfpNgGameIndProb_prod_le Gm B pubDist secDist hind hδInd hfail
  nlinarith [show (0 : ℝ) ≤ (qD : ℝ) + 1 by positivity]

end SwappedExpectation

/-! ## Canonical multi-key HHM22 `M-FFP-NG` game -/

/-- Canonical multi-key HHM22 `M-FFP-NG` game built from an honest key-generation distribution
over `(s, rho)` tuples. Correlated game `K_0` shares one sampled key family between `pub` and
`sec`; independent game `K_1` samples `pub` and `sec'` independently. -/
structure CanonicalMFfpNgGame (T : XiphosTypes) (M : ℕ)
    [Fintype T.SecretVec] [Fintype T.Seed] [Fintype T.Pk] where
  /-- Xiphos algorithm bundle providing `derivePk`, `pkeEncrypt`, and `pkeDecrypt`. -/
  alg : XiphosAlg T
  /-- Honest key-generation distribution over `(s, rhoOf)` for `M` diversified keys. -/
  keyDist : FinDist (T.SecretVec × (Fin M → T.Seed))

namespace CanonicalMFfpNgGame

variable {T : XiphosTypes} {M : ℕ}
  [Fintype T.SecretVec] [Fintype T.Seed] [Fintype T.Pk]
  (G : CanonicalMFfpNgGame T M)

/-- Public-only projection extracting the `M` diversified public keys from `(s, rhoOf)`. -/
def pubOf (k : T.SecretVec × (Fin M → T.Seed)) : Fin M → T.Pk :=
  fun j => G.alg.derivePk k.1 (k.2 j)

/-- Marginal distribution of the public-key family under `G.keyDist`. -/
def pubDist [DecidableEq T.Pk] : FinDist (Fin M → T.Pk) :=
  G.keyDist.map G.pubOf

/-- Correlated distribution `K_0`: `(pubOf k, k)` for a single honest key family `k ← keyDist`. -/
def corrDist [DecidableEq T.Pk] [DecidableEq T.SecretVec] [DecidableEq T.Seed] :
    FinDist ((Fin M → T.Pk) × (T.SecretVec × (Fin M → T.Seed))) :=
  G.keyDist.map fun k => (G.pubOf k, k)

/-- Independent distribution `K_1`: `(pubOf k₀, k₁)` for two independently sampled honest key
families `k₀, k₁ ← keyDist`. -/
def indDist [DecidableEq T.Pk] :
    FinDist ((Fin M → T.Pk) × (T.SecretVec × (Fin M → T.Seed))) :=
  G.pubDist.prod G.keyDist

/-- Actual PKE decryption-failure predicate checked against `sec = (s, rhoOf)` at key index
`c.idx`: returns `true` iff decrypting `pkeEncrypt c.rand (derivePk s (rhoOf c.idx)) c.msg` does
not recover `c.msg`. -/
def failCheck (_pub : Fin M → T.Pk) (sec : T.SecretVec × (Fin M → T.Seed))
    (c : FfpCandidate (Fin M) T.Msg T.FoRand) : Bool :=
  letI := T.decEqMsg
  decide (G.alg.pkeDecrypt sec.1
    (G.alg.pkeEncrypt c.rand (G.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg)

/-- Lower `CanonicalMFfpNgGame` to the abstract `MFfpNgGame` consumed by `FailureReduction`. -/
def toGame [DecidableEq T.Pk] [DecidableEq T.SecretVec] [DecidableEq T.Seed] :
    MFfpNgGame (Fin M → T.Pk) (T.SecretVec × (Fin M → T.Seed)) (Fin M) T.Msg T.FoRand where
  corrDist := G.corrDist
  indDist := G.indDist
  failCheck := G.failCheck

/-- On any correlated pair `(pubOf k, k)`, `failCheck` evaluates decryption failure against the
published key `pubOf k c.idx`. -/
theorem failCheck_eq_pub_on_corr (k : T.SecretVec × (Fin M → T.Seed))
    (c : FfpCandidate (Fin M) T.Msg T.FoRand) :
    letI := T.decEqMsg
    G.failCheck (G.pubOf k) k c =
      decide (G.alg.pkeDecrypt k.1 (G.alg.pkeEncrypt c.rand (G.pubOf k c.idx) c.msg) ≠ c.msg) :=
  rfl

/-- Perfect PKE correctness forces the canonical correlated acceptance probability to `0`. -/
theorem corrProb_eq_zero_of_perfect [DecidableEq T.Pk] [DecidableEq T.SecretVec]
    [DecidableEq T.Seed] {qD : ℕ} {State : Type*} [Fintype State]
    (B : MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State qD)
    (hcorr : ∀ (s : T.SecretVec) (rho : T.Seed) (msg : T.Msg) (r : T.FoRand),
      G.alg.pkeDecrypt s (G.alg.pkeEncrypt r (G.alg.derivePk s rho) msg) = msg) :
    mFfpNgGameCorrProb G.toGame B = 0 :=
  mFfpNgGameCorrProb_eq_zero_of_correct G.toGame B fun _ sec c => by
    let _ := T.decEqMsg
    simp [toGame, failCheck, hcorr]

/-- **Canonical swapped-expectation bound for `p_ind`.** If every fixed candidate `(j, msg, r)`
fails under a freshly sampled honest key `sec ← G.keyDist` with probability at most `δInd`, then
`mFfpNgGameIndProb G.toGame B ≤ δInd`. -/
theorem indProb_le [DecidableEq T.Pk] [DecidableEq T.SecretVec] [DecidableEq T.Seed]
    {qD : ℕ} {State : Type*} [Fintype State]
    (B : MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State qD)
    {δInd : ℝ} (hδ0 : 0 ≤ δInd)
    (hfail : ∀ (c : FfpCandidate (Fin M) T.Msg T.FoRand),
      letI := T.decEqMsg
      G.keyDist.prob (fun sec =>
        G.alg.pkeDecrypt sec.1
          (G.alg.pkeEncrypt c.rand (G.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) ≤ δInd) :
    mFfpNgGameIndProb G.toGame B ≤ δInd :=
  mFfpNgGameIndProb_prod_le G.toGame B G.pubDist G.keyDist rfl hδ0 fun _pub c => by
    let _ := T.decEqMsg
    exact (Finset.sum_congr rfl fun sec _ => by
      by_cases h : G.alg.pkeDecrypt sec.1
        (G.alg.pkeEncrypt c.rand (G.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg <;>
        simp [toGame, failCheck, h]).trans_le (hfail c)

/-- **Canonical recorded-hybrid failure bound** with tight `(qD + 1) * δInd` overhead. -/
theorem recorded_hybrid_le [DecidableEq T.Pk] [DecidableEq T.SecretVec] [DecidableEq T.Seed]
    {ι : Type*} [Fintype ι] {qD : ℕ} {State : Type*} [Fintype State]
    (C : RecordedHybridChain ι qD)
    (B : MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State qD)
    {δStar δInd : ℝ} (hδStar : 0 ≤ δStar) (hδInd : 0 ≤ δInd)
    (hfail : ∀ (c : FfpCandidate (Fin M) T.Msg T.FoRand),
      letI := T.decEqMsg
      G.keyDist.prob (fun sec =>
        G.alg.pkeDecrypt sec.1
          (G.alg.pkeEncrypt c.rand (G.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) ≤ δInd)
    (L : StoppingSimLink G.toGame B C.roundFailProb δStar) :
    |C.hybridProb 0 - C.hybridProb (Fin.last qD)| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv G.toGame B + ((qD : ℝ) + 1) * δInd :=
  recorded_hybrid_le_mFfpNg_δInd G.toGame B C G.pubDist G.keyDist rfl hδStar hδInd
    (fun _pub c => by
      let _ := T.decEqMsg
      exact (Finset.sum_congr rfl fun sec _ => by
        by_cases h : G.alg.pkeDecrypt sec.1
          (G.alg.pkeEncrypt c.rand (G.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg <;>
          simp [toGame, failCheck, h]).trans_le (hfail c)) L

end CanonicalMFfpNgGame

/-- Numerical sanity check: with the swapped-expectation `(qD + 1) * δInd` term, both Kopis-768
(`δInd = 2 ^ (-136)`) and Kopis-1024 (`δInd = 2 ^ (-165)`) remain strictly below `2 ^ (-60)` even
at `qD = 2 ^ 64` (with no `qFO ^ 2 * G t` cliff). -/
theorem canonical_mFfpNg_kopis_no_cliff :
    (((2 ^ 64 : ℕ) : ℝ) + 1) * (2 ^ 136 : ℝ)⁻¹ < (2 ^ 71 : ℝ)⁻¹ ∧
      (2 ^ 71 : ℝ)⁻¹ < (2 ^ 60 : ℝ)⁻¹ ∧
      (((2 ^ 64 : ℕ) : ℝ) + 1) * (2 ^ 165 : ℝ)⁻¹ < (2 ^ 100 : ℝ)⁻¹ ∧
      (2 ^ 100 : ℝ)⁻¹ < (2 ^ 60 : ℝ)⁻¹ := by
  push_cast; norm_num

/-! ## Legacy fixed-key absolute failure-finding helpers (retired, not HHM22 `M-FFP-NG`) -/

section LegacyFixedKey

variable {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]
  (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand) (s : T.SecretVec)
  (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)

/-- `(j, msg)` triggers a PKE decryption failure under `s`, `pubKeys`, `pubPkh`, and `hFO`. -/
def IsFailingPlaintext (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) : Prop :=
  alg.pkeDecrypt s (alg.pkeEncrypt (hFO (msg, pubPkh j)) (pubKeys j).2 msg) ≠ msg

/-- Decidability of `IsFailingPlaintext` from `DecidableEq T.Msg`. -/
instance instDecidableIsFailingPlaintext (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) :
    Decidable (IsFailingPlaintext alg s pubKeys pubPkh hFO j msg) := by
  letI := T.decEqMsg; exact inferInstanceAs (Decidable (_ ≠ _))

/-- Non-fabricable failure witness: `(idx, msg)` failing PKE decryption under `s` and `hFO`. -/
structure MFfpNgWitness (hFO : T.Msg × T.PkHash → T.FoRand) where
  /-- Index of the diversified public key witnessing the failure. -/
  idx : Fin M
  /-- Message whose FO re-encryption fails decryption under `s`. -/
  msg : T.Msg
  /-- Failure certificate under `s` and `hFO`. -/
  fails : IsFailingPlaintext alg s pubKeys pubPkh hFO idx msg

/-- Non-fabricability: a perfectly correct PKE on secret `s` admits no `MFfpNgWitness`. -/
theorem MFfpNgWitness.isEmpty_of_perfect_correctness (hFO : T.Msg × T.PkHash → T.FoRand)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    IsEmpty (MFfpNgWitness alg s pubKeys pubPkh hFO) := ⟨fun w => w.fails (hcorr _ _ _)⟩

/-- Legacy orthogonal projector onto workspace states outputting a failing pair `(j, msg)` for a
fixed secret `s`. Superseded by `CanonicalMFfpNgGame` / `mFfpNgCheckProj`. -/
def legacyFixedKeyFfpOutputProj (hFO : T.Msg × T.PkHash → BitVec m)
    (extractOutput : Z → Fin M × T.Msg) :
    QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z) :=
  letI := T.decEqMsg
  coordProj {t | IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
    (extractOutput t.2.2).1 (extractOutput t.2.2).2}

/-- `legacyFixedKeyFfpOutputProj` is an orthogonal projector. -/
theorem legacyFixedKeyFfpOutputProj_isProj (hFO : T.Msg × T.PkHash → BitVec m)
    (extractOutput : Z → Fin M × T.Msg) :
    IsProj (legacyFixedKeyFfpOutputProj alg toFoRand s pubKeys pubPkh hFO extractOutput) := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; exact coordProj_isProj _

/-- Legacy fixed-key `q`-query failure-finding adversary. Not the HHM22 `M-FFP-NG` game; use
`MFfpNgAdv` with `CanonicalMFfpNgGame` instead. -/
structure LegacyFixedKeyFfpAdversary (T : XiphosTypes) (M m : ℕ) (Z : Type*) [Fintype Z] (q : ℕ) where
  /-- Quantum algorithm instantiated on `pubKeys` and classical `ivk_c`. -/
  algOf : (Fin M → T.Div × T.Pk) → T.ClassicalIvk →
    @QAlg (T.Msg × T.PkHash) (BitVec m) Z
      (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash) (instFintypeBitVec m) _ q
  /-- Classical readout extracting `(j, msg)` from the workspace register. -/
  extractOutput : Z → Fin M × T.Msg

/-- Legacy fixed-key absolute failure-finding probability averaged over `hFO`. Superseded by
`CanonicalMFfpNgGame` and `mFfpNgBitGuessAdv`. -/
noncomputable def legacyFixedKeyFfpAdvantage (ivkC : T.ClassicalIvk)
    (A : LegacyFixedKeyFfpAdversary T M m Z q) : ℝ :=
  letI := T.fintypeMsg; letI := T.fintypePkHash; letI := T.decEqMsg; letI := T.decEqPkHash
  (∑ hFO : T.Msg × T.PkHash → BitVec m,
    measProb (legacyFixedKeyFfpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
      (runQAlgBitVec (A.algOf pubKeys ivkC) hFO)) /
    (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)

/-- Perfect correctness on secret `s` forces `legacyFixedKeyFfpAdvantage = 0`. -/
theorem legacyFixedKeyFfpAdvantage_eq_zero_of_correct (ivkC : T.ClassicalIvk)
    (A : LegacyFixedKeyFfpAdversary T M m Z q)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    legacyFixedKeyFfpAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 0 := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; let _ := T.decEqMsg; let _ := T.decEqPkHash
  unfold legacyFixedKeyFfpAdvantage
  have hzero : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (legacyFixedKeyFfpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 0 := fun hFO => by
    unfold measProb
    have hp : legacyFixedKeyFfpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 0 := by
      ext t
      have hnf : ¬ IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 := fun h => h (hcorr _ _ _)
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 then _ else 0) = 0
      simp [hnf]
    simp [hp]
  simp [hzero]

/-- Non-vacuity: an always-failing pair `(j₀, m₀)` yields a `0`-query adversary with legacy
fixed-key failure-finding probability `1`. -/
theorem legacyFixedKeyFfpAdvantage_eq_one_of_always_failing (ivkC : T.ClassicalIvk) (j₀ : Fin M)
    (m₀ : T.Msg)
    (hfail : ∀ r : T.FoRand, alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j₀).2 m₀) ≠ m₀) :
    ∃ A : LegacyFixedKeyFfpAdversary T M m Unit 0,
      legacyFixedKeyFfpAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 1 := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; let _ := T.decEqMsg; let _ := T.decEqPkHash
  let A : LegacyFixedKeyFfpAdversary T M m Unit 0 :=
    { algOf := fun _ _ => QAlg.trivial (m₀, pubPkh j₀) (0 : BitVec m) () 0
      extractOutput := fun _ => (j₀, m₀) }
  refine ⟨A, ?_⟩; unfold legacyFixedKeyFfpAdvantage
  have hone : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (legacyFixedKeyFfpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 1 := fun hFO => by
    unfold measProb
    have hfix : legacyFixedKeyFfpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) =
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO := by
      ext t
      have hf : IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ := hfail _
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ then
        _ else 0) = _
      simp [hf]
    rw [hfix, norm_runQAlgBitVec, one_pow]
  simp [hone, Finset.sum_const]

end LegacyFixedKey

/-! ## Compressed-DB FO encryption relation and DFMS22 straight-line extraction -/

section FoExtract

variable {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
  (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)

/-- `H_FO` entry `(msg, pkh) ↦ r` re-encrypting under some published key to `ct`. -/
def foEncRel : (T.Msg × T.PkHash) → BitVec m → Prop :=
  fun x r => ∃ j : Fin M, x.2 = pubPkh j ∧ alg.pkeEncrypt (toFoRand r) (pubKeys j).2 x.1 = ct

/-- Decidability of `foEncRel` from `DecidableEq T.PkHash` and `DecidableEq T.Ct`. -/
instance instDecidableRelFoEncRel : DecidableRel (foEncRel alg toFoRand pubKeys pubPkh ct) :=
  fun _ _ => by letI := T.decEqPkHash; letI := T.decEqCt; exact Fintype.decidableExistsFintype

/-- Under injective `pubPkh` and `Γ`-bounded encryption fibers, `foEncRel` fibers have card `≤ Γ`. -/
theorem foEncRel_fiber_card_le (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (x : T.Msg × T.PkHash) :
    (Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x)).card ≤ Γ := by
  by_cases hex : ∃ j : Fin M, x.2 = pubPkh j
  · rcases hex with ⟨j, hj⟩
    refine (Finset.card_le_card fun r hr => ?_).trans (hspread (pubKeys j).2 x.1 ct)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, foEncRel] at hr ⊢
    rcases hr with ⟨j', hj', hct⟩; rwa [hinjPkh (hj'.symm.trans hj)] at hct
  · have : Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, foEncRel]; exact fun ⟨j, hj, _⟩ => hex ⟨j, hj⟩
    rw [this, Finset.card_empty]; exact Nat.zero_le Γ

/-- **DFMS22 single-step straight-line extraction disturbance on `H_FO`.** -/
theorem qrom_fo_extract_disturbance_error_bound {q₂ γ : ℕ} {Z : Type*} [Fintype Z]
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹)
    (step : Fin (q₂ + 1) →
      (QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
        QState ((T.Msg × T.PkHash) × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k))
    {P : QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z)} (hP : IsProj P)
    {ψ : QState ((T.Msg × T.PkHash) × BitVec m × Z × DB (T.Msg × T.PkHash) m)} (hψ : ‖ψ‖ ≤ 1) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.Msg := T.decEqMsg
    letI : DecidableEq T.PkHash := T.decEqPkHash
    let R := foEncRel alg toFoRand pubKeys pubPkh ct
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj R ψ)))| ≤
      8 * (q₂ : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; let _ := T.decEqMsg; let _ := T.decEqPkHash
  have hbase := online_extract_error_bound step hstep (foEncRel alg toFoRand pubKeys pubPkh ct) Γ
    (foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread) hP hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ :=
    (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_inv _)
  exact hbase.trans (by gcongr)

end FoExtract

/-! ## Secret-free compressed-DB simulator (keys-first order) and omitted-`pkh_d` soundness -/

section Sim

variable {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
  (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
  (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)

/-- Scan `js` for a published key whose `D_FO (msg, H_pk pk_j)` entry passes Stage 1. -/
def matchDbKey? (q : DecapQuery T) (msg : T.Msg) : List (Fin M) → Option (Fin M × T.Plaintext)
  | [] => none
  | j :: rest =>
    letI := T.decEqCt; letI := T.decEqDiv
    let (dJ, pkJ) := pubKeys j
    match D_FO (msg, O .H_pk pkJ) with
    | some rBits =>
      if alg.pkeEncrypt (toFoRand rBits) pkJ msg = q.ctX then
        let kEnc := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))
        match alg.aeadDecrypt kEnc q.aeadCt with
        | some pt => if alg.extractDiv pt = dJ then some (j, pt)
            else matchDbKey? q msg rest
        | none => matchDbKey? q msg rest
      else matchDbKey? q msg rest
    | none => matchDbKey? q msg rest

/-- Soundness of `matchDbKey?`. -/
theorem matchDbKey_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msg : T.Msg} {js : List (Fin M)} {j : Fin M} {pt : T.Plaintext}
    (h : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg js = some (j, pt)) :
    j ∈ js ∧ ∃ rBits : BitVec m, D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧ alg.extractDiv pt = (pubKeys j).1 := by
  let _ := T.decEqCt; let _ := T.decEqDiv
  induction js with
  | nil => simp [matchDbKey?] at h
  | cons _ rest ih =>
    simp only [matchDbKey?] at h; repeat split at h
    all_goals first
      | (cases h; exact ⟨List.mem_cons_self, _, ‹_›, ‹_›, ‹_›, ‹_›⟩)
      | (obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩)

/-- Completeness of `matchDbKey?`. -/
theorem matchDbKey_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msg : T.Msg} {js : List (Fin M)}
    (h : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg js = none) :
    ∀ j ∈ js, ∀ (rBits : BitVec m) (pt : T.Plaintext),
      D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt → alg.extractDiv pt = (pubKeys j).1 → False := by
  let _ := T.decEqCt; let _ := T.decEqDiv
  induction js with
  | nil => intro _ hj; cases hj
  | cons _ rest ih =>
    intro j hj rBits pt hd hct haead hdiv; simp only [matchDbKey?] at h
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [hd] at h; simp [hct, haead, hdiv] at h
    · repeat split at h
      all_goals first | cases h | exact ih h j hj' rBits pt hd hct haead hdiv

/-- Scan `msgs` for a message whose `D_FO (msg, H_pk pk_j)` entry passes Stage 1 under key `j`. -/
def matchDbMsg? (q : DecapQuery T) (j : Fin M) : List T.Msg → Option (T.Msg × T.Plaintext)
  | [] => none
  | msg :: rest =>
    letI := T.decEqCt; letI := T.decEqDiv
    let (dJ, pkJ) := pubKeys j
    match D_FO (msg, O .H_pk pkJ) with
    | some rBits =>
      if alg.pkeEncrypt (toFoRand rBits) pkJ msg = q.ctX then
        let kEnc := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))
        match alg.aeadDecrypt kEnc q.aeadCt with
        | some pt => if alg.extractDiv pt = dJ then some (msg, pt)
            else matchDbMsg? q j rest
        | none => matchDbMsg? q j rest
      else matchDbMsg? q j rest
    | none => matchDbMsg? q j rest

/-- Soundness of `matchDbMsg?`. -/
theorem matchDbMsg_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {j : Fin M} {msgs : List T.Msg} {msg : T.Msg} {pt : T.Plaintext}
    (h : matchDbMsg? alg toFoRand pubKeys ivkC O D_FO q j msgs = some (msg, pt)) :
    msg ∈ msgs ∧ ∃ rBits : BitVec m, D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧ alg.extractDiv pt = (pubKeys j).1 := by
  let _ := T.decEqCt; let _ := T.decEqDiv
  induction msgs with
  | nil => simp [matchDbMsg?] at h
  | cons _ rest ih =>
    simp only [matchDbMsg?] at h; repeat split at h
    all_goals first
      | (cases h; exact ⟨List.mem_cons_self, _, ‹_›, ‹_›, ‹_›, ‹_›⟩)
      | (obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩)

/-- Completeness of `matchDbMsg?`. -/
theorem matchDbMsg_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {j : Fin M} {msgs : List T.Msg}
    (h : matchDbMsg? alg toFoRand pubKeys ivkC O D_FO q j msgs = none) :
    ∀ msg ∈ msgs, ∀ (rBits : BitVec m) (pt : T.Plaintext),
      D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt → alg.extractDiv pt = (pubKeys j).1 → False := by
  let _ := T.decEqCt; let _ := T.decEqDiv
  induction msgs with
  | nil => intro _ hm; cases hm
  | cons _ rest ih =>
    intro msg hm rBits pt hd hct haead hdiv; simp only [matchDbMsg?] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hd] at h; simp [hct, haead, hdiv] at h
    · repeat split at h
      all_goals first | cases h | exact ih h msg hm' rBits pt hd hct haead hdiv

/-- Scan published key indices `js` (keys-first) and candidate messages `msgs` for a Stage-1
match in `D_FO` (zero access to `s`). -/
def findDbCandidateAux? (q : DecapQuery T) (msgs : List T.Msg) :
    List (Fin M) → Option (Fin M × T.Msg × T.Plaintext)
  | [] => none
  | j :: rest =>
    match matchDbMsg? alg toFoRand pubKeys ivkC O D_FO q j msgs with
    | some (msg, pt) => some (j, msg, pt)
    | none => findDbCandidateAux? q msgs rest

/-- Scan `(j, msg)` in canonical **keys-first** order (`List.finRange M`, then `msgs`) for a
Stage-1 match in `D_FO` (zero access to `s`), matching `CandidateExtraction.firstCandidate`. -/
def findDbCandidate? (q : DecapQuery T) (msgs : List T.Msg) :
    Option (Fin M × T.Msg × T.Plaintext) :=
  findDbCandidateAux? alg toFoRand pubKeys ivkC O D_FO q msgs (List.finRange M)

/-- Soundness of `findDbCandidateAux?`. -/
theorem findDbCandidateAux_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg} {js : List (Fin M)}
    {j : Fin M} {msg : T.Msg} {pt : T.Plaintext}
    (h : findDbCandidateAux? alg toFoRand pubKeys ivkC O D_FO q msgs js = some (j, msg, pt)) :
    j ∈ js ∧ msg ∈ msgs ∧ ∃ rBits : BitVec m, D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧ alg.extractDiv pt = (pubKeys j).1 := by
  induction js with
  | nil => simp [findDbCandidateAux?] at h
  | cons j₀ rest ih =>
    simp only [findDbCandidateAux?] at h
    cases hm : matchDbMsg? alg toFoRand pubKeys ivkC O D_FO q j₀ msgs with
    | some mp => rw [hm] at h; cases h; exact ⟨List.mem_cons_self, matchDbMsg_some hm⟩
    | none =>
      rw [hm] at h; obtain ⟨hj, hmsg, w⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hj, hmsg, w⟩

/-- Soundness of `findDbCandidate?`. -/
theorem findDbCandidate_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg} {j : Fin M} {msg : T.Msg} {pt : T.Plaintext}
    (h : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs = some (j, msg, pt)) :
    msg ∈ msgs ∧ ∃ rBits : BitVec m, D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧ alg.extractDiv pt = (pubKeys j).1 :=
  (findDbCandidateAux_some h).2

/-- Completeness of `findDbCandidateAux?`. -/
theorem findDbCandidateAux_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg} {js : List (Fin M)}
    (h : findDbCandidateAux? alg toFoRand pubKeys ivkC O D_FO q msgs js = none) :
    ∀ j ∈ js, ∀ (msg : T.Msg) (rBits : BitVec m) (pt : T.Plaintext),
      msg ∈ msgs → D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt → alg.extractDiv pt = (pubKeys j).1 → False := by
  induction js with
  | nil => intro _ hj; cases hj
  | cons _ rest ih =>
    intro j hj msg rBits pt hmem hd hct haead hdiv; simp only [findDbCandidateAux?] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp hj with rfl | hj'
      · exact matchDbMsg_none ‹_› msg hmem rBits pt hd hct haead hdiv
      · exact ih h j hj' msg rBits pt hmem hd hct haead hdiv

/-- Completeness of `findDbCandidate?`. -/
theorem findDbCandidate_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg}
    (h : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs = none) :
    ∀ (j : Fin M) (msg : T.Msg) (rBits : BitVec m) (pt : T.Plaintext),
      msg ∈ msgs → D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt → alg.extractDiv pt = (pubKeys j).1 → False :=
  fun j => findDbCandidateAux_none h j (List.mem_finRange j)

/-- **Secret-free compressed-DB U-12 simulator (`simDecapU12FromDB`).** Uses only `pubKeys`,
classical `ivk_c`, and `D_FO` in canonical keys-first order (zero access to `s`). -/
def simDecapU12FromDB (msgs : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  match findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | none => .botStage1
  | some (_, _, pt) =>
    match alg.checkNote ivkC q.epk pt with | none => .botStage2 | some n => .note n

/-- Non-fabricable break data for disagreement between real `O_Dec^{U12}` and `simDecapU12FromDB`. -/
inductive QromClosureFoBreak (alg : XiphosAlg T) (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (msgs : List T.Msg) (q : DecapQuery T) where
  /-- Concrete decryption-failure witness found in `D_FO`. -/
  | ffpWitness (w : MFfpNgWitness alg s pubKeys (fun j => O .H_pk (pubKeys j).2) (O .H_FO))
  /-- Valid ciphertext for a published key whose `(msg, pkh_j)` is missing from `D_FO` or `msgs`. -/
  | unextractedValidCt (j : Fin M) (msg : T.Msg) (pt : T.Plaintext)
      (hm : msg = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt = some pt)
      (hdiv : alg.extractDiv pt = (pubKeys j).1)
      (hreenc : alg.pkeEncrypt (O .H_FO (msg, O .H_pk (pubKeys j).2)) (pubKeys j).2 msg = q.ctX)
      (hmissing : D_FO (msg, O .H_pk (pubKeys j).2) = none ∨ msg ∉ msgs)
  /-- Valid ciphertext on an unpublished diversifier `d`. -/
  | unpublishedDivForge (d : T.Div) (msg : T.Msg) (pt : T.Plaintext)
      (hm : msg = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt = some pt)
      (hdiv : alg.extractDiv pt = d)
      (hreenc : alg.pkeEncrypt
        (O .H_FO (msg, O .H_pk (alg.derivePk s (rhoOf d)))) (alg.derivePk s (rhoOf d)) msg = q.ctX)
      (hunpub : ∀ j : Fin M, (pubKeys j).1 ≠ d)

/-- Search `js` for an index `j` with `(pubKeys j).1 = d`. -/
def findDivIndex? (pubKeys : Fin M → T.Div × T.Pk) (d : T.Div) :
    List (Fin M) → Option { j : Fin M // (pubKeys j).1 = d }
  | [] => none
  | j :: rest =>
    letI := T.decEqDiv
    if h : (pubKeys j).1 = d then some ⟨j, h⟩ else findDivIndex? pubKeys d rest

/-- Completeness of `findDivIndex?`. -/
theorem findDivIndex_none {pubKeys : Fin M → T.Div × T.Pk} {d : T.Div} {js : List (Fin M)}
    (h : findDivIndex? pubKeys d js = none) : ∀ j ∈ js, (pubKeys j).1 ≠ d := by
  let _ := T.decEqDiv
  induction js with
  | nil => intro _ hj; cases hj
  | cons _ rest ih =>
    intro j hj; simp only [findDivIndex?] at h; split_ifs at h with heq
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact heq
    · exact ih h j hj'

/-- **Computable QROM Closure-FO decryption-simulation reduction.** -/
def closureFoSimReduction (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T)
    (hne : decapU12With alg s rhoOf ivkC O q ≠
      simDecapU12FromDB alg toFoRand pubKeys ivkC O D_FO msgs q) :
    QromClosureFoBreak alg s rhoOf pubKeys ivkC O D_FO msgs q :=
  letI := T.decEqMsg; letI := T.decEqCt
  match hcand : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | some (j, mSim, ptSim) =>
    .ffpWitness ⟨j, mSim, by
      rcases (findDbCandidate_some hcand).2 with ⟨rBits, hd, hct, ha, hdiv⟩
      rw [hcons _ _ hd] at hct; intro hrec; apply hne
      have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hct]; exact hrec
      have hpk : alg.derivePk s (rhoOf (alg.extractDiv ptSim)) = (pubKeys j).2 := by
        rw [hdiv, ← hpub j]
      dsimp only [decapU12With, simDecapU12FromDB]
      rw [hcand, hm, ha]; dsimp only; rw [hpk, hct, ite_eq_left rfl]; rfl⟩
  | none =>
    let mReal := alg.pkeDecrypt s q.ctX
    let kReal := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (mReal, O .H_ct q.ctX))
    match haead : alg.aeadDecrypt kReal q.aeadCt with
    | none => False.elim (hne (by simp [decapU12With, simDecapU12FromDB, hcand, mReal, kReal, haead]))
    | some ptReal =>
      let dReal := alg.extractDiv ptReal; let pkReal := alg.derivePk s (rhoOf dReal)
      have hreenc : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk pkReal)) pkReal mReal = q.ctX := by
        by_contra hctne; apply hne
        simp [decapU12With, simDecapU12FromDB, hcand, mReal, kReal, haead, dReal, pkReal, Ne.symm hctne]
      match hdiv : findDivIndex? pubKeys dReal (List.finRange M) with
      | none => .unpublishedDivForge dReal mReal ptReal rfl haead rfl hreenc
          fun j => findDivIndex_none hdiv j (List.mem_finRange j)
      | some ⟨j, hj⟩ =>
        have hreenc' : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk (pubKeys j).2)) (pubKeys j).2 mReal =
            q.ctX := by simpa only [show (pubKeys j).2 = pkReal by rw [hpub j, hj]] using hreenc
        if hmem : mReal ∈ msgs then
          match hd : D_FO (mReal, O .H_pk (pubKeys j).2) with
          | none => .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inl hd)
          | some rBits => False.elim <| findDbCandidate_none hcand j mReal rBits ptReal hmem hd
              ((hcons _ _ hd).symm ▸ hreenc') haead hj.symm
        else .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inr hmem)

/-- **Why omitting `pkh_d` from `H_ss(m || cth)` stays QROM-IND-CCA secure.** -/
theorem closure_fo_hss_omits_pkh_binding (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hinjPk : Function.Injective (fun j : Fin M => (pubKeys j).2))
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T) (ctChallenge : T.Ct) (msgChallenge : T.Msg)
    (hctNe : q.ctX ≠ ctChallenge)
    (hctInj : ∀ ct₁ ct₂, O .H_ct ct₁ = O .H_ct ct₂ → ct₁ = ct₂)
    (hpkInj : ∀ pk₁ pk₂, O .H_pk pk₁ = O .H_pk pk₂ → pk₁ = pk₂)
    (hnoBreak : IsEmpty (QromClosureFoBreak alg s rhoOf pubKeys ivkC O D_FO msgs q)) :
    (∀ msg : T.Msg, (msg, O .H_ct q.ctX) ≠ (msgChallenge, O .H_ct ctChallenge)) ∧
      Function.Injective (fun j : Fin M => O .H_pk (pubKeys j).2) ∧
      decapU12With alg s rhoOf ivkC O q =
        simDecapU12FromDB alg toFoRand pubKeys ivkC O D_FO msgs q := by
  refine ⟨fun _ heq => hctNe (hctInj _ _ (congrArg Prod.snd heq)),
    fun _ _ heq => hinjPk (hpkInj _ _ heq), ?_⟩
  by_contra hne
  exact hnoBreak.false (closureFoSimReduction alg toFoRand pubKeys ivkC O D_FO s rhoOf hpub hcons msgs q hne)

end Sim

/-! ## Zhandry `H_ct` and `H_pk` collision bounds -/

/-- Zhandry `H_ct` collision bound from `CompressedOracle.qrom_collision_prob_le`. -/
theorem qrom_hct_collision_prob_le {T : XiphosTypes} {m qCt : ℕ} {Z : Type*}
    [Fintype T.Ct] [Fintype Z] (A_ct : QAlg T.Ct (BitVec m) Z qCt) :
    letI : DecidableEq T.Ct := T.decEqCt
    measProb dbCollisionProj (runCompAlg A_ct) ≤ qromCollBound qCt m := by
  let _ := T.decEqCt; exact qrom_collision_prob_le A_ct

/-- Zhandry `H_pk` collision bound from `CompressedOracle.qrom_collision_prob_le`. -/
theorem qrom_hpk_collision_prob_le {T : XiphosTypes} {m qPk : ℕ} {Z : Type*}
    [Fintype T.Pk] [Fintype Z] (A_pk : QAlg T.Pk (BitVec m) Z qPk) :
    letI : DecidableEq T.Pk := T.decEqPk
    measProb dbCollisionProj (runCompAlg A_pk) ≤ qromCollBound qPk m := by
  let _ := T.decEqPk; exact qrom_collision_prob_le A_pk

end Xiphos.QROM
