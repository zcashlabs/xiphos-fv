module

public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.MixedCompressed
public import Xiphos.QROM.LocalValidation
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.FailureReduction
public import Xiphos.QROM.UnpublishedAndIntegrity
public import Xiphos.Security.MLWR
public import Xiphos.Security.Game234
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero-Residual End-to-End Honest Live QROM Capstone

Chains the honest interactive QROM experiment (`HonestExperiment`) through partial decompression
(`MixedCompressed`), local validation (`LocalValidation`), `firstCandidate` extraction
(`CandidateExtraction`), linear `M-FFP-NG` failure reduction (`FailureReduction`), key-hash
collisions / unpublished diversifiers / guarded AEAD integrity (`UnpublishedAndIntegrity`),
two-oracle `O2H`, tight one-shot `M`-key MLWR (`MLWR`), and AEAD IND-CPA (`Game234`).

* **Game 0 → 1**: `honest_game01_hop_prob_le`.
* **Game 1 → 2** (*zero residual*): `live_hop12_zero_residual_prob_le` via `LiveHop12Witness`
  (carrying stage-boundary equalities, `hUnpubEq`, `ffpDom`, `HybridValid`, `StoppingSimLink`,
  and CDF tail certificates; no `LiveClosureFoResidual` or `CompressedClosureFoResidual`).
* **Game 2 → 3 → 4**: secret-free `liveOwCpaAdversary` (`live_hop23_ow_o2h_prob_le`), hidden
  `H_KDF` fiber decoupling, `live_hop34_mlwr_prob_le`, and `live_game4_aead_indCpa_prob_eq`.
* **Non-vacuity**: `honest_live_qrom_zero_rounds_eq`,
  `honest_live_qrom_perfect_correctness_zero`, `honest_live_qrom_honest_enc_accepts_one`, and
  `ffp_and_ow_secret_free_check`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Domain shorthands and elementary Jensen / `avgCtPkFo` helpers -/

/-- Shorthand for the 7-oracle table family over `xiphosQDom T`. -/  abbrev LiveTables (T : XiphosTypes) (m : ℕ) := MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
/-- Shorthand for the `H_KDF` domain. -/  abbrev LiveKdfDom (T : XiphosTypes) := T.ClassicalSS × T.Epk × T.SharedSecret
/-- Shorthand for an `H_KDF` oracle table. -/  abbrev LiveKdfTbl (T : XiphosTypes) (m : ℕ) := LiveKdfDom T → BitVec m

/-- Shorthand for an `H_KDF`-domain quantum algorithm with query budget `q`. -/
abbrev LiveKdfQAlg (T : XiphosTypes) (m q : ℕ) (Z : Type) [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype Z] :=
  @QAlg (LiveKdfDom T) (BitVec m) Z
    (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
      (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _ q

/-- Shorthand for a `T.Seed × T.Div → BitVec m` table (`H_div`). -/  abbrev LiveDivTbl (T : XiphosTypes) (m : ℕ) := T.Seed × T.Div → BitVec m
/-- Shorthand for a `T.Msg × T.CtHash → BitVec m` table (`H_ss`). -/  abbrev LiveSsTbl (T : XiphosTypes) (m : ℕ) := T.Msg × T.CtHash → BitVec m
/-- Shorthand for a `T.Seed × T.CtHash → BitVec m` table (`H_fb`). -/  abbrev LiveFbTbl (T : XiphosTypes) (m : ℕ) := T.Seed × T.CtHash → BitVec m
/-- Shorthand for a `T.Msg × T.PkHash → BitVec m` table (`H_FO`). -/  abbrev LiveFoTbl (T : XiphosTypes) (m : ℕ) := T.Msg × T.PkHash → BitVec m

/-- Shorthand for a `T.AeadKey`-averaged `dec` oracle probability difference term. -/
noncomputable abbrev liveHop12Bound {T : XiphosTypes} {M m qD γ : ℕ}
    {PubData SecData State_ffp : Type} [Fintype PubData] [Fintype SecData] [Fintype State_ffp]
    (cfg : HonestQromConfig T M m) (qRO : XiphosOracleId → ℕ) (pt : T.Plaintext)
    (intAdv : AeadIntCtxtAdversary T.AeadCt) (εFresh : ℝ)
    (ffpGm : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand)
    (ffpAdv : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD)
    (tailG : ℝ → ℝ) (tailT : ℝ) : ℝ :=
  ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
  unpubDivError M (qRO .H_div) (qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
  ((aeadIntCtxtAdvantage cfg.alg pt intAdv).toReal + (qD : ℝ) * εFresh +
    2 * (qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
  gammaSpreadError qD (qRO .H_FO) γ +
  (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv ffpGm ffpAdv +
    ((qD : ℝ) + 1) * (tailT + min 1 (8 * (qRO .H_FO : ℝ) ^ 2 * tailG tailT)))

/-- Cauchy–Schwarz Jensen inequality for `Real.sqrt` under a `PMF` on a finite type. -/
theorem jensen_sqrt_pmf_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    ∑ a : α, (μ a).toReal * Real.sqrt (f a) ≤ Real.sqrt (∑ a : α, (μ a).toReal * f a) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt (μ a).toReal) (fun a => Real.sqrt (μ a).toReal * Real.sqrt (f a))
  have hlhs : ∑ a : α, Real.sqrt (μ a).toReal * (Real.sqrt (μ a).toReal * Real.sqrt (f a)) =
      ∑ a : α, (μ a).toReal * Real.sqrt (f a) :=
    Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hr1 : ∑ a : α, Real.sqrt (μ a).toReal ^ 2 = 1 :=
    (Finset.sum_congr rfl fun a _ => Real.sq_sqrt ENNReal.toReal_nonneg).trans (pmf_sum_toReal_eq_one μ)
  have hr2 : ∑ a : α, (Real.sqrt (μ a).toReal * Real.sqrt (f a)) ^ 2 = ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_congr rfl fun a _ => by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hf a)]
  rw [hlhs, hr1, hr2, one_mul] at hcs
  exact (Real.le_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (hf a))).mpr hcs

/-- Expectation of a `[0, 1]`-valued function over `avgCtPkFo` lies in `[0, 1]`. -/
theorem avgCtPkFo_mem_Icc_cap {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → LiveFoTbl T m → ℝ)
    (hf : ∀ hCt hPk hFO, 0 ≤ f hCt hPk hFO ∧ f hCt hPk hFO ≤ 1) :
    0 ≤ avgCtPkFo f ∧ avgCtPkFo f ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (LiveFoTbl T m) : ℝ) := by positivity
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => (hf _ _ _).1) hpos.le,
    (div_le_one hpos).mpr ((Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => (hf _ _ _).2).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring))⟩

/-! ## Secret-free live decryption simulator and honest games 2, 2.5, 3, and 4 -/

section LiveSim

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- Assemble a 7-oracle `LiveTables` family from individual bit-vector tables. -/
def mkLiveTables (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) : LiveTables T m
  | .H_div => hDiv | .H_ct => hCt | .H_ss => hSs | .H_fb => hFb
  | .H_pk => hPk | .H_FO => hFO | .H_KDF => hKdf

/-- Secret-free live `O_Dec^{U12}` simulator over total `H_FO`, rejecting `q.ctX = ctStar`. -/
def liveSimOracleFull (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (msgEnum : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = ctStar then .botStage1
  else simDecapU12FromDB cfg.alg cfg.codec.toFoRandEquiv
    (fun j => (cfg.diversifiers j, pubKeys j)) cfg.ivkC
    (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
    (fun x => some (hFO x)) msgEnum q

/-- Uniformly sample `(hDiv, hSs, hFb, hKdf)` and feed them to `f`. -/
noncomputable abbrev liveBind4Tables {α : Type*}
    (f : LiveDivTbl T m → LiveSsTbl T m → LiveFbTbl T m → LiveKdfTbl T m → PMF α) : PMF α :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (LiveSsTbl T m)).bind fun hSs =>
    (uniform (LiveFbTbl T m)).bind fun hFb => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      f hDiv hSs hFb hKdf

omit [Fintype T.Ct] [Fintype T.Pk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- Commute an outer `PMF` bind past `liveBind4Tables`. -/
private theorem bind_liveBind4Tables_comm {α β : Type*} (μ : PMF α)
    (f : α → LiveDivTbl T m → LiveSsTbl T m → LiveFbTbl T m → LiveKdfTbl T m → PMF β) :
    liveBind4Tables (fun hDiv hSs hFb hKdf => μ.bind fun a => f a hDiv hSs hFb hKdf) =
      μ.bind fun a => liveBind4Tables (f a) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  unfold liveBind4Tables
  dsimp only
  conv_lhs => arg 2; ext hDiv; arg 2; ext hSs; arg 2; ext hFb; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext hDiv; arg 2; ext hSs; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext hDiv; rw [PMF.bind_comm]
  exact PMF.bind_comm _ _ _

/-- Bernoulli outcome PMF of `avgCtPkFo` interactive acceptance against `liveSimOracleFull`. -/
noncomputable abbrev liveSimBernoulli (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg)
    (pk : Fin M → T.Pk) (ctStar : T.Ct) (cEnc : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hKdf : LiveKdfTbl T m) : PMF Bool :=
  bernoulliPMF
    (avgCtPkFo fun hCt hPk hFO =>
      interactiveProb (A.toInteractiveQAlg ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cEnc, ctStar⟩⟩)
        (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
        (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum))
    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).1
    (avgCtPkFo_mem_Icc_cap _ fun _ _ _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩).2

/-- Shared sampling of `(k*, hDiv, hSs, hFb, hKdf)` followed by `liveSimBernoulli`. -/
noncomputable abbrev liveSampleRun (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (pk : Fin M → T.Pk) (ctStar : T.Ct) : PMF Bool :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (uniform T.AeadKey).bind fun kStar =>
    liveBind4Tables fun hDiv hSs hFb hKdf =>
      liveSimBernoulli cfg A msgEnum pk ctStar
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) hDiv hSs hFb hKdf

/-- Born-rule measurement probability against a fixed table family and `liveSimOracleFull`. -/
noncomputable def liveSimMeasProb (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (msgEnum : List T.Msg) : ℝ :=
  interactiveProb (A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩)
    (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf)
    (fun _ => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum)

/-- **Honest Game 2:** secret-free `liveSimOracleFull` with `(r*, ss*, k*)` programmed. -/
noncomputable def probHonestGame2 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp => avgCtPkFo fun hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b)) (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt (smp.programHSs cfg hCt) smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)

/-- **Honest Game 2.5:** `(r*, ss*)` decoupled; `k*` still programmed at its challenge point. -/
noncomputable def probHonestGame25 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp => avgCtPkFo fun hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b)) (smp.honestGame25Tables cfg hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO (smp.programHKdf cfg) msgEnum)

/-- **Honest Game 3:** all challenge points `(r*, ss*, k*)` decoupled from all seven oracles. -/
noncomputable def probHonestGame3 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp => avgCtPkFo fun hCt hPk hFO =>
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b)) (smp.honestGame3Tables hCt hPk hFO)
      (fun _ => liveSimOracleFull cfg (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
        smp.hDiv hCt smp.hSs smp.hFb hPk hFO smp.hKdf msgEnum)

section MlwrGames

variable {Secret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag]

/-- **Honest Game 3' probability** over `mlwrRealDist` and `liveSampleRun`. -/
noncomputable def probHonestGame3Mlwr (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  (((mlwrRealDist pke.keyCfg M).bind fun inst => (uniform T.Msg).bind fun mStar =>
    pke.encSecretDist.bind fun rStar =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar))) true).toReal

/-- **Honest Game 4 probability** over uniform MLWR keys, uniform `ct*`, and `liveSampleRun`. -/
noncomputable def probHonestGame4Mlwr (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct) (b : Bool) : ℝ :=
  (((mlwrUniformDist Matrix Sample M).bind fun inst => (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (u, v))) true).toReal

end MlwrGames
end LiveSim

/-! ## Section 1: Secret-free `MFfpNgAdv` builder and Hop 1 → 2 -/

/-- Pure secret-free simulation loop running rounds `0..n-1` with `(init, preStep, R_S)`. -/
def secretFreeSimLoop {ι : Type*} [Fintype ι] {qD : ℕ}
    (init : QState ι) (preStep R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι)) :
    (n : ℕ) → n ≤ qD → QState ι
  | 0, _ => init
  | n + 1, hn => R_S ⟨n, hn⟩ (preStep ⟨n, hn⟩ (secretFreeSimLoop init preStep R_S n (Nat.le_of_succ_le hn)))

/-- Norm bound for `secretFreeSimLoop` under contractions and `‖init‖ ≤ 1`. -/
theorem norm_secretFreeSimLoop_le {ι : Type*} [Fintype ι] {qD : ℕ}
    (init : QState ι) (hinit : ‖init‖ ≤ 1)
    (preStep R_S : Fin qD → (QState ι →ₗ[ℂ] QState ι))
    (hpre : ∀ i, IsContraction (preStep i)) (hRS : ∀ i, IsContraction (R_S i)) :
    ∀ (n : ℕ) (hn : n ≤ qD), ‖secretFreeSimLoop init preStep R_S n hn‖ ≤ 1
  | 0, _ => hinit
  | n + 1, hn => (hRS ⟨n, hn⟩ _).trans ((hpre ⟨n, hn⟩ _).trans
      (norm_secretFreeSimLoop_le init hinit preStep R_S hpre hRS n (Nat.le_of_succ_le hn)))

/-- **Explicit secret-free `M-FFP-NG` adversary constructor** (omits `SecData` syntactically). -/
def mkSecretFreeMFfpNgAdv {PubData KeyIdx Msg Rand State : Type*} [Fintype State] {qD : ℕ}
    (init : PubData → QState State) (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State) (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
    (readCand : State → Option (FfpCandidate KeyIdx Msg Rand)) :
    MFfpNgAdv PubData KeyIdx Msg Rand State qD where
  run pub i :=
    if h : i.val < qD then
      preStep pub ⟨i.val, h⟩ (secretFreeSimLoop (init pub) (preStep pub) (R_S pub) i.val (Nat.le_of_lt h))
    else lastState pub
  run_norm_le pub i := by
    by_cases h : i.val < qD
    · simp only [h, ↓reduceDIte]
      exact (preStep_contr pub ⟨i.val, h⟩ _).trans
        (norm_secretFreeSimLoop_le (init pub) (init_norm pub) (preStep pub) (R_S pub)
          (preStep_contr pub) (R_S_contr pub) i.val (Nat.le_of_lt h))
    · simp only [h, ↓reduceDIte]; exact lastState_norm pub
  readCandidate := readCand

/-- **Hop 1 sub-step: derived published-key hash collision birthday bound** (`≤ M(M-1)/2^m`). -/
theorem live_hop1_pubKeyHash_coll_prob_le {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Pk] (cfg : HonestQromConfig T M m) (s : T.SecretVec)
    (f g : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ)
    (hf : ∀ rhoOf hPk, 0 ≤ f rhoOf hPk ∧ f rhoOf hPk ≤ 1)
    (hg : ∀ rhoOf hPk, 0 ≤ g rhoOf hPk ∧ g rhoOf hPk ≤ 1)
    (hagree : ∀ rhoOf hPk,
      Function.Injective (fun j : Fin M =>
        cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))) →
      f rhoOf hPk = g rhoOf hPk) :
    letI : Fintype T.Seed := T.fintypeSeed
    |(∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, f rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) -
      (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, g rhoOf hPk) /
        ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))| ≤
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : DecidableEq T.PkHash := T.decEqPkHash
  have hrew (h : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ) :=
    show (∑ rhoOf, ∑ hPk, h rhoOf hPk) / ((Fintype.card (T.Div → T.Seed) : ℝ) *
        (Fintype.card (T.Pk → BitVec m) : ℝ)) =
      (∑ p : (T.Div → T.Seed) × (T.Pk → BitVec m), h p.1 p.2) /
        (Fintype.card ((T.Div → T.Seed) × (T.Pk → BitVec m)) : ℝ) by
      rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [hrew f, hrew g]
  have hcoll := pubKeyHash_collision_derived_prob_le cfg.alg s cfg.diversifiers
    cfg.diversifiers_injective cfg.codec.toPkHashEquiv cfg.codec.toPkHash_isRegular
  rw [HonestOracleCodec.card_seed_eq cfg.codec, HonestOracleCodec.card_pkHash_eq cfg.codec,
    Nat.cast_pow, Nat.cast_ofNat] at hcoll
  exact (avg_agree_outside_diff_le
    (fun p : (T.Div → T.Seed) × (T.Pk → BitVec m) => f p.1 p.2)
    (fun p : (T.Div → T.Seed) × (T.Pk → BitVec m) => g p.1 p.2)
    (fun p : (T.Div → T.Seed) × (T.Pk → BitVec m) => ∃ i j : Fin M, i ≠ j ∧
      cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers i)))) =
      cfg.codec.toPkHashEquiv (p.2 (cfg.alg.derivePk s (p.1 (cfg.diversifiers j)))))
    (fun p => hf p.1 p.2) (fun p => hg p.1 p.2) fun p hnb =>
      hagree p.1 p.2 fun i j hij => by by_contra hne; exact hnb ⟨i, j, hne, hij⟩).trans
    (hcoll.trans_eq (by ring))

/-- **Hop 1 sub-step: `firstCandidate` extraction + local validation spread bound.** -/
theorem live_hop1_extract_hybrid_prob_le {X Z α : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype α] [DecidableEq α] {m qD qFO γ : ℕ}
    {specs : Fin qD → RoundSpec X Z α m qD} {finalSteps : List (SuffixStep X Z α m qD)}
    {M : CandState X Z α m qD →ₗ[ℂ] CandState X Z α m qD}
    (hv : HybridValid specs finalSteps M ((2 : ℝ) ^ γ)⁻¹)
    (hqFO : ∀ k : Fin qD, suffixFOSince specs finalSteps k.val ≤ qFO)
    {init : CandState X Z α m qD} (hinit : ‖init‖ ≤ 1) :
    |measProb M (hybridDiag specs finalSteps 0 init) -
      measProb M (hybridRecord specs finalSteps qD init)| ≤ gammaSpreadError qD qFO γ :=
  (abs_measProb_extract_hybrid_spread_le hv hqFO hinit).trans (extract_bound_le_gammaSpreadError qD qFO γ)

section Hop12

variable {T : XiphosTypes} {M m qD γ : ℕ}
  {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
  [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]

/-- Zero-residual structural witness tying `probHonestGame1` to `probHonestGame2`. -/
structure LiveHop12Witness (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) where
  /-- Collision-free intermediate probability. -/  probNoColl : ℝ
  /-- Unpublished-free intermediate probability. -/  probNoUnpub : ℝ
  /-- Challenge-guarded intermediate probability. -/  probGuarded : ℝ
  /-- Extracted + locally-validated probability. -/  probExtracted : ℝ
  /-- Secret-vector sample for collision-free truncation. -/  collSecret : T.SecretVec
  /-- Un-truncated `(rhoOf, hPk)` function matching `probHonestGame1`. -/  collFnReal : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ
  /-- Truncated `(rhoOf, hPk)` function matching `probNoColl`. -/  collFnNoColl : (T.Div → T.Seed) → (T.Pk → BitVec m) → ℝ
  /-- `collFnReal ∈ [0, 1]`. -/  collFnReal_mem : ∀ rhoOf hPk, 0 ≤ collFnReal rhoOf hPk ∧ collFnReal rhoOf hPk ≤ 1
  /-- `collFnNoColl ∈ [0, 1]`. -/  collFnNoColl_mem : ∀ rhoOf hPk, 0 ≤ collFnNoColl rhoOf hPk ∧ collFnNoColl rhoOf hPk ≤ 1
  /-- Agreement of `collFnReal` and `collFnNoColl` on injective `pubPkh`. -/
  collFn_agree : ∀ rhoOf hPk, Function.Injective (fun j : Fin M =>
    cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk collSecret (rhoOf (cfg.diversifiers j))))) →
    collFnReal rhoOf hPk = collFnNoColl rhoOf hPk
  /-- `probHonestGame1` equals the `(rhoOf, hPk)` average of `collFnReal`. -/
  hCollStart : letI : Fintype T.Seed := T.fintypeSeed; probHonestGame1 cfg A b =
    (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, collFnReal rhoOf hPk) /
      ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  /-- `probNoColl` equals the `(rhoOf, hPk)` average of `collFnNoColl`. -/
  hCollEnd : letI : Fintype T.Seed := T.fintypeSeed; probNoColl =
    (∑ rhoOf : T.Div → T.Seed, ∑ hPk : T.Pk → BitVec m, collFnNoColl rhoOf hPk) /
      ((Fintype.card (T.Div → T.Seed) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  /-- `H_div` hidden-prefix sub-probability. -/  pDiv : ℝ
  /-- `H_pk` hidden-seed-fiber sub-probability. -/  pPkFiber : ℝ
  /-- `rhoOf` cross-collision sub-probability. -/  pRhoColl : ℝ
  /-- `H_pk` cross-collision sub-probability. -/  pPkhColl : ℝ
  /-- Re-encryption spread sub-probability. -/  pSpread : ℝ
  /-- Inequality witness bounding `|probNoColl - probNoUnpub|`. -/  hUnpubEq : |probNoColl - probNoUnpub| ≤ pDiv + pPkFiber + pRhoColl + pPkhColl + pSpread
  /-- `H_div` hidden-prefix bound. -/  hUnpubDiv : pDiv ≤ 2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ)
  /-- `H_pk` hidden-seed-fiber bound. -/  hUnpubPkFiber : pPkFiber ≤ 2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ)
  /-- Cross-collision bound. -/  hUnpubColl : pRhoColl + pPkhColl ≤ (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ)
  /-- Re-encryption spread bound. -/  hUnpubSpread : pSpread ≤ (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹
  /-- Public keys for `qromIntCtxtAdversary`. -/  intPubKeys : Fin M → T.Pk
  /-- Challenge KEM ciphertext for `qromIntCtxtAdversary`. -/  intCtStar : T.Ct
  /-- Oracle table for `qromIntCtxtAdversary`. -/  intTbl : LiveTables T m
  /-- `kStar`-free `otherDecap` oracle for `qromIntCtxtAdversary`. -/  intOtherDecap : DecapQuery T → U12Outcome T.Note
  /-- Real decryption oracle family for the same-`epk` guard step. -/  intRealDecap : T.AeadKey → DecapQuery T → U12Outcome T.Note
  /-- Agreement outside valid same-`epk` forgeries. -/
  hSameAgree : ∀ (kStar : T.AeadKey) (q : DecapQuery T),
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), intCtStar⟩
    ¬ (isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome) →
    intRealDecap kStar q = guardSameEpkOracle qStar intOtherDecap q
  /-- Intermediate probability after the same-`epk` guard step. -/  probSameGuard : ℝ
  /-- Intermediate probability after decoupling the hidden `ss*` fiber of `H_KDF`. -/  probKdfGuard : ℝ
  /-- `probNoUnpub` equals the uniform-`k*` average of `intRealDecap`. -/
  hSameStart : letI : Fintype T.AeadKey := T.fintypeAeadKey; probNoUnpub = (∑ kStar : T.AeadKey,
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), intCtStar⟩
    interactiveProb (A.toInteractiveQAlg ⟨cfg.diversifiers, intPubKeys, cfg.ivkC, qStar⟩)
      intTbl (fun _ => intRealDecap kStar)) / (Fintype.card T.AeadKey : ℝ)
  /-- `probSameGuard` equals the uniform-`k*` average of `guardSameEpkOracle`. -/
  hSameEnd : letI : Fintype T.AeadKey := T.fintypeAeadKey; probSameGuard = (∑ kStar : T.AeadKey,
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), intCtStar⟩
    interactiveProb (A.toInteractiveQAlg ⟨cfg.diversifiers, intPubKeys, cfg.ivkC, qStar⟩)
      intTbl (fun _ => guardSameEpkOracle qStar intOtherDecap)) / (Fintype.card T.AeadKey : ℝ)
  /-- Quantum algorithm witnessing the `H_KDF` hidden-`ss*`-fiber step. -/  kdfAlg : LiveKdfQAlg T m (A.qRO .H_KDF) Z_int
  /-- `H_KDF` oracle family programmed on the `ss*` fiber. -/  kdfG : T.SharedSecret → LiveKdfTbl T m
  /-- Base `H_KDF` oracle table. -/  kdfH : LiveKdfTbl T m
  /-- Agreement off the hidden `ss*` fiber. -/  kdfAgree : ∀ ss t, t.2.2 ≠ ss → kdfG ss t = kdfH t
  /-- Measurement projector for `kdfAlg`. -/  kdfProj : QState (LiveKdfDom T × BitVec m × Z_int) →ₗ[ℂ] QState (LiveKdfDom T × BitVec m × Z_int)
  /-- Projector proof for `kdfProj`. -/  kdfProj_isProj : letI : Fintype T.SharedSecret := T.fintypeSharedSecret; IsProj kdfProj
  /-- `probSameGuard` equals the hidden-`ss*` mixture. -/
  hKdfStart : letI : Fintype T.SharedSecret := T.fintypeSharedSecret; probSameGuard =
    (∑ ss : T.SharedSecret, measProb kdfProj (runQAlgBitVec kdfAlg (kdfG ss))) /
      (Fintype.card T.SharedSecret : ℝ)
  /-- `probKdfGuard` equals the unprogrammed `kdfH` run. -/  hKdfEnd : probKdfGuard = measProb kdfProj (runQAlgBitVec kdfAlg kdfH)
  /-- Fresh-key AEAD acceptance bound `ε_fresh`. -/  εFresh : ℝ
  /-- `εFresh` dominates `aeadFreshAcceptProb cfg.alg c`. -/  hFresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh
  /-- Sample for the different-`epk` guard step. -/  diffSample : HonestSample T m
  /-- Public view for the different-`epk` guard step. -/  diffView : PublicView T M
  /-- `diffView.challenge.epk = cfg.epkStar`. -/  diffHepk : diffView.challenge.epk = cfg.epkStar
  /-- Oracle table for the different-`epk` guard step. -/  diffTbl : LiveTables T m
  /-- Guarded fallback oracle for the different-`epk` guard step. -/  diffOtherDecap : DecapQuery T → U12Outcome T.Note
  /-- Real decryption oracle family for the different-`epk` guard step. -/  diffRealDecap : LiveKdfTbl T m → DecapQuery T → U12Outcome T.Note
  /-- Agreement outside valid different-`epk` forgeries. -/
  hDiffAgree : ∀ (hKdf : LiveKdfTbl T m) (q : DecapQuery T),
    ¬ (isDiffEpkForgery diffView.challenge q ∧ (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        ({ diffSample with hKdf := hKdf }.programHKdf cfg
          (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, diffSample.ssStar cfg))) q.aeadCt).isSome) →
    diffRealDecap hKdf q = guardDiffEpkOracle diffView.challenge diffOtherDecap q
  /-- `probKdfGuard` equals the uniform-`hKdf` average of `diffRealDecap`. -/
  hDiffStart : probKdfGuard =
    (∑ hKdf : LiveKdfTbl T m, interactiveProb (A.toInteractiveQAlg diffView) diffTbl
      (fun _ => diffRealDecap hKdf)) / (Fintype.card (LiveKdfTbl T m) : ℝ)
  /-- `probGuarded` equals `guardDiffEpkOracle`. -/
  hDiffEnd : probGuarded = interactiveProb (A.toInteractiveQAlg diffView) diffTbl
    (fun _ => guardDiffEpkOracle diffView.challenge diffOtherDecap)
  /-- Round specs for `CandidateExtraction`'s hybrid. -/  extSpecs : Fin qD → RoundSpec X_ext Z_ext α_ext m qD
  /-- Suffix steps for `CandidateExtraction`'s hybrid. -/  extFinalSteps : List (SuffixStep X_ext Z_ext α_ext m qD)
  /-- Measurement projector for `CandidateExtraction`'s hybrid. -/  extProj : CandState X_ext Z_ext α_ext m qD →ₗ[ℂ] CandState X_ext Z_ext α_ext m qD
  /-- Initial state for `CandidateExtraction`'s hybrid. -/  extInit : CandState X_ext Z_ext α_ext m qD
  /-- `‖extInit‖ ≤ 1`. -/  extInit_norm : ‖extInit‖ ≤ 1
  /-- Validity certificate for `CandidateExtraction`'s hybrid. -/  extValid : HybridValid extSpecs extFinalSteps extProj ((2 : ℝ) ^ γ)⁻¹
  /-- Query-count bound for `CandidateExtraction`'s hybrid. -/  extQFO : ∀ k : Fin qD, suffixFOSince extSpecs extFinalSteps k.val ≤ A.qRO .H_FO
  /-- `probGuarded = measProb extProj (hybridDiag ... 0 extInit)`. -/  hExtStart : probGuarded = measProb extProj (hybridDiag extSpecs extFinalSteps 0 extInit)
  /-- `probExtracted = measProb extProj (hybridRecord ... qD extInit)`. -/  hExtEnd : probExtracted = measProb extProj (hybridRecord extSpecs extFinalSteps qD extInit)
  /-- `RecordedHybridChain` for the linear `M-FFP-NG` failure reduction. -/  ffpChain : RecordedHybridChain State_ffp qD
  /-- `M-FFP-NG` game. -/  ffpGame : MFfpNgGame PubData SecData (Fin M) T.Msg T.FoRand
  /-- Secret-free initial state map. -/  ffpInit : PubData → QState State_ffp
  /-- Norm bound on `ffpInit`. -/  ffpInit_norm : ∀ pub, ‖ffpInit pub‖ ≤ 1
  /-- Secret-free pre-round step map. -/  ffpPreStep : PubData → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpPreStep`. -/  ffpPreStep_contr : ∀ pub i, IsContraction (ffpPreStep pub i)
  /-- Secret-free simulator round operator map. -/  ffpRS : PubData → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpRS`. -/  ffpRS_contr : ∀ pub i, IsContraction (ffpRS pub i)
  /-- Secret-free terminal state map. -/  ffpLastState : PubData → QState State_ffp
  /-- Norm bound on `ffpLastState`. -/  ffpLastState_norm : ∀ pub, ‖ffpLastState pub‖ ≤ 1
  /-- Candidate readout function. -/  ffpReadCand : State_ffp → Option (FfpCandidate (Fin M) T.Msg T.FoRand)
  /-- Honest challenge failure probability `δ_*`. -/  δStar : ℝ
  /-- `0 ≤ δStar`. -/  hδStar : 0 ≤ δStar
  /-- `StoppingSimLink` connecting `mkSecretFreeMFfpNgAdv` to `ffpChain`. -/
  ffpLink : StoppingSimLink ffpGame (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep
    ffpPreStep_contr ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand)
    ffpChain.roundFailProb δStar
  /-- Key-independent compressed-oracle relation family. -/  ffpRel : PubData × SecData → X_ext → BitVec m → Prop
  /-- Decidability of `ffpRel`. -/  ffpRelDec : ∀ ps, DecidableRel (ffpRel ps)
  /-- Interleaved compressed-oracle schedules. -/  ffpSteps : Fin (qD + 1) → ∀ (ps : PubData × SecData), letI := ffpRelDec ps; List (InterleavedStep X_ext Z_ext m (ffpRel ps))
  /-- Query-count bound on `ffpSteps`. -/  ffpStepsQ : ∀ i ps, letI := ffpRelDec ps; interleavedQueryCount (ffpSteps i ps) ≤ A.qRO .H_FO
  /-- Initial compressed-oracle states. -/  ffpRelInit : Fin (qD + 1) → QState (X_ext × BitVec m × Z_ext × DB X_ext m)
  /-- Initial states vanish on `dbRelProj`. -/  ffpRelInit_zero : ∀ i ps, letI := ffpRelDec ps; dbRelProj (ffpRel ps) (ffpRelInit i) = 0
  /-- Norm bound on `ffpRelInit`. -/  ffpRelInit_norm : ∀ i, ‖ffpRelInit i‖ ≤ 1
  /-- Domination witnessing `M-FFP-NG` under `indDist` via `runInterleaved`. -/
  ffpDom : ∀ i ps, letI := ffpRelDec ps
    measProb (mFfpNgCheckProj ffpGame ffpReadCand ps.1 ps.2)
      ((mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr ffpRS ffpRS_contr
        ffpLastState ffpLastState_norm ffpReadCand).run ps.1 i) ≤
      measProb (dbRelProj (ffpRel ps)) (runInterleaved (ffpSteps i ps) (ffpRelInit i))
  /-- Tail density bound function `G`. -/  ffpTailG : ℝ → ℝ
  /-- Tail threshold `t`. -/  ffpTailT : ℝ
  /-- `0 ≤ ffpTailG ffpTailT`. -/  hffpTailG : 0 ≤ ffpTailG ffpTailT
  /-- Key-independent CDF tail inequality. -/  hffpTail : letI : ∀ ps, DecidableRel (ffpRel ps) := ffpRelDec; ffpGame.indDist.prob (fun ps => ffpTailG ffpTailT < maxRelDensity (ffpRel ps)) ≤ ffpTailT
  /-- `probExtracted = ffpChain.hybridProb 0`. -/  hFfpStart : probExtracted = ffpChain.hybridProb 0
  /-- `probHonestGame2 = ffpChain.hybridProb (Fin.last qD)`. -/  hFfpEnd : probHonestGame2 cfg A msgEnum b = ffpChain.hybridProb (Fin.last qD)

/-- Explicit secret-free `MFfpNgAdv` extracted from `LiveHop12Witness`. -/
def LiveHop12Witness.ffpAdv {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) : MFfpNgAdv PubData (Fin M) T.Msg T.FoRand State_ffp qD :=
  mkSecretFreeMFfpNgAdv W12.ffpInit W12.ffpInit_norm W12.ffpPreStep W12.ffpPreStep_contr
    W12.ffpRS W12.ffpRS_contr W12.ffpLastState W12.ffpLastState_norm W12.ffpReadCand

/-- Explicit secret-free and `kStar`-free `AeadIntCtxtAdversary` extracted from `LiveHop12Witness`. -/
noncomputable def LiveHop12Witness.intCtxtAdv {cfg : HonestQromConfig T M m}
    {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) : AeadIntCtxtAdversary T.AeadCt :=
  qromIntCtxtAdversary cfg W12.intPubKeys W12.intCtStar W12.intTbl W12.intOtherDecap A

/-- **Zero-residual Hop 1 → 2 theorem.** -/
theorem live_hop12_zero_residual_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (W12 : LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg A msgEnum b) :
    |probHonestGame1 cfg A b - probHonestGame2 cfg A msgEnum b| ≤
      liveHop12Bound (γ := γ) cfg A.qRO (cfg.challengePt b) W12.intCtxtAdv W12.εFresh
        W12.ffpGame W12.ffpAdv W12.ffpTailG W12.ffpTailT := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let _ : ∀ ps, DecidableRel (W12.ffpRel ps) := W12.ffpRelDec
  have hColl : |probHonestGame1 cfg A b - W12.probNoColl| ≤ ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
    rw [W12.hCollStart, W12.hCollEnd]
    exact live_hop1_pubKeyHash_coll_prob_le cfg W12.collSecret W12.collFnReal W12.collFnNoColl
      W12.collFnReal_mem W12.collFnNoColl_mem W12.collFn_agree
  have hUnpub := W12.hUnpubEq.trans (unpub_div_total_prob_le (N_seed := 2 ^ m) (N_h := 2 ^ m)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubDiv)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubPkFiber)
    (by simpa [Nat.cast_pow, Nat.cast_ofNat] using W12.hUnpubColl) W12.hUnpubSpread)
  have hSame : |W12.probNoUnpub - W12.probSameGuard| ≤ (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) W12.intCtxtAdv).toReal :=
    W12.hSameStart ▸ W12.hSameEnd ▸ same_epk_guard_prob_le cfg W12.intPubKeys W12.intCtStar W12.intTbl W12.intOtherDecap W12.intRealDecap A b W12.hSameAgree
  have hKdf : |W12.probSameGuard - W12.probKdfGuard| ≤ 2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) :=
    W12.hKdfStart ▸ W12.hKdfEnd ▸ kdf_hidden_fiber_prob_le W12.kdfAlg W12.kdfG W12.kdfH W12.kdfProj_isProj W12.kdfAgree
  have hDiff : |W12.probKdfGuard - W12.probGuarded| ≤ (qD : ℝ) * W12.εFresh :=
    W12.hDiffStart ▸ W12.hDiffEnd ▸ diff_epk_guard_prob_le cfg W12.diffSample W12.diffView W12.diffTbl W12.diffOtherDecap W12.diffRealDecap A W12.εFresh W12.hFresh W12.hDiffAgree W12.diffHepk
  have hGuard := challenge_guard_prob_le cfg.alg (cfg.challengePt b) W12.intCtxtAdv W12.εFresh hSame hKdf hDiff
  rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat] at hGuard
  have hExt : |W12.probGuarded - W12.probExtracted| ≤ gammaSpreadError qD (A.qRO .H_FO) γ :=
    W12.hExtStart ▸ W12.hExtEnd ▸ live_hop1_extract_hybrid_prob_le W12.extValid W12.extQFO W12.extInit_norm
  have hFfp : |W12.probExtracted - probHonestGame2 cfg A msgEnum b| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv W12.ffpGame W12.ffpAdv +
        ((qD : ℝ) + 1) * (W12.ffpTailT + min 1 (8 * (A.qRO .H_FO : ℝ) ^ 2 * W12.ffpTailG W12.ffpTailT)) :=
    W12.hFfpStart ▸ W12.hFfpEnd ▸ recorded_hybrid_le_mFfpNg_tail W12.ffpChain W12.ffpGame W12.ffpAdv W12.hδStar W12.ffpLink
      W12.ffpRel W12.ffpSteps (A.qRO .H_FO) W12.ffpStepsQ W12.ffpRelInit W12.ffpRelInit_zero
      W12.ffpRelInit_norm (fun i ps => W12.ffpDom i ps) W12.ffpTailG W12.ffpTailT W12.hffpTailG W12.hffpTail
  unfold liveHop12Bound
  linarith [abs_sub_le (probHonestGame1 cfg A b) W12.probNoColl W12.probNoUnpub,
    abs_sub_le (probHonestGame1 cfg A b) W12.probNoUnpub W12.probGuarded,
    abs_sub_le (probHonestGame1 cfg A b) W12.probGuarded W12.probExtracted,
    abs_sub_le (probHonestGame1 cfg A b) W12.probExtracted (probHonestGame2 cfg A msgEnum b)]

end Hop12

/-! ## Section 2: Hop 2 → 3 — Secret-free `MKeyOwCpaAdversary` and `H_KDF` decoupling -/

/-- Structural bridge connecting `HonestQromConfig` to an `MKeyPkeScheme`. -/
structure HonestMlwrBridge {T : XiphosTypes} {M m : ℕ}
    {Secret Matrix Sample CtU CtMask CtTag : Type} (cfg : HonestQromConfig T M m) where
  /-- Underlying `M`-key MLWR PKE scheme. -/  pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg
  /-- Bijection between `T.Seed` and MLWR matrices. -/  toMatrixEquiv : T.Seed ≃ Matrix
  /-- Public-key encoder. -/  encodePk : Matrix → Sample → T.Pk
  /-- Ciphertext encoder. -/  encodeCt : CtU × CtTag → T.Ct
  /-- Bijection between `T.SecretVec` and MLWR secrets. -/  secretEquiv : T.SecretVec ≃ Secret
  /-- Secret distribution matches `cfg.secretDist`. -/  secretDist_eq : pke.keyCfg.secretDist = cfg.secretDist.map secretEquiv
  /-- Ephemeral seed distribution is uniform over `T.FoRand`. -/
  encSecretDist_eq :
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    pke.encSecretDist = uniform T.FoRand
  /-- Public-key derivation matches `cfg.alg.derivePk`. -/
  derivePk_eq_encodePk : ∀ (s : T.SecretVec) (rho : T.Seed), cfg.alg.derivePk s rho =
    encodePk (toMatrixEquiv rho) (pke.keyCfg.roundProd (toMatrixEquiv rho) (secretEquiv s))
  /-- PKE encryption matches `cfg.alg.pkeEncrypt`. -/
  encrypt_eq_pkeEncrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (msg : T.Msg),
    cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg =
      encodeCt (pke.encrypt (toMatrixEquiv rho) (pke.keyCfg.roundProd (toMatrixEquiv rho) (secretEquiv s)) r msg)

/-- Query-measurement `PMF` returning `Sum.elim Prod.fst Prod.fst x` from query `k`. -/
noncomputable def measureMsgAtQueryPMF {T : XiphosTypes} {Z : Type*} [Fintype Z] {m q : ℕ}
    [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.CtHash]
    (A : QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m) Z q)
    (H : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) → BitVec m) (k : Fin q) : PMF T.Msg := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  refine ⟨fun msg => ENNReal.ofReal
    (‖queryProj {x | Sum.elim Prod.fst Prod.fst x = msg}
      (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2), ?_⟩
  have hsum : ∑ msg : T.Msg, ENNReal.ofReal (‖queryProj {x | Sum.elim Prod.fst Prod.fst x = msg}
      (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
      sum_norm_sq_queryProj_fiber (fun x : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) =>
        Sum.elim Prod.fst Prod.fst x),
      norm_stateBeforeQueryBitVec A H k.castSucc, one_pow, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

/-- `measureMsgAtQueryPMF` hits `mStar` with probability `‖queryProj {fst = m*} ψ_k‖ ^ 2`. -/
theorem measureMsgAtQueryPMF_eq_toReal {T : XiphosTypes} {Z : Type*} [Fintype Z] {m q : ℕ}
    [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.CtHash]
    (A : QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m) Z q)
    (H : (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash) → BitVec m) (k : Fin q) (mStar : T.Msg) :
    letI : DecidableEq T.Msg := T.decEqMsg
    ((measureMsgAtQueryPMF A H k).map (fun m' => decide (mStar = m')) true).toReal =
      ‖queryProj {x | Sum.elim Prod.fst Prod.fst x = mStar}
        (stateBeforeQueryBitVec A H k.castSucc)‖ ^ 2 := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  rw [PMF.map_apply, tsum_eq_single mStar]
  · simp only [decide_true, ↓reduceIte, measureMsgAtQueryPMF]; exact ENNReal.toReal_ofReal (sq_nonneg _)
  · intro m' hm'; simp [hm'.symm]

section Hop234

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  {Secret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag]

/-- Sample tuple type for the Hop 2 → 3 two-oracle `O2H` expectation. -/
abbrev LiveOwSample (T : XiphosTypes) (Matrix Sample : Type) (M m : ℕ) :=
  MLWRInstance Matrix Sample M × T.Msg × T.FoRand × BitVec m ×
    LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
    (T.Pk → BitVec m) × LiveFoTbl T m × LiveKdfTbl T m

/-- Uniformly sample all 7 oracle tables and pass them to `f`. -/
noncomputable abbrev liveBind7Tables {α : Type*}
    (f : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
      (T.Pk → BitVec m) → LiveFoTbl T m → LiveKdfTbl T m → PMF α) : PMF α :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  (uniform (LiveDivTbl T m)).bind fun hDiv => (uniform (T.Ct → BitVec m)).bind fun hCt =>
    (uniform (LiveSsTbl T m)).bind fun hSs => (uniform (LiveFbTbl T m)).bind fun hFb =>
      (uniform (T.Pk → BitVec m)).bind fun hPk => (uniform (LiveFoTbl T m)).bind fun hFO =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf => f hDiv hCt hSs hFb hPk hFO hKdf

/-- Joint sampling distribution over `LiveOwSample` for Hop 2 → 3. -/
noncomputable abbrev liveOwDist (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample)
      (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg) :
    PMF (LiveOwSample T Matrix Sample M m) :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  (mlwrRealDist br.pke.keyCfg M).bind fun inst => (uniform T.Msg).bind fun mStar =>
    br.pke.encSecretDist.bind fun rStar => (uniform (BitVec m)).bind fun kStarBits =>
      liveBind7Tables fun hDiv hCt hSs hFb hPk hFO hKdf =>
        PMF.pure (inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)

/-- Project `A` to the `(H_FO, H_ss)` oracle pair at a sampled `LiveOwSample`. -/
noncomputable abbrev liveOwProj (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag) (kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hKdf : LiveKdfTbl T m) :
    QAlg ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) (BitVec m)
      (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (A.qRO .H_FO + A.qRO .H_ss) :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  let pk := fun j => encodePk (inst.1 j) (inst.2 j); let ctStar := encodeCt ctRaw
  let pv : PublicView T M := ⟨cfg.diversifiers, pk, cfg.ivkC,
    ⟨cfg.epkStar, cfg.alg.aeadEncrypt (cfg.codec.toAeadKeyEquiv kStarBits) (cfg.challengePt b), ctStar⟩⟩
  projectToTwoOracles (A.toInteractiveQAlg pv) (by decide : (XiphosOracleId.H_FO : XiphosOracleId) ≠ .H_ss)
    rfl rfl (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
    (dropOracle2 (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf) .H_FO .H_ss)
    (fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum)

/-- Reducible shorthand for the two-oracle `O2H` expectation bound in Hop 2 → 3. -/
noncomputable abbrev liveOwStepBound (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample)
      (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : DecidableEq T.Msg := T.decEqMsg
  ∑ x, (liveOwDist cfg br x).toReal *
    let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      sumFindProbBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
        (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
        kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar})

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Explicit secret-free `MKeyOwCpaAdversary`** measuring a random `(H_FO, H_ss)` query. -/
noncomputable def liveOwCpaAdversary (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    MKeyOwCpaAdversary Matrix Sample CtU CtTag T.Msg M := by
  letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : Nonempty T.PkHash := T.nonemptyPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  letI : Fintype T.Seed := T.fintypeSeed
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  exact
    { challengeIdx := cfg.challengeIdx
      guess := fun inst ctRaw => (uniform (BitVec m)).bind fun kStarBits =>
        liveBind7Tables fun hDiv hCt hSs hFb hPk hFO hKdf =>
          (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
            measureMsgAtQueryPMF (liveOwProj cfg encodePk encodeCt A msgEnum b inst ctRaw
              kStarBits hDiv hCt hSs hFb hPk hFO hKdf) (Sum.elim hFO hSs) kIdx }

omit [Nonempty Sample] [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Exact `O2H` winning-probability bound for `liveOwCpaAdversary`.** -/
theorem live_hop23_ow_o2h_prob_le (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample)
      (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss) (p2 p25 : ℝ)
    (hstep : |p2 - p25| ≤ liveOwStepBound cfg br A msgEnum b) :
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Msg := T.decEqMsg
    |p2 - p25| ≤ 2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      Real.sqrt (((mKeyOwCpaGame br.pke
        (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqPos)) true).toReal) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : Fintype T.PkHash := T.fintypePkHash; let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  set qOw : ℕ := A.qRO .H_FO + A.qRO .H_ss
  have hqR : (0 : ℝ) < (qOw : ℝ) := Nat.cast_pos.mpr hqPos
  let sAt (x : LiveOwSample T Matrix Sample M m) : ℝ :=
    let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    sumFindProbBitVec (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
        (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
        kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
      (Sum.elim hFO hSs) {q | Sum.elim Prod.fst Prod.fst q = mStar}
  let fFind x := sAt x / (qOw : ℝ)
  have hstep' : |p2 - p25| ≤ 2 * (qOw : ℝ) * ∑ x, (liveOwDist cfg br x).toReal * Real.sqrt (fFind x) := by
    refine hstep.trans_eq ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    change (liveOwDist cfg br x).toReal * (2 * Real.sqrt ((qOw : ℝ) * sAt x)) =
      2 * (qOw : ℝ) * ((liveOwDist cfg br x).toReal * Real.sqrt (sAt x / (qOw : ℝ)))
    rw [show (qOw : ℝ) * sAt x = (qOw : ℝ) ^ 2 * (sAt x / (qOw : ℝ)) by field_simp [hqR.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hqR.le]; ring
  have hjen := jensen_sqrt_pmf_le (liveOwDist cfg br) fFind fun x => by
    rcases x with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    exact div_nonneg (sumFindProbWith_nonneg _ _ _) hqR.le
  let g (x : LiveOwSample T Matrix Sample M m) : PMF Bool :=
    let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
    (uniform (Fin qOw)).bind fun kIdx =>
      (measureMsgAtQueryPMF (liveOwProj cfg br.encodePk br.encodeCt A msgEnum b inst
          (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
          kStarBits hDiv hCt hSs hFb hPk hFO hKdf)
        (Sum.elim hFO hSs) kIdx).map fun m' => decide (mStar = m')
  have hwin : ∑ x, (liveOwDist cfg br x).toReal * fFind x =
      ((mKeyOwCpaGame br.pke (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqPos)) true).toReal := by
    have hinner : ∀ x, fFind x = (g x true).toReal :=
      fun ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ => by
        dsimp only [g, fFind, sAt]
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (pmf_apply_ne_top _ _)]
        simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          Fintype.card_fin, ← Finset.mul_sum, inv_mul_eq_div]
        refine congrArg (· / (qOw : ℝ)) ?_
        change ∑ k : Fin qOw, _ = ∑ k : Fin qOw, _
        exact Finset.sum_congr rfl fun k _ => (measureMsgAtQueryPMF_eq_toReal _ _ k mStar).symm
    have hpmf : (liveOwDist cfg br).bind g = mKeyOwCpaGame br.pke (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqPos) := by
      simp only [liveOwDist, liveBind7Tables, g, mKeyOwCpaGame, liveOwCpaAdversary, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]; rfl
    rw [← hpmf, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (pmf_apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun x _ => by rw [ENNReal.toReal_mul, hinner x]
  rw [hwin] at hjen; exact hstep'.trans (mul_le_mul_of_nonneg_left hjen (by positivity))

/-! ## Section 3: Hop 3 → 4 (tight one-shot MLWR) and Game 4 AEAD -/

/-- One-shot `M`-block MLWR distinguisher replacing all `M` public keys in `probHonestGame3Mlwr`. -/
noncomputable def liveGame34KeysDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    MLWRDistinguisher Matrix Sample M where
  run inst := letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    (uniform T.Msg).bind fun mStar => pke.encSecretDist.bind fun rStar =>
      liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar))

/-- Single-secret (`1`-block) MLWR distinguisher replacing `ct*` after keys are uniform. -/
noncomputable def liveGame34CtDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 where
  run ctInst := letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    (mlwrUniformDist Matrix Sample M).bind fun bg => (uniform T.Msg).bind fun mStar =>
      liveSampleRun cfg A msgEnum b
        (fun j => encodePk (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1 j)
          (Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2 j))
        (encodeCt ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 mStar))

/-- **Tight one-shot Hop 3 → 4 MLWR theorem.** -/
theorem live_hop34_mlwr_prob_le (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret T.FoRand Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    |probHonestGame3Mlwr cfg pke encodePk encodeCt A msgEnum b -
      probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b| ≤
      (mlwrAdvantage pke.keyCfg M (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b)).toReal +
      (mlwrAdvantage pke.encMlwrConfig 1 (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b)).toReal := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let body (inst : MLWRInstance Matrix Sample M) (ctRaw : CtU × CtTag) (_ : T.Msg) : PMF Bool :=
    liveSampleRun cfg A msgEnum b (fun j => encodePk (inst.1 j) (inst.2 j)) (encodeCt ctRaw)
  let μMid := (mlwrUniformDist Matrix Sample M).bind (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b).run
  let μMid' := (mlwrRealDist pke.encMlwrConfig 1).bind (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b).run
  let μ4' := (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind
    (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b).run
  have hM : μMid = μMid' := mlwr_replace_keys_and_ct_bridge pke cfg.challengeIdx body
  have h4eq : (μ4' true).toReal = probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b := by
    have he : μ4' = (mlwrUniformDist Matrix Sample M).bind fun inst => (uniform CtU).bind fun u =>
        (uniform CtTag).bind fun v => body inst (u, v) (Classical.arbitrary T.Msg) := by
      have hi : μ4' = (mlwrUniformDist Matrix Sample M).bind fun inst => (uniform CtU).bind fun u =>
          (uniform CtTag).bind fun v => (uniform T.Msg).bind fun mStar => body inst (u, v) mStar :=
        mlwr_replace_keys_and_ct_ideal pke cfg.challengeIdx body
      rw [hi]; congr 1; funext inst; congr 1; funext u; congr 1; funext v; ext x
      rw [PMF.bind_apply]
      change ∑' _ : T.Msg, (uniform T.Msg) _ * (body inst (u, v) (Classical.arbitrary T.Msg)) x = _
      rw [ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul]
    rw [he]; rfl
  have h1 : |probHonestGame3Mlwr cfg pke encodePk encodeCt A msgEnum b - (μMid true).toReal| ≤
      (mlwrAdvantage pke.keyCfg M (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b)).toReal := by
    change |(((mlwrRealDist pke.keyCfg M).bind (liveGame34KeysDist cfg pke encodePk encodeCt A msgEnum b).run) true).toReal - (μMid true).toReal| ≤ _
    rw [pmfDist_toReal_eq_abs]; rfl
  have h2 : |(μMid' true).toReal - (μ4' true).toReal| ≤ (mlwrAdvantage pke.encMlwrConfig 1 (liveGame34CtDist cfg pke encodePk encodeCt A msgEnum b)).toReal := by
    rw [pmfDist_toReal_eq_abs]; rfl
  rw [hM] at h1; rw [h4eq] at h2
  linarith [abs_sub_le (probHonestGame3Mlwr cfg pke encodePk encodeCt A msgEnum b) (μMid' true).toReal (probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b)]

omit [Fintype CtMask] [Nonempty CtMask] in
/-- **Explicit Game 4 AEAD IND-CPA adversary (`liveAeadIndCpaAdv`).** -/
noncomputable def liveAeadIndCpaAdv (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) :
    AeadIndCpaAdversary (MLWRInstance Matrix Sample M × CtU × CtTag ×
      LiveDivTbl T m × LiveSsTbl T m × LiveFbTbl T m × LiveKdfTbl T m) T.Plaintext T.AeadCt where
  choose := (mlwrUniformDist Matrix Sample M).bind fun inst => (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v => liveBind4Tables fun hDiv hSs hFb hKdf =>
      PMF.pure (cfg.pt0, cfg.pt1, (inst, u, v, hDiv, hSs, hFb, hKdf))
  guess := fun ⟨inst, u, v, hDiv, hSs, hFb, hKdf⟩ cEnc =>
    liveSimBernoulli cfg A msgEnum (fun j => encodePk (inst.1 j) (inst.2 j))
      (encodeCt (u, v)) cEnc hDiv hSs hFb hKdf

omit [Fintype CtMask] [Nonempty CtMask] in
/-- Exact equality between `aeadIndCpaGame` on `liveAeadIndCpaAdv` and `probHonestGame4Mlwr`. -/
theorem live_game4_aead_indCpa_prob_eq (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩ (liveAeadIndCpaAdv cfg encodePk encodeCt A msgEnum) b) true).toReal =
      probHonestGame4Mlwr cfg A msgEnum encodePk encodeCt b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  congr 1; congr 1; unfold aeadIndCpaGame liveAeadIndCpaAdv
  simp only [PMF.bind_bind, PMF.pure_bind, liveBind4Tables]
  refine congrArg ((mlwrUniformDist Matrix Sample M).bind ·) (funext fun inst =>
    congrArg ((uniform CtU).bind ·) (funext fun u =>
      congrArg ((uniform CtTag).bind ·) (funext fun v =>
        bind_liveBind4Tables_comm (uniform T.AeadKey) fun kStar hDiv hSs hFb hKdf =>
          liveSimBernoulli cfg A msgEnum (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (u, v)) (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) hDiv hSs hFb hKdf)))

end Hop234

/-! ## Section 4: Zero-Residual End-to-End Honest Live QROM Capstone -/

/-- **Zero-Residual Honest Live QROM IND-CCA2 + Berik U-12 Capstone.**
Chains Games 0 → 1 → 2 → 2.5 → 3 → 4 and Game 4 AEAD IND-CPA with zero `LiveClosureFoResidual`,
zero `CompressedClosureFoResidual`, and secret-free `B_ffp`, `C_int`, and `D_ow`. -/
theorem honest_live_qrom_ind_cca2_u12_prob_le
    {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext) (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int) (γ := γ) cfg A msgEnum b)
    (hOwStep : ∀ b : Bool, |probHonestGame2 cfg A msgEnum b - probHonestGame25 cfg A msgEnum b| ≤ liveOwStepBound cfg br A msgEnum b)
    (kdf23Alg : Bool → LiveKdfQAlg T m (A.qRO .H_KDF) Z_int) (kdf23G : Bool → T.SharedSecret → LiveKdfTbl T m) (kdf23H : Bool → LiveKdfTbl T m)
    (kdf23Agree : ∀ b ss t, t.2.2 ≠ ss → kdf23G b ss t = kdf23H b t)
    (kdf23Proj : Bool → QState (LiveKdfDom T × BitVec m × Z_int) →ₗ[ℂ] QState (LiveKdfDom T × BitVec m × Z_int))
    (kdf23Proj_isProj : ∀ b, letI : Fintype T.SharedSecret := T.fintypeSharedSecret; IsProj (kdf23Proj b))
    (hKdf23Start : ∀ b, letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      probHonestGame25 cfg A msgEnum b = (∑ ss : T.SharedSecret, measProb (kdf23Proj b) (runQAlgBitVec (kdf23Alg b) (kdf23G b ss))) / (Fintype.card T.SharedSecret : ℝ))
    (hKdf23End : ∀ b, probHonestGame3 cfg A msgEnum b = measProb (kdf23Proj b) (runQAlgBitVec (kdf23Alg b) (kdf23H b)))
    (hGame3Match : ∀ b, probHonestGame3 cfg A msgEnum b = probHonestGame3Mlwr cfg br.pke br.encodePk br.encodeCt A msgEnum b) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Msg := T.decEqMsg
    let perBit (b : Bool) : ℝ :=
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      liveHop12Bound (γ := γ) cfg A.qRO (cfg.challengePt b) (W12 b).intCtxtAdv (W12 b).εFresh
        (W12 b).ffpGame (W12 b).ffpAdv (W12 b).ffpTailG (W12 b).ffpTailT +
      (2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt (((mKeyOwCpaGame br.pke
          (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos)) true).toReal) +
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
      ((mlwrAdvantage br.pke.keyCfg M (liveGame34KeysDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal +
        (mlwrAdvantage br.pke.encMlwrConfig 1 (liveGame34CtDist cfg br.pke br.encodePk br.encodeCt A msgEnum b)).toReal)
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤ perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  intro perBit
  have hbit (b : Bool) : |probHonestGame0 cfg A b -
      probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b| ≤ perBit b := by
    have h253 : |probHonestGame25 cfg A msgEnum b - probHonestGame3 cfg A msgEnum b| ≤
        2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
      rw [hKdf23Start b, hKdf23End b]
      have hk := kdf_hidden_fiber_prob_le (kdf23Alg b) (kdf23G b) (kdf23H b)
        (kdf23Proj_isProj b) (kdf23Agree b)
      have hcard : (@Fintype.card T.SharedSecret T.fintypeSharedSecret : ℝ) = (2 ^ m : ℝ) := by
        rw [HonestOracleCodec.card_sharedSecret_eq cfg.codec, Nat.cast_pow, Nat.cast_ofNat]
      simpa only [hcard] using hk
    have h34 := hGame3Match b ▸ live_hop34_mlwr_prob_le cfg br.pke br.encodePk br.encodeCt A msgEnum b
    linarith [honest_game01_hop_prob_le cfg A b,
      live_hop12_zero_residual_prob_le cfg A msgEnum b (W12 b),
      live_hop23_ow_o2h_prob_le cfg br A msgEnum b hqOwPos _ _ (hOwStep b), h253, h34,
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame1 cfg A b) (probHonestGame2 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame2 cfg A msgEnum b) (probHonestGame25 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame25 cfg A msgEnum b) (probHonestGame3 cfg A msgEnum b),
      abs_sub_le (probHonestGame0 cfg A b) (probHonestGame3 cfg A msgEnum b)
        (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt b)]
  have h4 : |probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt false - probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true| ≤
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩ (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal := by
    rw [← live_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A msgEnum false, ← live_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A msgEnum true]
    exact aead_false_sub_true_toReal_le ⟨cfg.alg.aeadEncrypt⟩ _
  have t2 := abs_sub_le (probHonestGame0 cfg A false) (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true) (probHonestGame0 cfg A true)
  rw [abs_sub_comm (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)] at t2
  linarith [hbit false, hbit true, h4, abs_sub_le (probHonestGame0 cfg A false) (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt false) (probHonestGame4Mlwr cfg A msgEnum br.encodePk br.encodeCt true)]

/-! ## Section 5: Four Mandatory Non-Vacuity Sanity Theorems -/

/-- **Sanity Theorem 1:** at `qD = 0`, Honest Game 1 and Honest Game 2 coincide identically. -/
theorem honest_live_qrom_zero_rounds_eq {T : XiphosTypes} {M m : ℕ} {W : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m 0 W)
    (msgEnum : List T.Msg) (b : Bool) :
    probHonestGame1 cfg A b = probHonestGame2 cfg A msgEnum b := by
  unfold probHonestGame1 probHonestGame2 honestSampleAvg
  refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist cfg smp).toReal * ·) ?_)
  unfold avgCtPkFo
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun qs _ => by
      rw [show realizeTranscript (le_refl 0) _ qs = realizeTranscript (le_refl 0) _ qs from
        funext fun k => Fin.elim0 k]; rfl)

/-- **Sanity Theorem 2:** under perfect PKE correctness, `mFfpNgGameCorrProb = 0`, `δStar = 0`,
and every per-round failure probability vanishes. -/
theorem honest_live_qrom_perfect_correctness_zero
    {T : XiphosTypes} {M _m qD : ℕ} {State : Type} [Fintype State]
    [Fintype T.Pk] [Fintype T.SecretVec] (alg : XiphosAlg T)
    (hperfect : ∀ (s : T.SecretVec) (rho : T.Seed) (msg : T.Msg) (r : T.FoRand),
      alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s rho) msg) = msg)
    (corrDist indDist : @FinDist ((Fin M → T.Pk) × (T.SecretVec × (Fin M → T.Seed)))
      (@instFintypeProd _ _ _ (@instFintypeProd _ _ _ (@Pi.instFintype _ _ _ _ fun _ => T.fintypeSeed))))
    (B : MFfpNgAdv (Fin M → T.Pk) (Fin M) T.Msg T.FoRand State qD)
    (p : Fin qD → ℝ) (hp : ∀ i, 0 ≤ p i) (δStar : ℝ) (hδ : 0 ≤ δStar)
    (L : letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Msg := T.decEqMsg
      StoppingSimLink
        { corrDist := corrDist
          indDist := indDist
          failCheck := fun _ sec c =>
            decide (alg.pkeDecrypt sec.1 (alg.pkeEncrypt c.rand (alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) }
        B p δStar) :
    letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Msg := T.decEqMsg
    let Gm : MFfpNgGame (Fin M → T.Pk) (T.SecretVec × (Fin M → T.Seed)) (Fin M) T.Msg T.FoRand :=
      { corrDist := corrDist
        indDist := indDist
        failCheck := fun _ sec c =>
          decide (alg.pkeDecrypt sec.1 (alg.pkeEncrypt c.rand (alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) }
    mFfpNgGameCorrProb Gm B = 0 ∧ δStar = 0 ∧ ∀ i : Fin qD, p i = 0 := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : DecidableEq T.Msg := T.decEqMsg
  intro Gm
  have hzero := mFfpNgGameCorrProb_eq_zero_of_correct Gm B fun _ sec c => by
    simp [Gm, hperfect sec.1 (sec.2 c.idx) c.msg c.rand]
  have hsum := ffp_stop_adv_corr_eq L; rw [hzero] at hsum
  have htot0 : δStar + ∑ i : Fin qD, p i = 0 := by
    have := congrArg (· * ((qD : ℝ) + 1)) hsum
    simp only [zero_mul, div_mul_cancel₀ _ (by positivity : (0 : ℝ) < (qD : ℝ) + 1).ne'] at this
    exact this.symm
  have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hp i
  exact ⟨hzero, by linarith, fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp j).mp (by linarith) i (Finset.mem_univ i)⟩

/-- **Sanity Theorem 3:** submitting a genuinely encrypted non-challenge ciphertext to
`liveSimOracleFull` returns `.note n` with `liveSimMeasProb = 1`. -/
theorem honest_live_qrom_honest_enc_accepts_one {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note]
    (cfg : HonestQromConfig T M m) (s₀ : MultiReg (xiphosQDom T) (fun _ => m) Unit)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (j : Fin M) (msg : T.Msg) (epk : T.Epk) (pt : T.Plaintext) (n : T.Note)
    (msgEnum : List T.Msg) (_hmem : msg ∈ msgEnum)
    (hneCt :
      let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
      cfg.alg.pkeEncrypt r (pubKeys j) msg ≠ qStar.ctX)
    (_hdiv : cfg.alg.extractDiv pt = cfg.diversifiers j)
    (hnote : cfg.alg.checkNote cfg.ivkC epk pt = some n)
    (huniq_enc :
      let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
      let ct := cfg.alg.pkeEncrypt r (pubKeys j) msg
      let ss := cfg.codec.toSharedSecretEquiv (hSs (msg, cfg.codec.toCtHashEquiv (hCt ct)))
      let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ss))
      let cEnc := cfg.alg.aeadEncrypt k pt
      cfg.alg.aeadDecrypt k cEnc = some pt ∧
      findDbCandidate? cfg.alg cfg.codec.toFoRandEquiv (fun j' => (cfg.diversifiers j', pubKeys j'))
        cfg.ivkC (cfg.codec.toTables (mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf))
        (fun x => some (hFO x)) ⟨epk, cEnc, ct⟩ msgEnum = some (j, msg, pt)) :
    let r := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))))
    let ct := cfg.alg.pkeEncrypt r (pubKeys j) msg
    let ss := cfg.codec.toSharedSecretEquiv (hSs (msg, cfg.codec.toCtHashEquiv (hCt ct)))
    let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC epk, epk, ss))
    let q : DecapQuery T := ⟨epk, cfg.alg.aeadEncrypt k pt, ct⟩
    let A : InteractiveXiphosQAdv T M m 1 Unit :=
      { sched := fun _ => [], initStateOf := fun _ => QState.basis s₀
        initStateOf_norm := fun _ => QState.norm_basis _
        blockUnitariesOf := fun _ _ _ _ => LinearMap.id
        blockUnitariesOf_unitary := fun _ _ _ _ => IsUnitary.id
        queryExtractOf := fun _ _ _ => q
        outProjOf := fun _ τ => if (τ ⟨0, Nat.zero_lt_one⟩).2 = .note n then LinearMap.id else 0
        outProjOf_isProj := fun _ τ => by
          by_cases h : (τ ⟨0, Nat.zero_lt_one⟩).2 = .note n
          · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
          · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩ }
    liveSimMeasProb cfg A pubKeys qStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum = 1 := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Note := T.decEqNote
  intro r ct ss k q A
  set tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
  set O := fun _ : Fin 1 => liveSimOracleFull cfg pubKeys qStar.ctX hDiv hCt hSs hFb hPk hFO hKdf msgEnum
  set B := A.toInteractiveQAlg ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  have hresp : O ⟨0, Nat.zero_lt_one⟩ q = .note n := by
    unfold O liveSimOracleFull; rw [ite_eq_right (show q.ctX ≠ qStar.ctX from hneCt)]
    unfold simDecapU12FromDB; rw [huniq_enc.2]
    change (match cfg.alg.checkNote cfg.ivkC q.epk pt with | none => U12Outcome.botStage2 | some n => U12Outcome.note n) = .note n; rw [hnote]
  have hbr (qs : Fin 1 → DecapQuery T) : branchStateAux B tbl O 1 (le_refl 1) qs = coordProj {s | q = qs (Fin.last 0)} (QState.basis s₀) := rfl
  unfold liveSimMeasProb interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single (fun _ : Fin 1 => q)]
  · change measProb (B.outProj _) (branchStateAux B tbl O 1 (le_refl 1) (fun _ => q)) = 1
    rw [hbr, show B.outProj (realizeTranscript (le_refl 1) O (fun _ => q)) = LinearMap.id by
      change (if (realizeTranscript (le_refl 1) O (fun _ => q) ⟨0, Nat.zero_lt_one⟩).2 = U12Outcome.note n then LinearMap.id else 0) = LinearMap.id
      rw [show (realizeTranscript (le_refl 1) O (fun _ => q) ⟨0, Nat.zero_lt_one⟩).2 = U12Outcome.note n from hresp, ite_eq_left rfl]]
    rw [show coordProj {s | q = q} (QState.basis s₀) = QState.basis s₀ by ext s; change (if q = q then _ else 0) = _; simp]
    simp [measProb, QState.norm_basis]
  · intro qs _ hne; change measProb _ (branchStateAux B tbl O 1 (le_refl 1) qs) = 0
    rw [hbr, show coordProj {s | q = qs (Fin.last 0)} (QState.basis s₀) = 0 by
      ext s; change (if q = qs (Fin.last 0) then _ else 0) = 0
      exact ite_eq_right fun heq => hne (funext fun i => by rw [Fin.eq_zero i]; exact heq.symm)]
    simp [measProb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sanity Theorem 4:** `mkSecretFreeMFfpNgAdv`, `liveOwCpaAdversary`, and
`qromIntCtxtAdversary` depend solely on public data. -/
theorem ffp_and_ow_secret_free_check {T : XiphosTypes} {M m qD : ℕ} {W : Type}
    {PubData KeyIdx Msg Rand State Matrix Sample CtU CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype State]
    (cfg : HonestQromConfig T M m)
    (encodePk : Matrix → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss) (smp₁ smp₂ : HonestSample T m)
    (hpub : ∀ j : Fin M, (smp₁.pubKeys cfg j).2 = (smp₂.pubKeys cfg j).2)
    (hct : smp₁.challengeCt cfg = smp₂.challengeCt cfg)
    (haead : smp₁.challengeAeadCt cfg b = smp₂.challengeAeadCt cfg b)
    (tbl : LiveTables T m) (otherDecap : DecapQuery T → U12Outcome T.Note)
    (init : PubData → QState State) (init_norm : ∀ pub, ‖init pub‖ ≤ 1)
    (preStep : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (preStep_contr : ∀ pub i, IsContraction (preStep pub i))
    (R_S : PubData → Fin qD → (QState State →ₗ[ℂ] QState State))
    (R_S_contr : ∀ pub i, IsContraction (R_S pub i))
    (lastState : PubData → QState State) (lastState_norm : ∀ pub, ‖lastState pub‖ ≤ 1)
    (readCand : State → Option (FfpCandidate KeyIdx Msg Rand)) :
    honestView cfg smp₁ b = honestView cfg smp₂ b ∧
    qromIntCtxtAdversary cfg (fun j => (smp₁.pubKeys cfg j).2) (smp₁.challengeCt cfg) tbl otherDecap A =
      qromIntCtxtAdversary cfg (fun j => (smp₂.pubKeys cfg j).2) (smp₂.challengeCt cfg) tbl otherDecap A ∧
    (liveOwCpaAdversary cfg encodePk encodeCt A msgEnum b hqOwPos).challengeIdx = cfg.challengeIdx ∧
    (mkSecretFreeMFfpNgAdv init init_norm preStep preStep_contr R_S R_S_contr
        lastState lastState_norm readCand).readCandidate = readCand := by
  refine ⟨honestView_eq_of_public_eq cfg b hpub hct haead, ?_, rfl, rfl⟩; rw [funext hpub, hct]

end Xiphos.QROM
