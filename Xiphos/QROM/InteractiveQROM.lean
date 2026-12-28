module

public import Xiphos.QROM.MultiOracle
public import Xiphos.QROM.XiphosQROM
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interactive 7-Oracle QROM Foundations and Unlinkability for Xiphos

Shared `InteractiveXiphosQAdv` / `InteractiveXiphosEnv` and Bernoulli `PMF` foundations consumed
by the Wave 6 honest live QROM proof (`HonestExperiment` → `LiveCapstone`) and
`SideChannelBridge`, together with the interactive 7-oracle QROM diversified public-key
unlinkability theorem (`xiphos_interactive_qrom_unlinkability_prob_le`).

The superseded Wave 2–4 interactive IND-CCA2 builder/capstone chain was pruned in Stage 2.5 in
favor of `honest_live_qrom_ind_cca2_u12_prob_le` (`LiveCapstone.lean`).
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal

/-- Local `Fintype` instance for `DecapQuery T` wired to `instFintypeDecapQuery`. -/
local instance instFintypeDecapQueryLocal (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α` wired to `instFintypeU12Outcome`. -/
local instance instFintypeU12OutcomeLocal (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Bernoulli `PMF Bool` and finite-expectation averaging helpers -/

/-- Bernoulli `PMF Bool` with `true` probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum : ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]; norm_num
    exact hsum ▸ hasSum_fintype _⟩

/-- Point-mass formula for `bernoulliPMF`. -/
@[simp] theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

/-- Real probability of `true` under `bernoulliPMF p` is `p`. -/
@[simp] theorem bernoulliPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := ENNReal.toReal_ofReal hp0

/-- `true`-probability of `μ.bind (bernoulliPMF ∘ f)` equals `∑ a, (μ a).toReal * f a`. -/
theorem pmfBind_bernoulli_true_toReal {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a ∧ f a ≤ 1) :
    ((μ.bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      ∑ a : α, (μ a).toReal * f a := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  exact Finset.sum_congr rfl fun _ _ => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]

/-- The real probabilities of a `PMF` on a finite type sum to `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have hts : (∑ a : α, μ a) = ∑' a : α, μ a := (tsum_fintype (fun a => μ a)).symm
  rw [← ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a),
    hts, μ.tsum_coe, ENNReal.toReal_one]

/-- Convex averaging: some `a` satisfies `|∑ x, (μ x).toReal * f x| ≤ |f a|`. -/
theorem pmf_expect_abs_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α)
    (f : α → ℝ) : ∃ a : α, |∑ x : α, (μ x).toReal * f x| ≤ |f a| := by
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => |f x|) Finset.univ_nonempty
  refine ⟨a, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  calc ∑ x, |(μ x).toReal * f x|
      = ∑ x, (μ x).toReal * |f x| := Finset.sum_congr rfl fun _ _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x, (μ x).toReal * |f a| := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hmax x (Finset.mem_univ x)) ENNReal.toReal_nonneg
    _ = |f a| := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Rewrite an averaged `interactiveProb` gap as the corresponding `projectToSingleOracle` gap. -/
theorem singleOracle_avg_gap_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp α : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    [Fintype α] {qD : ℕ} (B : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (H_rest : OtherTables ι dom outBits i) (O_dec : Fin qD → Q → Resp)
    (G : α → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (T_G : α → MultiTables ι dom outBits) (T_H : MultiTables ι dom outBits)
    (h1 : ∀ a, mergeTables i H_rest (G a) = T_G a) (h2 : mergeTables i H_rest H_i = T_H) :
    ((∑ a : α, interactiveProb B (T_G a) O_dec) / (Fintype.card α : ℝ)) -
      interactiveProb B T_H O_dec =
    ((∑ a : α, measProb (projectOutProj B i O_dec)
        (runQAlgBitVec (projectToSingleOracle B i H_rest O_dec) (G a))) /
      (Fintype.card α : ℝ)) -
      measProb (projectOutProj B i O_dec)
        (runQAlgBitVec (projectToSingleOracle B i H_rest O_dec) H_i) := by
  simp_rw [measProb_projectToSingleOracle_eq_interactiveProb, h1, h2]

private theorem avg_sub_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (g : ℝ) :
    (∑ a : α, f a) / (Fintype.card α : ℝ) - g =
      (∑ a : α, (f a - g)) / (Fintype.card α : ℝ) := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos]

/-! ## Shared interactive 7-oracle Xiphos adversary and environment -/

/-- Single interactive 7-oracle quantum-classical Xiphos adversary holding `PublicView T M` and
making `qD` adaptive classical queries to `O_Dec^{U12}`. -/
structure InteractiveXiphosQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Oracle query schedule per block. -/
  sched : Fin (qD + 1) → List XiphosOracleId
  /-- Initial quantum state conditioned on `PublicView T M`. -/
  initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Classically-controlled block unitaries conditioned on view and transcript. -/
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note) r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical query readout measured after block `r < qD`. -/
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  /-- Final output projector conditioned on view and transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

/-- Per-oracle quantum query budget of `InteractiveXiphosQAdv`. -/
def InteractiveXiphosQAdv.qRO {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (i : XiphosOracleId) : ℕ :=
  totalQueryCount A.sched i

/-- Specialize `InteractiveXiphosQAdv` on a concrete public view `pv` into an `InteractiveQAlg`. -/
def InteractiveXiphosQAdv.toInteractiveQAlg {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) :
    InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m)
      W (DecapQuery T) (U12Outcome T.Note) qD where
  initState := A.initStateOf pv; initState_norm := A.initStateOf_norm pv
  sched := A.sched; blockUnitaries := A.blockUnitariesOf pv
  blockUnitaries_unitary := A.blockUnitariesOf_unitary pv
  queryExtract := A.queryExtractOf pv; outProj := A.outProjOf pv
  outProj_isProj := A.outProjOf_isProj pv

/-- Environment pairing Xiphos's algorithms, oracle codec, MLWR configurations, simulator snapshot,
and base oracle tables (consumed by `SideChannelBridge.lean`). -/
structure InteractiveXiphosEnv (T : XiphosTypes)
    (Secret EncSecret Matrix Sample CtU CtMask : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask] (M m : ℕ) where
  /-- Xiphos algorithm bundle. -/
  alg : XiphosAlg T
  /-- Bit-vector oracle decoding codec. -/
  codec : XiphosOracleCodec T m
  /-- Encoder from `T.AeadKey` to `BitVec m`. -/
  aeadKeyToBits : T.AeadKey → BitVec m
  /-- Encoder from `T.SharedSecret` to `BitVec m`. -/
  ssToBits : T.SharedSecret → BitVec m
  /-- Shared recipient secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Published diversifier tags. -/
  diversifiers : Fin M → T.Div
  /-- Reference diversified public keys. -/
  pubKeysRef : Fin M → T.Div × T.Pk
  /-- Reference public-key hashes. -/
  pubPkhRef : Fin M → T.PkHash
  /-- Programmed `H_div` outputs on `mat_seed`. -/
  rhoBits : T.Div → BitVec m
  /-- Programmed `H_fb` outputs on `z`. -/
  fbBits : T.CtHash → BitVec m
  /-- Classical incoming viewing key `ivk_c`. -/
  ivkC : T.ClassicalIvk
  /-- Challenge ephemeral public key. -/
  epkStar : T.Epk
  /-- Challenge FO message. -/
  challengeMsg : T.Msg
  /-- Programmed `H_FO` output on challenge. -/
  challengeFoBits : BitVec m
  /-- Challenge public-key hash. -/
  challengePkh : T.PkHash
  /-- Challenge ciphertext hash. -/
  challengeCth : T.CtHash
  /-- Challenge plaintext `pt₀`. -/
  pt0 : T.Plaintext
  /-- Challenge plaintext `pt₁`. -/
  pt1 : T.Plaintext
  /-- Reference challenge ciphertext. -/
  challengeRef : DecapQuery T
  /-- Base multi-oracle tables. -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  /-- Simulator database snapshot. -/
  simDb : DB (T.Msg × T.PkHash) m
  /-- Simulator candidate message list. -/
  simMsgs : List T.Msg
  /-- `M`-block key MLWR configuration. -/
  keyCfg : MLWRConfig Secret Matrix Sample
  /-- `1`-block ciphertext MLWR configuration. -/
  encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)
  /-- Decoder from key MLWR sample to `T.Pk`. -/
  pkFromMlwr : Matrix × Sample → T.Pk
  /-- Decoder from ciphertext MLWR sample to `T.Ct`. -/
  ctFromMlwr : CtU × CtMask → T.Ct

namespace InteractiveXiphosEnv

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask] {M m : ℕ}
  (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)

/-- Assemble `PublicView T M` from key and ciphertext MLWR instances and an AEAD ciphertext. -/
def viewOf (instK : MLWRInstance Matrix Sample M)
    (instC : MLWRInstance (Matrix × Sample) (CtU × CtMask) 1) (cEnc : T.AeadCt) :
    PublicView T M where
  diversifiers := E.diversifiers; pubKeys := fun j => E.pkFromMlwr (instK.1 j, instK.2 j)
  ivkC := E.ivkC; challenge := ⟨E.epkStar, cEnc, E.ctFromMlwr (instC.2 0)⟩

/-- Independent diversified matrix-seed function `codec.toSeed (rhoBits d)`. -/
def rhoIndep (d : T.Div) : T.Seed := E.codec.toSeed (E.rhoBits d)

/-- `H_div` table reprogrammed on hidden prefix `mat_seed` to `rhoBits`. -/
def divOracleG (ms : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed; if p.1 = ms then E.rhoBits p.2 else E.baseTables .H_div p

/-- `H_fb` table reprogrammed on hidden prefix `z` to `fbBits`. -/
def fbOracleG (z : T.Seed) (p : T.Seed × T.CtHash) : BitVec m :=
  letI := T.decEqSeed; if p.1 = z then E.fbBits p.2 else E.baseTables .H_fb p

/-- `H_KDF` table reprogrammed on hidden third coordinate `ss*` to `aeadKeyToBits k*`. -/
def kdfOracleG (kStar : T.AeadKey) (ss : T.SharedSecret)
    (t : T.ClassicalSS × T.Epk × T.SharedSecret) : BitVec m :=
  letI := T.decEqSharedSecret; if t.2.2 = ss then E.aeadKeyToBits kStar else E.baseTables .H_KDF t

/-- `H_FO` table reprogrammed at `(m*, pkh*) ↦ r*`. -/
def foOracleG (p : T.Msg × T.PkHash) : BitVec m :=
  letI := T.decEqMsg; letI := T.decEqPkHash
  if p.1 = E.challengeMsg ∧ p.2 = E.challengePkh then E.challengeFoBits else E.baseTables .H_FO p

/-- `H_ss` table reprogrammed at `(m*, cth*) ↦ ss*`. -/
def ssOracleG (ss : T.SharedSecret) (p : T.Msg × T.CtHash) : BitVec m :=
  letI := T.decEqMsg; letI := T.decEqCtHash
  if p.1 = E.challengeMsg ∧ p.2 = E.challengeCth then E.ssToBits ss else E.baseTables .H_ss p

/-- Multi-oracle tables for Game 2 (`(r*, ss*, k*)` programmed; `H_div` and `H_fb` independent). -/
def game2Tables (kStar : T.AeadKey) (ss : T.SharedSecret) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_FO => E.foOracleG | .H_ss => E.ssOracleG ss | .H_KDF => E.kdfOracleG kStar ss
  | .H_div => E.baseTables .H_div | .H_ct => E.baseTables .H_ct
  | .H_fb => E.baseTables .H_fb | .H_pk => E.baseTables .H_pk

/-- Multi-oracle tables for Game 0 (`mat_seed` and `z` programmed on top of `game2Tables`). -/
def game0Tables (kStar : T.AeadKey) (ss : T.SharedSecret) (ms z : T.Seed) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => E.divOracleG ms | .H_fb => E.fbOracleG z
  | .H_FO => E.foOracleG | .H_ss => E.ssOracleG ss | .H_KDF => E.kdfOracleG kStar ss
  | .H_ct => E.baseTables .H_ct | .H_pk => E.baseTables .H_pk

/-- Real guarded `O_Dec^{U12}` classical decryption oracle for Game 0 and Game 1 (using `s`). -/
def realDecapOracle (kStar : T.AeadKey) (ss : T.SharedSecret) (pv : PublicView T M) :
    DecapQuery T → U12Outcome T.Note :=
  decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
    (E.codec.toTables (E.game2Tables kStar ss))

/-- Joint sample distribution for Games 0–3: real key MLWR, real ciphertext MLWR, uniform `k*`. -/
noncomputable def gameRealSampleDist :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI := T.fintypeAeadKey; letI := T.nonemptyAeadKey
  (mlwrRealDist E.keyCfg M).bind fun instK =>
    (mlwrRealDist E.encCfg 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

end InteractiveXiphosEnv

/-! ## Interactive 7-Oracle QROM Diversified Public-Key Unlinkability -/

/-- Interactive 7-oracle quantum unlinkability adversary (`qD = 0`). -/
structure InteractiveUnlinkQAdv (T : XiphosTypes) (Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Oracle query schedule for the single block. -/
  sched : Fin 1 → List XiphosOracleId
  /-- Initial quantum state conditioned on `UnlinkabilityView`. -/
  initStateOf : UnlinkabilityView Matrix Sample M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf`. -/
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  /-- Block transition unitaries conditioned on view and transcript. -/
  blockUnitariesOf : UnlinkabilityView Matrix Sample M → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  /-- Final output projector conditioned on view and transcript. -/
  outProjOf : UnlinkabilityView Matrix Sample M → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every output projector is orthogonal. -/
  outProjOf_isProj : ∀ view τ, IsProj (outProjOf view τ)

/-- Specialize `InteractiveUnlinkQAdv` on a view into a `0`-decryption-round `InteractiveQAlg`. -/
def InteractiveUnlinkQAdv.toInteractiveQAlg {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (view : UnlinkabilityView Matrix Sample M) :
    InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W Unit Unit 0 where
  initState := A.initStateOf view; initState_norm := A.initStateOf_norm view
  sched := A.sched; blockUnitaries := A.blockUnitariesOf view
  blockUnitaries_unitary := A.blockUnitariesOf_unitary view
  queryExtract k := Fin.elim0 k; outProj := A.outProjOf view
  outProj_isProj := A.outProjOf_isProj view

/-- Guessing probability of `InteractiveUnlinkQAdv` against table family `H` on bit `b` and `view`. -/
noncomputable def InteractiveUnlinkQAdv.guessCorrectProb {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) : ℝ :=
  let p := interactiveProb (A.toInteractiveQAlg view) H (fun k => Fin.elim0 k)
  if b then p else 1 - p

/-- Environment for the interactive 7-oracle QROM unlinkability game. -/
structure InteractiveUnlinkEnv (T : XiphosTypes) (Secret Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] (M m : ℕ) where
  /-- MLWR configuration for diversified keys. -/
  cfg : MLWRConfig Secret Matrix Sample
  /-- Programmed `H_div` outputs on `mat_seed_0`. -/
  rhoBits0 : T.Div → BitVec m
  /-- Programmed `H_div` outputs on `mat_seed_1`. -/
  rhoBits1 : T.Div → BitVec m
  /-- Base multi-oracle tables. -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- Re-order `unlinkGuessGame` so `uniform Bool` is sampled first. -/
theorem unlinkGuessGame_eq_uniform_bind {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    unlinkGuessGame cfg M A =
      (uniform Bool).bind fun b => (unlinkRealView cfg M b).bind fun view =>
        (A.run view).map fun b' => decide (b' = b) := by
  unfold unlinkGuessGame unlinkRealView
  rw [show (mlwrRealDist cfg (M + 1)).bind (fun i0 => (mlwrRealDist cfg (M + 1)).bind fun i1 =>
        (uniform Bool).bind fun b => (A.run (unlinkViewFromPair i0 i1 b)).map fun b' => decide (b' = b)) =
      (mlwrRealDist cfg (M + 1)).bind (fun i0 => (uniform Bool).bind fun b =>
        (mlwrRealDist cfg (M + 1)).bind fun i1 => (A.run (unlinkViewFromPair i0 i1 b)).map fun b' => decide (b' = b)) from
      congrArg _ (funext fun _ => PMF.bind_comm _ _ _), PMF.bind_comm]
  exact congrArg _ (funext fun _ => by simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def])

section UnlinkAssembly

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
  (A : InteractiveUnlinkQAdv T Matrix Sample M m W)

/-- `H_div` table with `mat_seed_1` programmed to `rhoBits1`. -/
def InteractiveUnlinkEnv.oracle1 (ms1 : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed; if p.1 = ms1 then E.rhoBits1 p.2 else E.baseTables .H_div p

/-- `H_div` table with both `mat_seed_0` (`rhoBits0`) and `mat_seed_1` (`rhoBits1`) programmed. -/
def InteractiveUnlinkEnv.oracle01 (ms1 ms0 : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI := T.decEqSeed; if p.1 = ms0 then E.rhoBits0 p.2 else E.oracle1 ms1 p

/-- Real QROM unlinkability guessing probability (`mat_seed_0` and `mat_seed_1` programmed). -/
noncomputable def InteractiveUnlinkEnv.probQromGuess : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  (1 / 2 : ℝ) * ∑ b : Bool, ∑ view, (unlinkRealView E.cfg M b view).toReal *
    ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      A.guessCorrectProb (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0)) view b) /
      (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ))

/-- Intermediate QROM unlinkability guessing probability (`mat_seed_0` decoupled). -/
noncomputable def InteractiveUnlinkEnv.probMidGuess : ℝ :=
  letI := T.fintypeSeed; letI := T.decEqSeed
  (1 / 2 : ℝ) * ∑ b : Bool, ∑ view, (unlinkRealView E.cfg M b view).toReal *
    ((∑ ms1 : T.Seed,
      A.guessCorrectProb (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1)) view b) /
      (Fintype.card T.Seed : ℝ))

/-- MLWR unlinkability adversary extracted from `InteractiveUnlinkQAdv` via `bernoulliPMF`. -/
noncomputable def unlinkMlwrAdv : UnlinkabilityAdversary Matrix Sample M where
  run view := bernoulliPMF
    (interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k))
    (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

/-- Exact expectation formula for `unlinkGuessGame` on `unlinkMlwrAdv`. -/
theorem unlinkGuessGame_unlinkMlwrAdv_eq :
    ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal =
      (1 / 2 : ℝ) * ∑ b : Bool, ∑ view, (unlinkRealView E.cfg M b view).toReal *
        A.guessCorrectProb E.baseTables view b := by
  have hinner : ∀ b : Bool,
      (((unlinkRealView E.cfg M b).bind fun view =>
          ((unlinkMlwrAdv E A).run view).map fun g => decide (g = b)) true).toReal =
        ∑ view, (unlinkRealView E.cfg M b view).toReal * A.guessCorrectProb E.baseTables view b := fun b => by
    have hf : ∀ view, 0 ≤ A.guessCorrectProb E.baseTables view b ∧
        A.guessCorrectProb E.baseTables view b ≤ 1 := fun view => by
      unfold InteractiveUnlinkQAdv.guessCorrectProb; split_ifs
      · exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
      · exact ⟨by linarith [interactiveProb_le_one (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)],
               by linarith [interactiveProb_nonneg (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)]⟩
    simp_rw [show ∀ view, (((unlinkMlwrAdv E A).run view).map fun g => decide (g = b)) =
        bernoulliPMF (A.guessCorrectProb E.baseTables view b) (hf view).1 (hf view).2 from fun _ => by
      ext out; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases b <;> cases out <;> simp [unlinkMlwrAdv, bernoulliPMF_apply, InteractiveUnlinkQAdv.guessCorrectProb]]
    exact pmfBind_bernoulli_true_toReal _ _ hf
  have hu : ∀ b : Bool, uniform Bool b = (2 : ℝ≥0∞)⁻¹ := fun _ => by
    rw [uniform_apply, show Fintype.card Bool = 2 by decide]; norm_num
  rw [unlinkGuessGame_eq_uniform_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp_rw [hu]
  have hnt : ∀ b : Bool, (2 : ℝ≥0∞)⁻¹ * (((unlinkRealView E.cfg M b).bind fun view =>
      ((unlinkMlwrAdv E A).run view).map fun g => decide (g = b)) true) ≠ ⊤ := fun _ =>
    ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))
  rw [ENNReal.toReal_add (hnt true) (hnt false), ENNReal.toReal_mul, ENNReal.toReal_mul,
    show ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) by rw [ENNReal.toReal_inv]; norm_num,
    hinner true, hinner false, Fintype.sum_bool]; ring

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] E in
private theorem avg_guessCorrectProb_sub {α : Type*} [Fintype α] [Nonempty α]
    (H₁ : α → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (H₂ : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    ((∑ a : α, A.guessCorrectProb (H₁ a) view b) / (Fintype.card α : ℝ)) -
      A.guessCorrectProb H₂ view b =
    (if b then (1 : ℝ) else -1) *
      (((∑ a : α, interactiveProb (A.toInteractiveQAlg view) (H₁ a) (fun k => Fin.elim0 k)) /
          (Fintype.card α : ℝ)) -
        interactiveProb (A.toInteractiveQAlg view) H₂ (fun k => Fin.elim0 k)) := by
  rw [avg_sub_const, avg_sub_const]
  simp_rw [show ∀ a, A.guessCorrectProb (H₁ a) view b - A.guessCorrectProb H₂ view b =
      (if b then (1 : ℝ) else -1) *
        (interactiveProb (A.toInteractiveQAlg view) (H₁ a) (fun k => Fin.elim0 k) -
         interactiveProb (A.toInteractiveQAlg view) H₂ (fun k => Fin.elim0 k)) from
    fun _ => by cases b <;> simp [InteractiveUnlinkQAdv.guessCorrectProb],
    ← Finset.mul_sum, mul_div_assoc]

private theorem unlink_half_sum_bool_exists {α : Type*} [Fintype α] [Nonempty α]
    (gap : UnlinkabilityView Matrix Sample M → α → ℝ) (D : ℝ)
    (hD : D = (1 / 2 : ℝ) * ∑ b : Bool, ∑ view, (unlinkRealView E.cfg M b view).toReal *
      ((if b then (1 : ℝ) else -1) * ((∑ a : α, gap view a) / (Fintype.card α : ℝ)))) :
    ∃ p : UnlinkabilityView Matrix Sample M × α, |D| ≤ |gap p.1 p.2| := by
  have hbit : ∀ b : Bool, ∃ p : UnlinkabilityView Matrix Sample M × α,
      |∑ view, (unlinkRealView E.cfg M b view).toReal *
        ((if b then (1 : ℝ) else -1) * ((∑ a : α, gap view a) / (Fintype.card α : ℝ)))| ≤
        |gap p.1 p.2| := fun b => by
    obtain ⟨v, hv⟩ := pmf_expect_abs_le_exists_max (unlinkRealView E.cfg M b) _
    obtain ⟨a, ha⟩ := abs_avg_le_exists_max (gap v)
    exact ⟨(v, a), hv.trans (by rw [abs_mul, show |(if b then (1 : ℝ) else -1)| = 1 by cases b <;> norm_num, one_mul]; exact ha)⟩
  obtain ⟨pt, hpt⟩ := hbit true; obtain ⟨pf, hpf⟩ := hbit false
  have hb : |D| ≤ (1 / 2 : ℝ) * (|gap pt.1 pt.2| + |gap pf.1 pf.2|) := by
    rw [hD, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Fintype.sum_bool]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hpt hpf)) (by norm_num)
  rcases le_total |gap pt.1 pt.2| |gap pf.1 pf.2| with h | h
  · exact ⟨pf, by linarith⟩
  · exact ⟨pt, by linarith⟩

/-- Existence of a maximizing `(view, ms1)` witnessing the `mat_seed_0` unlinkability hop. -/
theorem unlink_step0_exists :
    ∃ p : UnlinkabilityView Matrix Sample M × T.Seed,
      let _ : Fintype T.Seed := T.fintypeSeed
      |E.probQromGuess A - E.probMidGuess A| ≤
        |((∑ ms0 : T.Seed, interactiveProb (A.toInteractiveQAlg p.1)
            (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 p.2 ms0))
            (fun k => Fin.elim0 k)) / (Fintype.card T.Seed : ℝ)) -
          interactiveProb (A.toInteractiveQAlg p.1)
            (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 p.2))
            (fun k => Fin.elim0 k)| := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  exact unlink_half_sum_bool_exists E (fun view ms1 =>
    ((∑ ms0 : T.Seed, interactiveProb (A.toInteractiveQAlg view)
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0))
        (fun k => Fin.elim0 k)) / (Fintype.card T.Seed : ℝ)) -
      interactiveProb (A.toInteractiveQAlg view)
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
        (fun k => Fin.elim0 k)) _ <| by
    unfold InteractiveUnlinkEnv.probQromGuess InteractiveUnlinkEnv.probMidGuess
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun view _ => ?_; rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    simp_rw [avg_guessCorrectProb_sub A, ← Finset.mul_sum, mul_div_assoc]

/-- Existence of a maximizing `view` witnessing the `mat_seed_1` unlinkability hop. -/
theorem unlink_step1_exists :
    ∃ view : UnlinkabilityView Matrix Sample M,
      let _ : Fintype T.Seed := T.fintypeSeed
      |E.probMidGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal| ≤
        |((∑ ms1 : T.Seed, interactiveProb (A.toInteractiveQAlg view)
            (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
            (fun k => Fin.elim0 k)) / (Fintype.card T.Seed : ℝ)) -
          interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)| := by
  let _ := T.fintypeSeed; let _ := T.nonemptySeed
  obtain ⟨⟨v, _⟩, hv⟩ := unlink_half_sum_bool_exists (α := Unit) E (fun view _ =>
    ((∑ ms1 : T.Seed, interactiveProb (A.toInteractiveQAlg view)
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
        (fun k => Fin.elim0 k)) / (Fintype.card T.Seed : ℝ)) -
      interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k))
    (E.probMidGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal) <| by
    unfold InteractiveUnlinkEnv.probMidGuess
    rw [unlinkGuessGame_unlinkMlwrAdv_eq E A, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun view _ => ?_; rw [← mul_sub]
    have havg := avg_guessCorrectProb_sub A
      (fun ms1 => mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
      E.baseTables view b
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, Nat.cast_one, div_one]
    exact congrArg ((unlinkRealView E.cfg M b view).toReal * ·) havg
  exact ⟨v, hv⟩

/-- **Direct construction of `QromUnlinkabilityGame` from ONE `InteractiveUnlinkQAdv`.** -/
noncomputable def buildQromUnlinkabilityGame :
    letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Seed := T.decEqSeed
    letI : Nonempty T.Seed := T.nonemptySeed
    QromUnlinkabilityGame T.Seed T.Div Secret Matrix Sample E.cfg M m
      (totalQueryCount A.sched .H_div)
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W Unit 0 .H_div)
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W Unit 0 .H_div) := by
  let p0 := Classical.choose (unlink_step0_exists E A)
  have hp0 := Classical.choose_spec (unlink_step0_exists E A)
  let v1 := Classical.choose (unlink_step1_exists E A)
  have hv1 := Classical.choose_spec (unlink_step1_exists E A)
  let Hrest := dropOracle E.baseTables .H_div
  exact
    { probQromGuess := E.probQromGuess A, probMidGuess := E.probMidGuess A
      mlwrAdv := unlinkMlwrAdv E A
      alg0 := projectToSingleOracle (A.toInteractiveQAlg p0.1) .H_div Hrest (fun k => Fin.elim0 k)
      oracleG0 := E.oracle01 p0.2, oracleH0 := E.oracle1 p0.2
      agree0 := fun _ _ hp => by simp [InteractiveUnlinkEnv.oracle01, hp]
      proj0 := projectOutProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k)
      proj0_isProj := projectOutProj_isProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k)
      hStep0 := hp0.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg p0.1) .H_div Hrest (fun k => Fin.elim0 k)
          (E.oracle01 p0.2) (E.oracle1 p0.2) _ _ (fun _ => rfl) rfl
      alg1 := projectToSingleOracle (A.toInteractiveQAlg v1) .H_div Hrest (fun k => Fin.elim0 k)
      oracleG1 := E.oracle1, oracleH1 := E.baseTables .H_div
      agree1 := fun _ _ hp => by simp [InteractiveUnlinkEnv.oracle1, hp]
      proj1 := projectOutProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k)
      proj1_isProj := projectOutProj_isProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k)
      hStep1 := hv1.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg v1) .H_div Hrest (fun k => Fin.elim0 k)
          E.oracle1 (E.baseTables .H_div) _ E.baseTables
          (fun _ => rfl) (mergeTables_dropOracle E.baseTables .H_div) }

/-- **Interactive 7-Oracle QROM Diversified Public-Key Unlinkability (`M` keys per secret key).** -/
theorem xiphos_interactive_qrom_unlinkability_prob_le :
    E.probQromGuess A ≤
      (1 / 2 : ℝ) +
        4 * (totalQueryCount A.sched .H_div : ℝ) /
          Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist0 E.cfg M (unlinkMlwrAdv E A))).toReal +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist1 Matrix Sample M (unlinkMlwrAdv E A))).toReal :=
  qrom_unlinkability_prob_le (buildQromUnlinkabilityGame E A)

end UnlinkAssembly

end Xiphos.QROM