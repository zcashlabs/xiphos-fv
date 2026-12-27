module

public import Xiphos.QROM.MultiOracle
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.XiphosQROM
public import Xiphos.QROM.Capstones
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Interactive 7-Oracle QROM Security and Deployed Capstones for Xiphos

Instantiates `InteractiveQAlg` on Xiphos's 7-oracle IND-CCA2 + Berik U-12 and diversified
public-key unlinkability games, and directly constructs `QromGame01Data`, `QromClosureFoHybrid`,
`QromGame23Data`, `QromGame34Data`, `QromIndCcaU12Game`, and `QromUnlinkabilityGame` from a single
interactive adversary.

## What is here

* **Bernoulli `PMF` bridge**: lifts quantum probabilities in `[0, 1]` into `PMF`-based games.
* **Single interactive adversary (`InteractiveXiphosQAdv`) and 5-game environment
  (`InteractiveXiphosEnv`)**: classical `ivk_c`, all `M` diversified public keys, all 7 oracles
  in superposition, and `qD` adaptive classical queries to 3-outcome `O_Dec^{U12}`.
* **Direct game constructors**: `buildQromGame01Data`, `buildQromClosureFoHybrid`,
  `buildQromGame23Data`, `buildQromGame34Data`, `buildInteractiveAeadAdv`,
  `buildQromIndCcaU12Game`, and `buildQromUnlinkabilityGame`.
* **Interactive Hop 1 → 2 lifting**: `interactive_hct_hpk_collision_prob_le`,
  `interactive_fo_extract_disturbance_error_bound`, `interactive_u12_multi_round_break_prob_le`,
  and the residual bridge `InteractiveClosureFoBridge`.
* **Unified theorems and capstones**: `xiphos_interactive_qrom_u12_zero_s_leakage_prob_le`,
  `xiphos_interactive_qrom_ind_cca2_u12_prob_le`,
  `xiphos_interactive_qrom_unlinkability_prob_le`, `xiphos768_interactive_qrom_capstone`, and
  `xiphos1024_interactive_qrom_capstone`.

## Honesty ledger

Hops 0→1, 2→3, 3→4, Game 4 AEAD, Unlinkability, `H_ct`/`H_pk` collision projection, per-round
DFMS22 extraction disturbance, and `qD`-round telescoping are discharged directly from one
interactive adversary. `InteractiveClosureFoBridge` remains the explicit residual Hop 1 → 2
bridge (`hCollStep`, `hExtStep`, `hFfpStep`), and `M-FFP-NG`, `ε_ik`, `γ`-spreadness, `M`-key
OW-CPA, Multi-Sample Decision-MLWR (`768,000,000` / `1,024,000,000` scalar samples), AEAD
integrity/Q-IND-CPA, and `mat_seed` secrecy (Finding F-01) remain explicit residual terms.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security Xiphos.QROM.Capstones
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
  have hfin : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a)
  have hts : (∑ a : α, μ a) = ∑' a : α, μ a := (tsum_fintype (fun a => μ a)).symm
  rw [← ENNReal.toReal_sum hfin, hts, μ.tsum_coe, ENNReal.toReal_one]

/-- Convex averaging: some `a` satisfies `|∑ x, (μ x).toReal * f x| ≤ |f a|`. -/
theorem pmf_expect_abs_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α)
    (f : α → ℝ) : ∃ a : α, |∑ x : α, (μ x).toReal * f x| ≤ |f a| := by
  obtain ⟨a, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset α) (fun x => |f x|) Finset.univ_nonempty
  refine ⟨a, (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
  calc ∑ x, |(μ x).toReal * f x|
      = ∑ x, (μ x).toReal * |f x| := Finset.sum_congr rfl fun _ _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x, (μ x).toReal * |f a| :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmax x (Finset.mem_univ x))
            ENNReal.toReal_nonneg
    _ = |f a| := by rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Uniform-PMF specialization of `pmfBind_bernoulli_true_toReal`. -/
theorem uniformBind_bernoulli_true_toReal {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a ∧ f a ≤ 1) :
    (((uniform α).bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  rw [pmfBind_bernoulli_true_toReal (uniform α) f hf, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Shared rewrite equating an averaged `interactiveProb` gap with the corresponding
`projectToSingleOracle` `measProb` gap. -/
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

/-- Factor a three-level `PMF.bind` ending in `bernoulliPMF` into a flat sample expectation. -/
theorem three_bind_bernoulli_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μα : PMF α) (μβ : PMF β) (μγ : PMF γ) (f : α × β × γ → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ((μα.bind fun a => μβ.bind fun b => μγ.bind fun c =>
        bernoulliPMF (f (a, b, c)) (hf (a, b, c)).1 (hf (a, b, c)).2) true).toReal =
      ∑ x : α × β × γ,
        (((μα.bind fun a => μβ.bind fun b => μγ.map fun c => (a, b, c)) x)).toReal * f x := by
  have hbind :
      (μα.bind fun a => μβ.bind fun b => μγ.bind fun c =>
          bernoulliPMF (f (a, b, c)) (hf (a, b, c)).1 (hf (a, b, c)).2) =
        (μα.bind fun a => μβ.bind fun b => μγ.map fun c => (a, b, c)).bind
          fun x => bernoulliPMF (f x) (hf x).1 (hf x).2 := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hbind, pmfBind_bernoulli_true_toReal _ f hf]

/-- Extract a witness bounding a `PMF`-weighted average over `α × β`. -/
theorem pmf_expect_avg_exists_max {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (μ : PMF α) (f : α → β → ℝ) :
    ∃ p : α × β, |∑ a, (μ a).toReal * ((∑ b, f a b) / (Fintype.card β : ℝ))| ≤ |f p.1 p.2| := by
  obtain ⟨a₀, ha₀⟩ := pmf_expect_abs_le_exists_max μ fun a => (∑ b, f a b) / (Fintype.card β : ℝ)
  obtain ⟨b₀, hb₀⟩ := abs_avg_le_exists_max (f a₀)
  exact ⟨(a₀, b₀), ha₀.trans hb₀⟩

/-- Extract a witness bounding a `PMF`-weighted nested average over `α × β × γ`. -/
theorem pmf_expect_avg2_exists_max {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (μ : PMF α) (f : α → β → γ → ℝ) :
    ∃ p : α × β × γ,
      |∑ a, (μ a).toReal *
        ((∑ b, (∑ c, f a b c) / (Fintype.card γ : ℝ)) / (Fintype.card β : ℝ))| ≤
      |f p.1 p.2.1 p.2.2| := by
  obtain ⟨⟨a₀, b₀⟩, h⟩ := pmf_expect_avg_exists_max μ
    fun a b => (∑ c, f a b c) / (Fintype.card γ : ℝ)
  obtain ⟨c₀, hc₀⟩ := abs_avg_le_exists_max (f a₀ b₀)
  exact ⟨(a₀, b₀, c₀), h.trans hc₀⟩

/-- Average difference helper: `(∑ f) / |α| - g = (∑ (f - g)) / |α|`. -/
private theorem avg_sub_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (g : ℝ) :
    (∑ a : α, f a) / (Fintype.card α : ℝ) - g =
      (∑ a : α, (f a - g)) / (Fintype.card α : ℝ) := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpos]

/-! ## Single interactive 7-oracle Xiphos IND-CCA2 + Berik U-12 adversary -/

/-- Single interactive 7-oracle quantum-classical Xiphos adversary holding `PublicView T M`
(classical `ivk_c`, all `M` diversified keys, and challenge ciphertext) and making `qD` adaptive
classical queries to `O_Dec^{U12}`. -/
structure InteractiveXiphosQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  sched : Fin (qD + 1) → List XiphosOracleId
  initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note) r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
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
  initState := A.initStateOf pv
  initState_norm := A.initStateOf_norm pv
  sched := A.sched
  blockUnitaries := A.blockUnitariesOf pv
  blockUnitaries_unitary := A.blockUnitariesOf_unitary pv
  queryExtract := A.queryExtractOf pv
  outProj := A.outProjOf pv
  outProj_isProj := A.outProjOf_isProj pv

/-! ## Concrete 5-game interactive Xiphos environment and exact game probabilities -/

/-- Complete 5-game environment pairing Xiphos's algorithms, oracle codec, MLWR configurations,
secret-free simulator snapshot, and base oracle tables. -/
structure InteractiveXiphosEnv (T : XiphosTypes)
    (Secret EncSecret Matrix Sample CtU CtMask : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask] (M m : ℕ) where
  alg : XiphosAlg T
  codec : XiphosOracleCodec T m
  aeadKeyToBits : T.AeadKey → BitVec m
  ssToBits : T.SharedSecret → BitVec m
  secretVec : T.SecretVec
  diversifiers : Fin M → T.Div
  pubKeysRef : Fin M → T.Div × T.Pk
  pubPkhRef : Fin M → T.PkHash
  rhoBits : T.Div → BitVec m
  fbBits : T.CtHash → BitVec m
  ivkC : T.ClassicalIvk
  epkStar : T.Epk
  challengeMsg : T.Msg
  challengeFoBits : BitVec m
  challengePkh : T.PkHash
  challengeCth : T.CtHash
  pt0 : T.Plaintext
  pt1 : T.Plaintext
  challengeRef : DecapQuery T
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  simDb : DB (T.Msg × T.PkHash) m
  simMsgs : List T.Msg
  keyCfg : MLWRConfig Secret Matrix Sample
  encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)
  pkFromMlwr : Matrix × Sample → T.Pk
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
  diversifiers := E.diversifiers
  pubKeys := fun j => E.pkFromMlwr (instK.1 j, instK.2 j)
  ivkC := E.ivkC
  challenge := ⟨E.epkStar, cEnc, E.ctFromMlwr (instC.2 0)⟩

/-- Independent diversified matrix-seed function `codec.toSeed (rhoBits d)`. -/
def rhoIndep (d : T.Div) : T.Seed := E.codec.toSeed (E.rhoBits d)

/-- `H_div` table reprogrammed on hidden prefix `mat_seed` to `rhoBits`. -/
def divOracleG (ms : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms then E.rhoBits p.2 else E.baseTables .H_div p

/-- `H_fb` table reprogrammed on hidden prefix `z` to `fbBits`. -/
def fbOracleG (z : T.Seed) (p : T.Seed × T.CtHash) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = z then E.fbBits p.2 else E.baseTables .H_fb p

/-- `H_KDF` table reprogrammed on hidden third coordinate `ss*` to `aeadKeyToBits k*`. -/
def kdfOracleG (kStar : T.AeadKey) (ss : T.SharedSecret)
    (t : T.ClassicalSS × T.Epk × T.SharedSecret) : BitVec m :=
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  if t.2.2 = ss then E.aeadKeyToBits kStar else E.baseTables .H_KDF t

/-- `H_FO` table reprogrammed at `(m*, pkh*) ↦ r*`. -/
def foOracleG (p : T.Msg × T.PkHash) : BitVec m :=
  letI : DecidableEq T.Msg := T.decEqMsg; letI : DecidableEq T.PkHash := T.decEqPkHash
  if p.1 = E.challengeMsg ∧ p.2 = E.challengePkh then E.challengeFoBits else E.baseTables .H_FO p

/-- `H_ss` table reprogrammed at `(m*, cth*) ↦ ss*`. -/
def ssOracleG (ss : T.SharedSecret) (p : T.Msg × T.CtHash) : BitVec m :=
  letI : DecidableEq T.Msg := T.decEqMsg; letI : DecidableEq T.CtHash := T.decEqCtHash
  if p.1 = E.challengeMsg ∧ p.2 = E.challengeCth then E.ssToBits ss else E.baseTables .H_ss p

/-- Multi-oracle tables for Game 2 (`(r*, ss*, k*)` programmed; `H_div` and `H_fb` independent). -/
def game2Tables (kStar : T.AeadKey) (ss : T.SharedSecret) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_FO => E.foOracleG | .H_ss => E.ssOracleG ss | .H_KDF => E.kdfOracleG kStar ss
  | .H_div => E.baseTables .H_div | .H_ct => E.baseTables .H_ct
  | .H_fb => E.baseTables .H_fb | .H_pk => E.baseTables .H_pk

/-- Multi-oracle tables for Game 2.5 (`k*` programmed on fiber `ss*`; `H_FO`, `H_ss` base). -/
def game25Tables (kStar : T.AeadKey) (ss : T.SharedSecret) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) :=
  mergeTables .H_KDF (dropOracle E.baseTables .H_KDF) (E.kdfOracleG kStar ss)

/-- Multi-oracle tables for Game 0 (`mat_seed` and `z` programmed on top of `game2Tables`). -/
def game0Tables (kStar : T.AeadKey) (ss : T.SharedSecret) (ms z : T.Seed) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => E.divOracleG ms | .H_fb => E.fbOracleG z
  | .H_FO => E.foOracleG | .H_ss => E.ssOracleG ss | .H_KDF => E.kdfOracleG kStar ss
  | .H_ct => E.baseTables .H_ct | .H_pk => E.baseTables .H_pk

/-- Multi-oracle tables for Game Mid (`z` programmed into `H_fb`; `H_div` unprogrammed). -/
def gameMidTables (kStar : T.AeadKey) (ss : T.SharedSecret) (z : T.Seed) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_fb => E.fbOracleG z
  | .H_FO => E.foOracleG | .H_ss => E.ssOracleG ss | .H_KDF => E.kdfOracleG kStar ss
  | .H_div => E.baseTables .H_div | .H_ct => E.baseTables .H_ct | .H_pk => E.baseTables .H_pk

/-- Real guarded `O_Dec^{U12}` classical decryption oracle for Game 0 and Game 1 (using `s`). -/
def realDecapOracle (kStar : T.AeadKey) (ss : T.SharedSecret) (pv : PublicView T M) :
    DecapQuery T → U12Outcome T.Note :=
  decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
    (E.codec.toTables (E.game2Tables kStar ss))

/-- Secret-free guarded compressed-database `O_Dec^{U12}` simulator for Game 2–4. -/
def simDecapOracle (pv : PublicView T M) : DecapQuery T → U12Outcome T.Note := fun q =>
  if q = pv.challenge then .botStage1
  else simDecapU12FromDB E.alg E.codec.toFoRand
    (fun j => (pv.diversifiers j, pv.pubKeys j)) E.ivkC
    (E.codec.toTables E.baseTables) E.simDb E.simMsgs q

/-- Joint sample distribution for Games 0–3: real key MLWR, real ciphertext MLWR, uniform `k*`. -/
noncomputable def gameRealSampleDist :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (mlwrRealDist E.keyCfg M).bind fun instK =>
    (mlwrRealDist E.encCfg 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

/-- Joint sample distribution for Game 3.5: uniform keys, real ciphertext MLWR, uniform `k*`. -/
noncomputable def gameUnifKeysSampleDist :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (mlwrUniformDist Matrix Sample M).bind fun instK =>
    (mlwrRealDist E.encCfg 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

/-- Joint sample distribution for Game 4: uniform keys, uniform `ct*_X`, and uniform `k*`. -/
noncomputable def game4SampleDist
    (_E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m) :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (mlwrUniformDist Matrix Sample M).bind fun instK =>
    (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

variable {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)

/-- **Game 0 acceptance probability** with real `H_div`/`H_fb`, real `O_Dec^{U12}`, and real MLWR. -/
noncomputable def probGame0 : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (E.game0Tables s.2.2 ss ms z)
        (fun _ => E.realDecapOracle s.2.2 ss pv)) /
      (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
    (Fintype.card T.SharedSecret : ℝ))

/-- **Game Mid acceptance probability** (`H_div(mat_seed, ·)` decoupled, `H_fb(z, ·)` coupled). -/
noncomputable def probMid : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret, (∑ z : T.Seed,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (E.gameMidTables s.2.2 ss z)
        (fun _ => E.realDecapOracle s.2.2 ss pv)) / (Fintype.card T.Seed : ℝ)) /
    (Fintype.card T.SharedSecret : ℝ))

/-- **Game 1 acceptance probability** (`mat_seed` and `z` decoupled; real `O_Dec^{U12}`). -/
noncomputable def probGame1 : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
        (fun _ => E.realDecapOracle s.2.2 ss pv)) / (Fintype.card T.SharedSecret : ℝ))

/-- **Game 2 acceptance probability** (secret-free `simDecapOracle`; `(r*, ss*, k*)` coupled). -/
noncomputable def probGame2 : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
        (fun _ => E.simDecapOracle pv)) / (Fintype.card T.SharedSecret : ℝ))

/-- **Game 2.5 acceptance probability** (`(r*, ss*)` decoupled; `k*` coupled on fiber `ss*`). -/
noncomputable def probGame25 : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s, (E.gameRealSampleDist s).toReal *
    ((∑ ss : T.SharedSecret,
      let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
      interactiveProb (A.toInteractiveQAlg pv) (E.game25Tables s.2.2 ss)
        (fun _ => E.simDecapOracle pv)) / (Fintype.card T.SharedSecret : ℝ))

/-- **Game 3 acceptance probability** (`(r*, ss*, k*)` decoupled; secret-free `simDecapOracle`). -/
noncomputable def probGame3 : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑ s, (E.gameRealSampleDist s).toReal *
    (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
     interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))

/-- **Game 3.5 acceptance probability** (uniform `M` keys, real `ct*_X`). -/
noncomputable def probUnifKeys : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑ s, (E.gameUnifKeysSampleDist s).toReal *
    (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
     interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))

/-- **Game 4 acceptance probability** (uniform keys, uniform `ct*_X`, uniform `k*`, simulator). -/
noncomputable def probGame4 : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑ s, (InteractiveXiphosEnv.game4SampleDist E s).toReal *
    (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
     interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))

end InteractiveXiphosEnv

/-! ## Interactive Hop 0→1, 1→2, 2→3, 3→4, Game 4 AEAD, and unified assembly -/

section XiphosAssembly

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
  (A : InteractiveXiphosQAdv T M m qD W)

/-- **Direct construction of `QromGame01Data` from ONE `InteractiveXiphosQAdv`.** -/
noncomputable def buildQromGame01Data (b : Bool) :
    QromGame01Data (T := T) (m := m) (qDiv := A.qRO .H_div) (qFb := A.qRO .H_fb)
      (Z_div := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_div)
      (Z_fb := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_fb) := by
  letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
  letI : DecidableEq T.Seed := T.decEqSeed; letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  let divGap := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ss z =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ ms : T.Seed, interactiveProb (A.toInteractiveQAlg pv) (E.game0Tables s.2.2 ss ms z)
        (fun _ => E.realDecapOracle s.2.2 ss pv)) / (Fintype.card T.Seed : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) (E.gameMidTables s.2.2 ss z)
        (fun _ => E.realDecapOracle s.2.2 ss pv)
  have hdiv_exists : ∃ p : _ × T.SharedSecret × T.Seed,
      |E.probGame0 A b - E.probMid A b| ≤ |divGap p.1 p.2.1 p.2.2| := by
    have hdiff : E.probGame0 A b - E.probMid A b = ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, (∑ z, divGap s ss z) / (Fintype.card T.Seed : ℝ)) /
          (Fintype.card T.SharedSecret : ℝ)) := by
      unfold InteractiveXiphosEnv.probGame0 InteractiveXiphosEnv.probMid
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]; congr 2
      exact Finset.sum_congr rfl fun _ _ => by rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff]; exact pmf_expect_avg2_exists_max E.gameRealSampleDist divGap
  let pDiv := Classical.choose hdiv_exists; have hpDiv := Classical.choose_spec hdiv_exists
  let pvDiv := E.viewOf pDiv.1.1 pDiv.1.2.1 (E.alg.aeadEncrypt pDiv.1.2.2 (if b then E.pt1 else E.pt0))
  let HrestDiv := dropOracle (E.gameMidTables pDiv.1.2.2 pDiv.2.1 pDiv.2.2) .H_div
  let OdecDiv : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.realDecapOracle pDiv.1.2.2 pDiv.2.1 pvDiv
  let fbGap := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ z : T.Seed, interactiveProb (A.toInteractiveQAlg pv) (E.gameMidTables s.2.2 ss z)
        (fun _ => E.realDecapOracle s.2.2 ss pv)) / (Fintype.card T.Seed : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
        (fun _ => E.realDecapOracle s.2.2 ss pv)
  have hfb_exists : ∃ p : _ × T.SharedSecret, |E.probMid A b - E.probGame1 A b| ≤ |fbGap p.1 p.2| := by
    have hdiff : E.probMid A b - E.probGame1 A b = ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, fbGap s ss) / (Fintype.card T.SharedSecret : ℝ)) := by
      unfold InteractiveXiphosEnv.probMid InteractiveXiphosEnv.probGame1
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff]; exact pmf_expect_avg_exists_max E.gameRealSampleDist fbGap
  let pFb := Classical.choose hfb_exists; have hpFb := Classical.choose_spec hfb_exists
  let pvFb := E.viewOf pFb.1.1 pFb.1.2.1 (E.alg.aeadEncrypt pFb.1.2.2 (if b then E.pt1 else E.pt0))
  let HrestFb := dropOracle (E.game2Tables pFb.1.2.2 pFb.2) .H_fb
  let OdecFb : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.realDecapOracle pFb.1.2.2 pFb.2 pvFb
  exact
    { probGame0 := E.probGame0 A b, probMid := E.probMid A b, probGame1 := E.probGame1 A b
      divAlg := projectToSingleOracle (A.toInteractiveQAlg pvDiv) .H_div HrestDiv OdecDiv
      divOracleG := E.divOracleG, divOracleH := E.baseTables .H_div
      divAgree := fun ms p hp => by simp [InteractiveXiphosEnv.divOracleG, hp]
      divProj := projectOutProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv
      divProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv
      hDivStep := hpDiv.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg pvDiv) .H_div HrestDiv OdecDiv
          E.divOracleG (E.baseTables .H_div)
          (fun ms => E.game0Tables pDiv.1.2.2 pDiv.2.1 ms pDiv.2.2)
          (E.gameMidTables pDiv.1.2.2 pDiv.2.1 pDiv.2.2)
          (fun ms => funext fun i => by cases i <;> simp [mergeTables, HrestDiv, dropOracle,
            InteractiveXiphosEnv.game0Tables, InteractiveXiphosEnv.gameMidTables])
          (funext fun i => by cases i <;> simp [mergeTables, HrestDiv, dropOracle,
            InteractiveXiphosEnv.gameMidTables])
      fbAlg := projectToSingleOracle (A.toInteractiveQAlg pvFb) .H_fb HrestFb OdecFb
      fbOracleG := E.fbOracleG, fbOracleH := E.baseTables .H_fb
      fbAgree := fun z p hp => by simp [InteractiveXiphosEnv.fbOracleG, hp]
      fbProj := projectOutProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb
      fbProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb
      hFbStep := hpFb.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg pvFb) .H_fb HrestFb OdecFb
          E.fbOracleG (E.baseTables .H_fb)
          (fun z => E.gameMidTables pFb.1.2.2 pFb.2 z)
          (E.game2Tables pFb.1.2.2 pFb.2)
          (fun z => funext fun i => by cases i <;> simp [mergeTables, HrestFb, dropOracle,
            InteractiveXiphosEnv.gameMidTables, InteractiveXiphosEnv.game2Tables])
          (funext fun i => by cases i <;> simp [mergeTables, HrestFb, dropOracle,
            InteractiveXiphosEnv.game2Tables]) }

/-- Boundary projection equations for `buildQromGame01Data`. -/
theorem buildQromGame01Data_wire (b : Bool) :
    (buildQromGame01Data E A b).probGame0 = E.probGame0 A b ∧
      (buildQromGame01Data E A b).probGame1 = E.probGame1 A b := by
  unfold buildQromGame01Data; exact ⟨rfl, rfl⟩

omit E in
/-- **Interactive 7-Oracle Zhandry `H_ct` and `H_pk` Collision Bound.** -/
theorem interactive_hct_hpk_collision_prob_le (pv : PublicView T M)
    (O_ct : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct →
      Fin qD → DecapQuery T → U12Outcome T.Note)
    (O_pk : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk →
      Fin qD → DecapQuery T → U12Outcome T.Note) :
    let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Pk := T.decEqPk
    ((∑ H_rest, measProb dbCollisionProj
        (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg pv) .H_ct H_rest (O_ct H_rest)))) /
      (Fintype.card (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct) : ℝ) ≤
      qromCollBound (A.qRO .H_ct) m) ∧
    ((∑ H_rest, measProb dbCollisionProj
        (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg pv) .H_pk H_rest (O_pk H_rest)))) /
      (Fintype.card (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk) : ℝ) ≤
      qromCollBound (A.qRO .H_pk) m) := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Pk := T.decEqPk
  exact ⟨multi_comp_collision_lift_prob_le (A.toInteractiveQAlg pv) .H_ct O_ct,
    multi_comp_collision_lift_prob_le (A.toInteractiveQAlg pv) .H_pk O_pk⟩

omit E in
/-- **Interactive 7-Oracle DFMS22 Straight-Line `H_FO` Extraction Disturbance.** -/
theorem interactive_fo_extract_disturbance_error_bound {γ : ℕ}
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹) (pv : PublicView T M)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (start : ℕ) (hstart : start ≤ qD)
    (ψ : QState ((T.Msg × T.PkHash) × BitVec m ×
      ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_FO ×
      DB (T.Msg × T.PkHash) m)) :
    let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
    let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
    ‖ψ‖ ≤ 1 →
    let step := projectSuffixSteps (A.toInteractiveQAlg pv) .H_FO H_rest O_dec start hstart
    let P := projectOutProj (A.toInteractiveQAlg pv) .H_FO O_dec
    let R := foEncRel alg toFoRand pubKeys pubPkh ct
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj R ψ)))| ≤
      8 * (suffixQueryCount (A.toInteractiveQAlg pv) .H_FO H_rest O_dec start hstart : ℝ) *
        (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  intro _ _ _ _ hψ
  have hbase := multi_comp_extract_lift_prob_le (A.toInteractiveQAlg pv) .H_FO H_rest O_dec
    start hstart (foEncRel alg toFoRand pubKeys pubPkh ct) Γ
    (foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread) hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ :=
    (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_inv _)
  exact hbase.trans (by gcongr)

omit E in
/-- **Interactive `qD`-Round Adaptive Classical-Oracle U-12 Break Bound.** -/
theorem interactive_u12_multi_round_break_prob_le
    (alg : XiphosAlg T) (codec : XiphosOracleCodec T m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (D_FO : DB (T.Msg × T.PkHash) m)
    (hcons : ∀ x rBits, D_FO x = some rBits → codec.toFoRand rBits = codec.toTables H .H_FO x)
    (msgs : List T.Msg) (pv : PublicView T M)
    (Bad : DecapQuery T → Prop) [DecidablePred Bad]
    (hBad : ∀ q, Nonempty (QromClosureFoBreak alg s rhoOf pubKeys ivkC (codec.toTables H) D_FO msgs q) → Bad q) :
    let O_real := decapU12Oracle alg s rhoOf ivkC pv.challenge (codec.toTables H)
    let O_sim := fun q => if q = pv.challenge then .botStage1
      else simDecapU12FromDB alg codec.toFoRand pubKeys ivkC (codec.toTables H) D_FO msgs q
    |interactiveProb (A.toInteractiveQAlg pv) H (fun _ => O_real) -
      interactiveProb (A.toInteractiveQAlg pv) H (fun _ => O_sim)| ≤
      ∑ r : Fin qD,
        roundEventProb (A.toInteractiveQAlg pv) H (hybridClassicalOracle O_real O_sim r.castSucc) Bad r :=
  multi_round_bad_event_prob_le (A.toInteractiveQAlg pv) H _ _ Bad fun q hne => by
    by_cases hch : q = pv.challenge
    · exact absurd (by simp [decapU12Oracle, hch]) hne
    · exact hBad q ⟨closureFoSimReduction alg codec.toFoRand s rhoOf pubKeys hpub ivkC
        (codec.toTables H) D_FO hcons msgs q (by simpa [decapU12Oracle, hch] using hne)⟩

/-- **Explicit residual interactive Hop 1 → 2 bridge (`InteractiveClosureFoBridge`).** -/
structure InteractiveClosureFoBridge (Z_ffp : Type) [Fintype Z_ffp] (γ : ℕ) (ε_ik aeadForge : ℝ) where
  probNoColl : Bool → ℝ
  probExt : Bool → ℝ
  ctView : Bool → PublicView T M
  ctRest : Bool → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct
  ctDecap : Bool → Fin qD → DecapQuery T → U12Outcome T.Note
  pkView : Bool → PublicView T M
  pkRest : Bool → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk
  pkDecap : Bool → Fin qD → DecapQuery T → U12Outcome T.Note
  ffpAdv : Bool → MFfpNgAdversary T M m Z_ffp (A.qRO .H_FO)
  hCollStep : ∀ b,
    let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Pk := T.decEqPk
    |E.probGame1 A b - probNoColl b| ≤
      measProb dbCollisionProj (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg (ctView b)) .H_ct (ctRest b) (ctDecap b))) +
      measProb dbCollisionProj (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg (pkView b)) .H_pk (pkRest b) (pkDecap b)))
  hExtStep : ∀ b, |probNoColl b - probExt b| ≤ ε_ik + gammaSpreadError qD (A.qRO .H_FO) γ + aeadForge
  hFfpStep : ∀ b, |probExt b - E.probGame2 A b| ≤
    2 * ((qD : ℝ) + 1) * mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (ffpAdv b)

/-- Build `QromClosureFoHybrid` from `InteractiveClosureFoBridge`. -/
noncomputable def buildQromClosureFoHybrid {γ : ℕ} {Z_ffp : Type} [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ} (B : InteractiveClosureFoBridge E A Z_ffp γ ε_ik aeadForge) (b : Bool) :
    QromClosureFoHybrid (T := T) (M := M) (m := m)
      (qD := qD) (qFO := A.qRO .H_FO) (qCt := A.qRO .H_ct) (qPk := A.qRO .H_pk)
      (Z_ffp := Z_ffp)
      (Z_ct := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_ct)
      (Z_pk := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_pk)
      E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC γ ε_ik aeadForge where
  probReal := E.probGame1 A b
  probNoColl := B.probNoColl b
  probExt := B.probExt b
  probSim := E.probGame2 A b
  ctCollAlg := projectToSingleOracle (A.toInteractiveQAlg (B.ctView b)) .H_ct (B.ctRest b) (B.ctDecap b)
  pkCollAlg := projectToSingleOracle (A.toInteractiveQAlg (B.pkView b)) .H_pk (B.pkRest b) (B.pkDecap b)
  ffpAdv := B.ffpAdv b
  hCollStep := B.hCollStep b
  hExtStep := B.hExtStep b
  hFfpStep := B.hFfpStep b

/-- **Direct construction of `QromGame23Data` from ONE `InteractiveXiphosQAdv`.** -/
noncomputable def buildQromGame23Data (b : Bool) :
    QromGame23Data (T := T) (m := m) (qOw := A.qRO .H_FO + A.qRO .H_ss) (qKdf := A.qRO .H_KDF)
      (X_ow := (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash))
      (Z_ow := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (Z_kdf := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) := by
  letI : Fintype T.Msg := T.fintypeMsg; letI : DecidableEq T.Msg := T.decEqMsg
  letI : Fintype T.PkHash := T.fintypePkHash; letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash; letI : DecidableEq T.CtHash := T.decEqCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  let owGap := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss) (fun _ => E.simDecapOracle pv) -
      interactiveProb (A.toInteractiveQAlg pv) (E.game25Tables s.2.2 ss) (fun _ => E.simDecapOracle pv)
  have how_exists : ∃ p : _ × T.SharedSecret, |E.probGame2 A b - E.probGame25 A b| ≤ |owGap p.1 p.2| := by
    have hdiff : E.probGame2 A b - E.probGame25 A b = ∑ s, (E.gameRealSampleDist s).toReal *
        ((∑ ss, owGap s ss) / (Fintype.card T.SharedSecret : ℝ)) := by
      unfold InteractiveXiphosEnv.probGame2 InteractiveXiphosEnv.probGame25
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff]; exact pmf_expect_avg_exists_max E.gameRealSampleDist owGap
  let pOw := Classical.choose how_exists; have hpOw := Classical.choose_spec how_exists
  let pvOw := E.viewOf pOw.1.1 pOw.1.2.1 (E.alg.aeadEncrypt pOw.1.2.2 (if b then E.pt1 else E.pt0))
  let HrestOw := dropOracle2 (E.game25Tables pOw.1.2.2 pOw.2) .H_FO .H_ss
  let OdecOw : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.simDecapOracle pvOw
  let hneOw : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
  let kdfGap := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ ss : T.SharedSecret, interactiveProb (A.toInteractiveQAlg pv) (E.game25Tables s.2.2 ss)
        (fun _ => E.simDecapOracle pv)) / (Fintype.card T.SharedSecret : ℝ)) -
      interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv)
  have hkdf_exists : ∃ s, |E.probGame25 A b - E.probGame3 A b| ≤ |kdfGap s| := by
    have hdiff : E.probGame25 A b - E.probGame3 A b = ∑ s, (E.gameRealSampleDist s).toReal * kdfGap s := by
      unfold InteractiveXiphosEnv.probGame25 InteractiveXiphosEnv.probGame3
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
    rw [hdiff]; exact pmf_expect_abs_le_exists_max E.gameRealSampleDist kdfGap
  let sKdf := Classical.choose hkdf_exists; have hsKdf := Classical.choose_spec hkdf_exists
  let pvKdf := E.viewOf sKdf.1 sKdf.2.1 (E.alg.aeadEncrypt sKdf.2.2 (if b then E.pt1 else E.pt0))
  let HrestKdf := dropOracle E.baseTables .H_KDF
  let OdecKdf : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.simDecapOracle pvKdf
  exact
    { probGame2 := E.probGame2 A b, probGame25 := E.probGame25 A b, probGame3 := E.probGame3 A b
      owAlg := projectToTwoOracles (A.toInteractiveQAlg pvOw) hneOw rfl rfl
        (E.challengeMsg, E.challengePkh) HrestOw OdecOw
      owOracleG := Sum.elim E.foOracleG (E.ssOracleG pOw.2)
      owOracleH := Sum.elim (E.baseTables .H_FO) (E.baseTables .H_ss)
      owSet := {x | Sum.elim Prod.fst Prod.fst x = E.challengeMsg}
      owSetDec := inferInstance
      owAgree := fun x hx => by
        cases x with
        | inl p =>
          have hne : p.1 ≠ E.challengeMsg := hx
          simp [InteractiveXiphosEnv.foOracleG, hne]
        | inr p =>
          have hne : p.1 ≠ E.challengeMsg := hx
          simp [InteractiveXiphosEnv.ssOracleG, hne]
      owProj := projectTwoOutProj (A.toInteractiveQAlg pvOw) .H_FO .H_ss OdecOw
      owProj_isProj := projectTwoOutProj_isProj (A.toInteractiveQAlg pvOw) .H_FO .H_ss OdecOw
      hOwStep := hpOw.trans_eq <| congrArg abs <| by
        have h1 : mergeTables2 .H_FO .H_ss HrestOw E.foOracleG (E.ssOracleG pOw.2) =
            E.game2Tables pOw.1.2.2 pOw.2 := funext fun i => by
          cases i <;> simp [mergeTables2, HrestOw, dropOracle2,
            InteractiveXiphosEnv.game2Tables, InteractiveXiphosEnv.game25Tables, mergeTables, dropOracle]
        have h2 : mergeTables2 .H_FO .H_ss HrestOw (E.baseTables .H_FO) (E.baseTables .H_ss) =
            E.game25Tables pOw.1.2.2 pOw.2 := funext fun i => by
          cases i <;> simp [mergeTables2, HrestOw, dropOracle2,
            InteractiveXiphosEnv.game25Tables, mergeTables, dropOracle]
        have hm1 := measProb_projectToTwoOracles_eq_interactiveProb (A.toInteractiveQAlg pvOw)
          hneOw rfl rfl (E.challengeMsg, E.challengePkh) HrestOw OdecOw E.foOracleG (E.ssOracleG pOw.2)
        have hm2 := measProb_projectToTwoOracles_eq_interactiveProb (A.toInteractiveQAlg pvOw)
          hneOw rfl rfl (E.challengeMsg, E.challengePkh) HrestOw OdecOw (E.baseTables .H_FO) (E.baseTables .H_ss)
        rw [h1] at hm1; rw [h2] at hm2; exact congrArg₂ Sub.sub hm1.symm hm2.symm
      kdfAlg := projectToSingleOracle (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf
      kdfOracleG := E.kdfOracleG sKdf.2.2, kdfOracleH := E.baseTables .H_KDF
      kdfAgree := fun ss t ht => by simp [InteractiveXiphosEnv.kdfOracleG, ht]
      kdfProj := projectOutProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf
      kdfProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf
      hKdfStep := hsKdf.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf
          (E.kdfOracleG sKdf.2.2) (E.baseTables .H_KDF)
          (E.game25Tables sKdf.2.2) E.baseTables
          (fun _ => rfl) (mergeTables_dropOracle E.baseTables .H_KDF) }

/-- Boundary projection equations for `buildQromGame23Data`. -/
theorem buildQromGame23Data_wire (b : Bool) :
    (buildQromGame23Data E A b).probGame2 = E.probGame2 A b ∧
      (buildQromGame23Data E A b).probGame3 = E.probGame3 A b := by
  unfold buildQromGame23Data; exact ⟨rfl, rfl⟩

/-- **Direct construction of `QromGame34Data` from ONE `InteractiveXiphosQAdv`.** -/
noncomputable def buildQromGame34Data (b : Bool) : QromGame34Data E.keyCfg E.encCfg M := by
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  let f := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv)
  have hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  let keysDist : MLWRDistinguisher Matrix Sample M :=
    { run := fun instK => (mlwrRealDist E.encCfg 1).bind fun instC =>
        (uniform T.AeadKey).bind fun kStar => bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 }
  let ctDist : MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 :=
    { run := fun instC => (mlwrUniformDist Matrix Sample M).bind fun instK =>
        (uniform T.AeadKey).bind fun kStar => bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 }
  have hctSwap : ∀ (μC : PMF (MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)),
      (μC.bind ctDist.run) = (mlwrUniformDist Matrix Sample M).bind fun instK =>
        μC.bind fun instC => (uniform T.AeadKey).bind fun kStar =>
          bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 :=
    fun μC => PMF.bind_comm μC (mlwrUniformDist Matrix Sample M) _
  have hkr : (((mlwrRealDist E.keyCfg M).bind keysDist.run) true).toReal = E.probGame3 A b :=
    three_bind_bernoulli_eq (mlwrRealDist E.keyCfg M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf
  have hku : (((mlwrUniformDist Matrix Sample M).bind keysDist.run) true).toReal = E.probUnifKeys A b :=
    three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf
  have hcr : (((mlwrRealDist E.encCfg 1).bind ctDist.run) true).toReal = E.probUnifKeys A b := by
    rw [hctSwap]
    exact three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf
  have hcu : (((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind ctDist.run) true).toReal =
      E.probGame4 A b := by
    rw [hctSwap]
    simpa [InteractiveXiphosEnv.probGame4, InteractiveXiphosEnv.game4SampleDist] using
      three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M)
        (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1) (uniform T.AeadKey) f hf
  exact
    { probGame3 := E.probGame3 A b, probUnifKeys := E.probUnifKeys A b, probGame4 := E.probGame4 A b
      keysDist := keysDist, ctDist := ctDist
      hKeysStep := by rw [hkr, hku]
      hCtStep := by rw [hcr, hcu] }

/-- Boundary projection equations for `buildQromGame34Data`. -/
theorem buildQromGame34Data_wire (b : Bool) :
    (buildQromGame34Data E A b).probGame3 = E.probGame3 A b ∧
      (buildQromGame34Data E A b).probGame4 = E.probGame4 A b := by
  unfold buildQromGame34Data; exact ⟨rfl, rfl⟩

/-- **Direct construction of the Game 4 AEAD Q-IND-CPA adversary.** -/
noncomputable def buildInteractiveAeadAdv :
    AeadIndCpaAdversary
      (MLWRInstance Matrix Sample M × MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)
      T.Plaintext T.AeadCt where
  choose := (mlwrUniformDist Matrix Sample M).bind fun instK =>
    (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).map fun instC => (E.pt0, E.pt1, (instK, instC))
  guess := fun st cEnc =>
    let pv := E.viewOf st.1 st.2 cEnc
    bernoulliPMF (interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))
      (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

/-- Exact equality between `aeadIndCpaGame` on `buildInteractiveAeadAdv` and `E.probGame4 A b`. -/
theorem aeadIndCpaGame_buildInteractiveAeadAdv_eq (b : Bool) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A) b) true).toReal =
      E.probGame4 A b := by
  intro _ _
  let f := fun (s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv)
  have hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  rw [show aeadIndCpaGame ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A) b =
      (mlwrUniformDist Matrix Sample M).bind fun instK =>
        (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun instC =>
          (uniform T.AeadKey).bind fun kStar =>
            bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 by
    unfold aeadIndCpaGame buildInteractiveAeadAdv
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]; rfl]
  simpa [InteractiveXiphosEnv.probGame4, InteractiveXiphosEnv.game4SampleDist] using
    three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M)
      (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1) (uniform T.AeadKey) f hf

/-- **Complete assembly of `QromIndCcaU12Game` from ONE `InteractiveXiphosQAdv`.** -/
noncomputable def buildQromIndCcaU12Game {γ : ℕ} {Z_ffp : Type} [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ} (B : InteractiveClosureFoBridge E A Z_ffp γ ε_ik aeadForge) :
    QromIndCcaU12Game T Secret EncSecret Matrix Sample CtU CtMask
      (MLWRInstance Matrix Sample M × MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)
      M m qD (A.qRO .H_FO + A.qRO .H_ss) γ
      ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash))
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_div)
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_fb)
      Z_ffp
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_ct)
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_pk)
      (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) where
  alg := E.alg
  toFoRand := E.codec.toFoRand
  secretVec := E.secretVec
  pubKeys := E.pubKeysRef
  pubPkh := E.pubPkhRef
  ivkC := E.ivkC
  challenge := E.challengeRef
  qRO := A.qRO
  keyCfg := E.keyCfg
  encCfg := E.encCfg
  ε_ik := ε_ik
  aeadForge := aeadForge
  probGame0 := E.probGame0 A
  probGame1 := E.probGame1 A
  probGame2 := E.probGame2 A
  probGame3 := E.probGame3 A
  probGame4 := E.probGame4 A
  hop01 := buildQromGame01Data E A
  hop01_wire := buildQromGame01Data_wire E A
  hop12 := buildQromClosureFoHybrid E A B
  hop12_wire := fun _ => ⟨rfl, rfl⟩
  hop23 := buildQromGame23Data E A
  hop23_wire := buildQromGame23Data_wire E A
  hop34 := buildQromGame34Data E A
  hop34_wire := buildQromGame34Data_wire E A
  aeadAdv := buildInteractiveAeadAdv E A
  hGame4Aead := by
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    rw [aeadIndCpaGame_buildInteractiveAeadAdv_eq E A false,
      aeadIndCpaGame_buildInteractiveAeadAdv_eq E A true]

/-- **Interactive 7-Oracle QROM Theorem 1 (Berik U-12 Zero-`s` Leakage).** -/
theorem xiphos_interactive_qrom_u12_zero_s_leakage_prob_le {γ : ℕ} {Z_ffp : Type} [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ} (B : InteractiveClosureFoBridge E A Z_ffp γ ε_ik aeadForge) (b : Bool) :
    |E.probGame1 A b - E.probGame2 A b| ≤
      closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct) (A.qRO .H_pk) m γ
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv b))
        ε_ik aeadForge :=
  qrom_u12_zero_s_leakage_prob_le (buildQromIndCcaU12Game E A B) b

/-- **Interactive 7-Oracle QROM End-to-End IND-CCA2 + Berik U-12 Theorem.** -/
theorem xiphos_interactive_qrom_ind_cca2_u12_prob_le {γ : ℕ} {Z_ffp : Type} [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ} (B : InteractiveClosureFoBridge E A Z_ffp γ ε_ik aeadForge) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    |E.probGame0 A false - E.probGame0 A true| ≤
      G.perBitHopBound false + G.perBitHopBound true +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal :=
  qrom_ind_cca2_u12_prob_le (buildQromIndCcaU12Game E A B)

end XiphosAssembly

/-! ## Interactive 7-Oracle QROM Diversified Public-Key Unlinkability -/

/-- Interactive 7-oracle quantum unlinkability adversary (`qD = 0`). -/
structure InteractiveUnlinkQAdv (T : XiphosTypes) (Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  sched : Fin 1 → List XiphosOracleId
  initStateOf : UnlinkabilityView Matrix Sample M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  blockUnitariesOf : UnlinkabilityView Matrix Sample M → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  outProjOf : UnlinkabilityView Matrix Sample M → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  outProjOf_isProj : ∀ view τ, IsProj (outProjOf view τ)

/-- Specialize `InteractiveUnlinkQAdv` on a view into a `0`-decryption-round `InteractiveQAlg`. -/
def InteractiveUnlinkQAdv.toInteractiveQAlg {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (view : UnlinkabilityView Matrix Sample M) :
    InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W Unit Unit 0 where
  initState := A.initStateOf view
  initState_norm := A.initStateOf_norm view
  sched := A.sched
  blockUnitaries := A.blockUnitariesOf view
  blockUnitaries_unitary := A.blockUnitariesOf_unitary view
  queryExtract k := Fin.elim0 k
  outProj := A.outProjOf view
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
  cfg : MLWRConfig Secret Matrix Sample
  rhoBits0 : T.Div → BitVec m
  rhoBits1 : T.Div → BitVec m
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- Re-order `unlinkGuessGame` so `uniform Bool` is sampled first. -/
theorem unlinkGuessGame_eq_uniform_bind {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    unlinkGuessGame cfg M A =
      (uniform Bool).bind fun b => (unlinkRealView cfg M b).bind fun view =>
        (A.run view).map fun b' => decide (b' = b) := by
  unfold unlinkGuessGame unlinkRealView
  have h1 : (mlwrRealDist cfg (M + 1)).bind (fun i0 => (mlwrRealDist cfg (M + 1)).bind fun i1 =>
      (uniform Bool).bind fun b => (A.run (unlinkViewFromPair i0 i1 b)).map fun b' => decide (b' = b)) =
    (mlwrRealDist cfg (M + 1)).bind (fun i0 => (uniform Bool).bind fun b =>
      (mlwrRealDist cfg (M + 1)).bind fun i1 => (A.run (unlinkViewFromPair i0 i1 b)).map fun b' => decide (b' = b)) :=
    congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
  rw [h1, PMF.bind_comm]; exact congrArg _ (funext fun _ => by simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def])

section UnlinkAssembly

variable {T : XiphosTypes} {Secret Matrix Sample : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
  (A : InteractiveUnlinkQAdv T Matrix Sample M m W)

/-- `H_div` table with `mat_seed_1` programmed to `rhoBits1`. -/
def InteractiveUnlinkEnv.oracle1 (ms1 : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms1 then E.rhoBits1 p.2 else E.baseTables .H_div p

/-- `H_div` table with both `mat_seed_0` (`rhoBits0`) and `mat_seed_1` (`rhoBits1`) programmed. -/
def InteractiveUnlinkEnv.oracle01 (ms1 ms0 : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms0 then E.rhoBits0 p.2 else E.oracle1 ms1 p

/-- Real QROM unlinkability guessing probability (`mat_seed_0` and `mat_seed_1` programmed). -/
noncomputable def InteractiveUnlinkEnv.probQromGuess : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Seed := T.decEqSeed
  (1 / 2 : ℝ) * ∑ b : Bool, ∑ view, (unlinkRealView E.cfg M b view).toReal *
    ((∑ ms1 : T.Seed, (∑ ms0 : T.Seed,
      A.guessCorrectProb (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0)) view b) /
      (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ))

/-- Intermediate QROM unlinkability guessing probability (`mat_seed_0` decoupled). -/
noncomputable def InteractiveUnlinkEnv.probMidGuess : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : DecidableEq T.Seed := T.decEqSeed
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
        ∑ view, (unlinkRealView E.cfg M b view).toReal * A.guessCorrectProb E.baseTables view b := by
    intro b
    have hf : ∀ view, 0 ≤ A.guessCorrectProb E.baseTables view b ∧
        A.guessCorrectProb E.baseTables view b ≤ 1 := fun view => by
      unfold InteractiveUnlinkQAdv.guessCorrectProb
      split_ifs
      · exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
      · exact ⟨by linarith [interactiveProb_le_one (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)],
               by linarith [interactiveProb_nonneg (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)]⟩
    have hmap : ∀ view, (((unlinkMlwrAdv E A).run view).map fun g => decide (g = b)) =
        bernoulliPMF (A.guessCorrectProb E.baseTables view b) (hf view).1 (hf view).2 := fun view => by
      ext out; rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases b <;> cases out <;> simp [unlinkMlwrAdv, bernoulliPMF_apply, InteractiveUnlinkQAdv.guessCorrectProb]
    simp_rw [hmap]; exact pmfBind_bernoulli_true_toReal _ _ hf
  have hu : ∀ b : Bool, uniform Bool b = (2 : ℝ≥0∞)⁻¹ := fun _ => by
    rw [uniform_apply, show Fintype.card Bool = 2 by decide]; norm_num
  rw [unlinkGuessGame_eq_uniform_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp_rw [hu]
  have hnt : ∀ b : Bool, (2 : ℝ≥0∞)⁻¹ * (((unlinkRealView E.cfg M b).bind fun view =>
      ((unlinkMlwrAdv E A).run view).map fun g => decide (g = b)) true) ≠ ⊤ := fun _ =>
    ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))
  rw [ENNReal.toReal_add (hnt true) (hnt false), ENNReal.toReal_mul, ENNReal.toReal_mul,
    show ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) by rw [ENNReal.toReal_inv]; norm_num,
    hinner true, hinner false, Fintype.sum_bool]
  ring

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] E in
private theorem guessCorrectProb_sub (H₁ H₂ : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    A.guessCorrectProb H₁ view b - A.guessCorrectProb H₂ view b =
      (if b then (1 : ℝ) else -1) *
        (interactiveProb (A.toInteractiveQAlg view) H₁ (fun k => Fin.elim0 k) -
         interactiveProb (A.toInteractiveQAlg view) H₂ (fun k => Fin.elim0 k)) := by
  cases b <;> simp [InteractiveUnlinkQAdv.guessCorrectProb]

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
  simp_rw [guessCorrectProb_sub, ← Finset.mul_sum, mul_div_assoc]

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
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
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
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let gap1 := fun view =>
    ((∑ ms1 : T.Seed, interactiveProb (A.toInteractiveQAlg view)
        (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
        (fun k => Fin.elim0 k)) / (Fintype.card T.Seed : ℝ)) -
      interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)
  obtain ⟨⟨v, _⟩, hv⟩ := unlink_half_sum_bool_exists (α := Unit) E (fun view _ => gap1 view)
    (E.probMidGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal) <| by
    unfold InteractiveUnlinkEnv.probMidGuess
    rw [unlinkGuessGame_unlinkMlwrAdv_eq E A, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun view _ => ?_; rw [← mul_sub]
    have havg := avg_guessCorrectProb_sub A
      (fun ms1 => mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
      E.baseTables view b
    have hcard : (Fintype.card Unit : ℝ) = 1 := by simp
    simp only [Finset.univ_unique, Finset.sum_singleton, hcard, div_one]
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
      agree0 := fun ms0 p hp => by simp [InteractiveUnlinkEnv.oracle01, hp]
      proj0 := projectOutProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k)
      proj0_isProj := projectOutProj_isProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k)
      hStep0 := hp0.trans_eq <| congrArg abs <|
        singleOracle_avg_gap_eq (A.toInteractiveQAlg p0.1) .H_div Hrest (fun k => Fin.elim0 k)
          (E.oracle01 p0.2) (E.oracle1 p0.2) _ _ (fun _ => rfl) rfl
      alg1 := projectToSingleOracle (A.toInteractiveQAlg v1) .H_div Hrest (fun k => Fin.elim0 k)
      oracleG1 := E.oracle1, oracleH1 := E.baseTables .H_div
      agree1 := fun ms1 p hp => by simp [InteractiveUnlinkEnv.oracle1, hp]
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

/-! ## Deployed-literal interactive 7-oracle capstones (Xiphos-768 and Xiphos-1024) -/

section InteractiveCapstones

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {qD qH γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
  {ε_ik aeadForge : ℝ}
  (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask (10 ^ 6) 256)
  (A : InteractiveXiphosQAdv T (10 ^ 6) 256 qD W)
  (B : InteractiveClosureFoBridge E A Z_ffp γ ε_ik aeadForge)
  (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
  (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
  (hqRO : ∀ i, A.qRO i ≤ qH)

include hSeed hSS hqRO in
private theorem interactive_qrom_256_bound :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    |E.probGame0 A false - E.probGame0 A true| ≤
      qromStatOverhead qH qD γ +
      2 * ((qD : ℝ) + 1) *
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv false) +
         mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv true)) +
      2 * ε_ik + 2 * aeadForge +
      (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 false).owCpaFindProb) +
       2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 true).owCpaFindProb)) +
      ((mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
       (mlwrAdvantage E.encCfg 1 (G.hop34 false).ctDist).toReal +
       (mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
       (mlwrAdvantage E.encCfg 1 (G.hop34 true).ctDist).toReal) +
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal := by
  intro _ _ G
  have hf := perBitHopBound_256_le G hSeed hSS hqRO false
  have ht := perBitHopBound_256_le G hSeed hSS hqRO true
  have hstat :
      2 * (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) = qromStatOverhead qH qD γ := by
    unfold qromStatOverhead qromCollBound; ring
  have hmain := xiphos_interactive_qrom_ind_cca2_u12_prob_le E A B
  dsimp only [G, buildQromIndCcaU12Game, buildQromClosureFoHybrid] at hf ht hmain ⊢
  linarith

include hSeed hSS hqRO in
/-- **Xiphos-768 Interactive 7-Oracle QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`).** -/
theorem xiphos768_interactive_qrom_capstone :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |E.probGame0 A false - E.probGame0 A true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv false) +
           mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv true)) +
        2 * ε_ik + 2 * aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 false).owCpaFindProb) +
         2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 true).owCpaFindProb)) +
        ((mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 false).ctDist).toReal +
         (mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal :=
  ⟨xiphos768_qrom_bridge_eq.1, interactive_qrom_256_bound E A B hSeed hSS hqRO⟩

include hSeed hSS hqRO in
/-- **Xiphos-1024 Interactive 7-Oracle QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`).** -/
theorem xiphos1024_interactive_qrom_capstone :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |E.probGame0 A false - E.probGame0 A true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv false) +
           mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (B.ffpAdv true)) +
        2 * ε_ik + 2 * aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 false).owCpaFindProb) +
         2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 true).owCpaFindProb)) +
        ((mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 false).ctDist).toReal +
         (mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal :=
  ⟨xiphos1024_qrom_bridge_eq.1, interactive_qrom_256_bound E A B hSeed hSS hqRO⟩

end InteractiveCapstones

end Xiphos.QROM
