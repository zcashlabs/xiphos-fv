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

This module closes the interactive multi-oracle lifting boundary of `Xiphos.QROM.FailingGracefully`,
`Xiphos.QROM.XiphosQROM`, and `Xiphos.QROM.Capstones` by instantiating `InteractiveQAlg` on
Xiphos's exact 7-oracle IND-CCA2 + Berik U-12 game and diversified public-key unlinkability game,
and **directly constructing** the inhabitants of `QromGame01Data`, `QromClosureFoHybrid`,
`QromGame23Data`, `QromGame34Data`, `QromIndCcaU12Game`, and `QromUnlinkabilityGame` from a single
interactive quantum-classical adversary `InteractiveXiphosQAdv` (respectively `InteractiveUnlinkQAdv`).

## What is here

* **Bernoulli `PMF` bridge**: `bernoulliPMF`, `bernoulliPMF_true_toReal`,
  `pmfBind_bernoulli_true_toReal`, and `pmf_expect_abs_le_exists_max` lift real-valued quantum
  measurement probabilities in `[0, 1]` directly into `MLWRDistinguisher`, `AeadIndCpaAdversary`,
  and `UnlinkabilityAdversary`.
* **Single interactive 7-oracle Xiphos adversary (`InteractiveXiphosQAdv`)**: receives classical
  `ivk_c`, all `M` diversified public keys `{pk^X_{d_j}}`, and challenge `(epk*, C_enc*, ct_X*)`
  via `PublicView T M`, queries all seven domain-separated oracles `XiphosOracleId` in
  superposition with concrete schedule `sched`, and makes `qD` adaptive classical queries to the
  3-outcome `O_Dec^{U12}` oracle (`botStage1 | botStage2 | note`).
* **Direct game definitions and QROM game-structure constructors**:
  - `buildQromGame01Data`: constructs `divAlg`, `fbAlg`, and proves `hDivStep` and `hFbStep`
    directly via `projectToSingleOracle` and `multi_hidden_prefix_lift_prob_le` (zero unproved
    assumptions).
  - `interactive_hct_hpk_collision_prob_le`, `interactive_fo_extract_disturbance_error_bound`,
    `interactive_u12_multi_round_break_prob_le`, and `buildQromClosureFoHybrid`: lifts Zhandry
    `H_ct`/`H_pk` collision bounds, DFMS22 straight-line `H_FO` extraction disturbance, and
    `qD`-round adaptive classical-oracle telescoping (`multi_round_bad_event_prob_le` +
    `closureFoSimReduction`) to `InteractiveXiphosQAdv`.
  - `buildQromGame23Data`: constructs joint `(H_FO, H_ss)` semi-classical O2H algorithm `owAlg`
    via `projectToTwoOracles` (`qOw = qRO .H_FO + qRO .H_ss`) and `H_KDF` hidden-fiber algorithm
    `kdfAlg` via `projectToSingleOracle`, proving `hOwStep` and `hKdfStep` (zero unproved
    assumptions).
  - `buildQromGame34Data` and `buildInteractiveAeadAdv`: constructs `keysDist`, `ctDist`, and
    `aeadAdv` directly from `InteractiveXiphosQAdv` via `bernoulliPMF`, proving `hKeysStep`,
    `hCtStep`, and `hGame4Aead` with exact equality (zero unproved assumptions).
  - `buildQromIndCcaU12Game` and `buildQromUnlinkabilityGame`: assemble complete
    `Xiphos.QROM.XiphosQROM` game inhabitants from one interactive adversary.
* **Unified interactive end-to-end theorems and deployed capstones**:
  `xiphos_interactive_qrom_u12_zero_s_leakage_prob_le`,
  `xiphos_interactive_qrom_ind_cca2_u12_prob_le`,
  `xiphos_interactive_qrom_unlinkability_prob_le`,
  `xiphos768_interactive_qrom_capstone`, and
  `xiphos1024_interactive_qrom_capstone`.

## Proven vs. residual assumptions (`fv-preflight` honesty ledger)

* **Discharged directly from `InteractiveXiphosQAdv` / `InteractiveUnlinkQAdv` with zero extra
  lift hypotheses:** Hop 0 → 1 (`buildQromGame01Data`: `hDivStep`, `hFbStep`), Hop 2 → 3
  (`buildQromGame23Data`: `hOwStep`, `hKdfStep`), Hop 3 → 4 (`buildQromGame34Data`: `hKeysStep`,
  `hCtStep`), Game 4 AEAD (`hGame4Aead`), Unlinkability (`buildQromUnlinkabilityGame`: `hStep0`,
  `hStep1`), compressed-oracle `H_ct`/`H_pk` collision projection (`ctCollAlg`, `pkCollAlg`),
  per-round DFMS22 extraction disturbance (`interactive_fo_extract_disturbance_error_bound`), and
  `qD`-round adaptive classical-oracle telescoping (`interactive_u12_multi_round_break_prob_le`).
* **Explicit residual interactive Hop 1 → 2 bridge (`InteractiveClosureFoBridge`):** connects the
  real-oracle Game 1 execution to the secret-free Game 2 execution across the compressed-oracle
  no-collision projection (`hCollStep`), the multi-round DFMS22/HHM22 extraction + `γ`-spread +
  key-independent + AEAD-forgery sum (`hExtStep`), and the multi-round HHM22 `M-FFP-NG` reduction
  (`hFfpStep`).
* **Residual computational / statistical assumptions:** `M-FFP-NG`, key-independent `ε_{δ_ik}`,
  ciphertext `γ`-spreadness, `M`-key OW-CPA (`owCpaFindProb`), Multi-Sample Decision-MLWR at
  `M` blocks (`768,000,000` / `1,024,000,000` scalar samples) and `1` block, AEAD integrity and
  Q-IND-CPA, and `mat_seed` secrecy (Finding F-01).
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

/-- Bernoulli `PMF Bool` with `true` probability `p ∈ [0, 1]`. Bridges real-valued quantum
measurement probabilities (`interactiveProb`) into `PMF`-based security games (`MLWR`, `AEAD`,
`Unlinkability`). -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    have hsum :
        ∑ b : Bool, (if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluating `bernoulliPMF p` at any `b : Bool`. -/
@[simp] theorem bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := rfl

/-- Evaluating `bernoulliPMF p` at `true` recovers `p` in `ℝ`. -/
@[simp] theorem bernoulliPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p :=
  ENNReal.toReal_ofReal hp0

/-- The real-valued `true`-probability of `μ.bind (fun a => bernoulliPMF (f a) ...)` over any
finite type `α` equals the finite expectation `∑ a : α, (μ a).toReal * f a`. -/
theorem pmfBind_bernoulli_true_toReal {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a ∧ f a ≤ 1) :
    ((μ.bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      ∑ a : α, (μ a).toReal * f a := by
  rw [PMF.bind_apply, tsum_fintype]
  have hfin : ∀ a ∈ (Finset.univ : Finset α),
      μ a * bernoulliPMF (f a) (hf a).1 (hf a).2 true ≠ ⊤ := by
    intro a _
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a)
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]

/-- The sum of `(μ a).toReal` over a finite type `α` equals `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have hfin : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a)
  have hts : (∑ a : α, μ a) = ∑' a : α, μ a := (tsum_fintype (fun a => μ a)).symm
  rw [← ENNReal.toReal_sum hfin, hts, μ.tsum_coe, ENNReal.toReal_one]

/-- Convex-combination averaging argument for any `PMF α` on a finite nonempty type `α`: some
witness element `a*` achieves `|∑ x, (μ x).toReal * f x| ≤ |f a*|`. -/
theorem pmf_expect_abs_le_exists_max {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α)
    (f : α → ℝ) :
    ∃ a : α, |∑ x : α, (μ x).toReal * f x| ≤ |f a| := by
  obtain ⟨a, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset α) (fun x => |f x|) Finset.univ_nonempty
  refine ⟨a, ?_⟩
  calc
    |∑ x : α, (μ x).toReal * f x|
        ≤ ∑ x : α, |(μ x).toReal * f x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, (μ x).toReal * |f x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ x : α, (μ x).toReal * |f a| := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact mul_le_mul_of_nonneg_left (hmax x (Finset.mem_univ x)) ENNReal.toReal_nonneg
    _ = (∑ x : α, (μ x).toReal) * |f a| := (Finset.sum_mul _ _ _).symm
    _ = |f a| := by rw [pmf_sum_toReal_eq_one, one_mul]

/-- Uniform-PMF specialization: `((uniform α).bind (fun a => bernoulliPMF (f a) ...)) true` equals
`(∑ a, f a) / |α|`. -/
theorem uniformBind_bernoulli_true_toReal {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a : α, 0 ≤ f a ∧ f a ≤ 1) :
    (((uniform α).bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      (∑ a : α, f a) / (Fintype.card α : ℝ) := by
  rw [pmfBind_bernoulli_true_toReal (uniform α) f hf]
  have hterm : ∀ a : α, (uniform α a).toReal * f a = f a / (Fintype.card α : ℝ) := by
    intro a
    rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
  simp_rw [hterm, Finset.sum_div]

/-! ## Single interactive 7-oracle Xiphos IND-CCA2 + Berik U-12 adversary -/

/-- **Interactive 7-Oracle Xiphos Quantum-Classical Adversary (`InteractiveXiphosQAdv`).**
A single quantum adversary that receives `PublicView T M` (classical `ivk_c`, all `M` diversified
public keys `{pk^X_{d_j}}`, and challenge `(epk*, C_enc*, ct_X*)`), makes superposition XOR
queries to all seven domain-separated Xiphos random oracles `(H_div, H_ct, H_ss, H_fb, H_pk,
H_FO, H_KDF)` following a fixed concrete schedule `sched`, and makes `qD` adaptive classical
queries to the 3-outcome `O_Dec^{U12}` oracle (`botStage1 | botStage2 | note`). -/
structure InteractiveXiphosQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Concrete multi-oracle query schedule across all `qD + 1` quantum blocks. -/
  sched : Fin (qD + 1) → List XiphosOracleId
  /-- Initial unit-norm quantum state conditioned on the adversary's public view `pv`. -/
  initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf pv`. -/
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Classically-controlled block unitaries conditioned on `pv` and the classical `(DecapQuery,
  U12Outcome)` transcript of prior rounds. -/
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note) r.val →
    Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical `DecapQuery` register readout measured at the end of block `r < qD`. -/
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  /-- Final output measurement projector conditioned on `pv` and the full classical transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every final output projector is an orthogonal projector. -/
  outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

/-- Per-oracle quantum query budget of `InteractiveXiphosQAdv` across all `qD + 1` blocks. -/
def InteractiveXiphosQAdv.qRO {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (i : XiphosOracleId) : ℕ :=
  totalQueryCount A.sched i

/-- Specialize `InteractiveXiphosQAdv` on a concrete public view `pv` into a genuine
`InteractiveQAlg` over Xiphos's 7-oracle register space. -/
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

/-- Complete game environment pairing Xiphos's algorithms, 7-oracle bit-vector codec, MLWR key
and ciphertext configurations, secret-free Game 2 simulator parameters, and base oracle tables so
all five QROM IND-CCA2 + Berik U-12 games are evaluated directly on ONE `InteractiveXiphosQAdv`. -/
structure InteractiveXiphosEnv (T : XiphosTypes)
    (Secret EncSecret Matrix Sample CtU CtMask : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    (M m : ℕ) where
  /-- Deterministic Xiphos + hybrid note algorithms. -/
  alg : XiphosAlg T
  /-- Bit-vector decoder from `BitVec m` into the seven `xiphosOracleSpec T` range types. -/
  codec : XiphosOracleCodec T m
  /-- Bit-vector encoder for `T.AeadKey` (used to program `k*` into `H_KDF` in Game 2.5). -/
  aeadKeyToBits : T.AeadKey → BitVec m
  /-- Bit-vector encoder for `T.SharedSecret` (used to program `ss*_X` into `H_ss` in Game 2). -/
  ssToBits : T.SharedSecret → BitVec m
  /-- Shared recipient secret vector `s`. -/
  secretVec : T.SecretVec
  /-- The `M` target diversifiers `d_0, ..., d_{M-1}`. -/
  diversifiers : Fin M → T.Div
  /-- Published diversified public keys `(d_j, pk^X_{d_j})` (reference key tuple). -/
  pubKeysRef : Fin M → T.Div × T.Pk
  /-- Public-key hashes `pkh_j = H_pk(pk^X_{d_j})`. -/
  pubPkhRef : Fin M → T.PkHash
  /-- Independent diversified matrix-seed bit-vectors `rhoBits d` for Hop 0 → 1. -/
  rhoBits : T.Div → BitVec m
  /-- Independent fallback matrix-seed bit-vectors `fbBits cth` for Hop 0 → 1. -/
  fbBits : T.CtHash → BitVec m
  /-- Classical incoming viewing key `ivk_c` handed to the adversary. -/
  ivkC : T.ClassicalIvk
  /-- Challenge classical ephemeral public key `epk*`. -/
  epkStar : T.Epk
  /-- Challenge encapsulation randomness `m*`. -/
  challengeMsg : T.Msg
  /-- Challenge FO randomness bit-vector `r*` programmed into `H_FO(m*, pkh*)` in Game 2. -/
  challengeFoBits : BitVec m
  /-- Challenge public-key hash `pkh*`. -/
  challengePkh : T.PkHash
  /-- Challenge ciphertext hash `cth*`. -/
  challengeCth : T.CtHash
  /-- Challenge note plaintexts `(pt0, pt1)` selected by challenge bit `b`. -/
  pt0 : T.Plaintext
  /-- Second challenge note plaintext `pt1`. -/
  pt1 : T.Plaintext
  /-- Reference challenge ciphertext tuple recorded in `QromIndCcaU12Game.challenge`. -/
  challengeRef : DecapQuery T
  /-- Base 7-oracle bit-vector tables `H_base`. -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  /-- Secret-free compressed `H_FO` database snapshot used by `simDecapU12FromDB` in Game 2–4. -/
  simDb : DB (T.Msg × T.PkHash) m
  /-- Candidate message list scanned by `simDecapU12FromDB`. -/
  simMsgs : List T.Msg
  /-- Key-generation `M`-block MLWR configuration for the shared secret `s`. -/
  keyCfg : MLWRConfig Secret Matrix Sample
  /-- Ephemeral `1`-block MLWR configuration for challenge ciphertext `ct*_X`. -/
  encCfg : MLWRConfig EncSecret (Matrix × Sample) (CtU × CtMask)
  /-- Deterministic map assembling a diversified public key `pk_d` from one MLWR block `(A, b)`. -/
  pkFromMlwr : Matrix × Sample → T.Pk
  /-- Deterministic map assembling a KEM ciphertext `ct_X` from one encryption MLWR block. -/
  ctFromMlwr : CtU × CtMask → T.Ct

namespace InteractiveXiphosEnv

variable {T : XiphosTypes} {Secret EncSecret Matrix Sample CtU CtMask : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  {M m : ℕ}

/-- Assemble `PublicView T M` from an `M`-block key MLWR instance, a `1`-block ciphertext MLWR
instance, and an enclosing AEAD ciphertext `cEnc`. -/
def viewOf (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (instK : MLWRInstance Matrix Sample M)
    (instC : MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)
    (cEnc : T.AeadCt) : PublicView T M where
  diversifiers := E.diversifiers
  pubKeys := fun j => E.pkFromMlwr (instK.1 j, instK.2 j)
  ivkC := E.ivkC
  challenge := ⟨E.epkStar, cEnc, E.ctFromMlwr (instC.2 0)⟩

/-- Independent diversified matrix-seed function `rhoIndep d := codec.toSeed (rhoBits d)`. -/
def rhoIndep (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (d : T.Div) : T.Seed :=
  E.codec.toSeed (E.rhoBits d)

/-- `H_div` table reprogrammed on hidden prefix `mat_seed` to `rhoBits`. -/
def divOracleG (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (ms : T.Seed) (p : T.Seed × T.Div) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms then E.rhoBits p.2 else E.baseTables .H_div p

/-- `H_fb` table reprogrammed on hidden prefix `z` to `fbBits`. -/
def fbOracleG (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (z : T.Seed) (p : T.Seed × T.CtHash) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = z then E.fbBits p.2 else E.baseTables .H_fb p

/-- `H_KDF` table reprogrammed on hidden third coordinate `ss*` to `aeadKeyToBits k*`. -/
def kdfOracleG (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (kStar : T.AeadKey) (ss : T.SharedSecret)
    (t : T.ClassicalSS × T.Epk × T.SharedSecret) : BitVec m :=
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  if t.2.2 = ss then E.aeadKeyToBits kStar else E.baseTables .H_KDF t

/-- `H_FO` table reprogrammed at `(m*, pkh*) ↦ r*`. -/
def foOracleG (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (p : T.Msg × T.PkHash) : BitVec m :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  if p.1 = E.challengeMsg ∧ p.2 = E.challengePkh then E.challengeFoBits else E.baseTables .H_FO p

/-- `H_ss` table reprogrammed at `(m*, cth*) ↦ ss*`. -/
def ssOracleG (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (ss : T.SharedSecret) (p : T.Msg × T.CtHash) : BitVec m :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.CtHash := T.decEqCtHash
  if p.1 = E.challengeMsg ∧ p.2 = E.challengeCth then E.ssToBits ss else E.baseTables .H_ss p

/-- Multi-oracle tables for **Game 2** (with `(r*, ss*, k*)` programmed into `H_FO`, `H_ss`, and
`H_KDF`, while `H_div` and `H_fb` are independent base tables). -/
def game2Tables (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (kStar : T.AeadKey) (ss : T.SharedSecret) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_FO => E.foOracleG
  | .H_ss => E.ssOracleG ss
  | .H_KDF => E.kdfOracleG kStar ss
  | .H_div => E.baseTables .H_div
  | .H_ct => E.baseTables .H_ct
  | .H_fb => E.baseTables .H_fb
  | .H_pk => E.baseTables .H_pk

/-- Multi-oracle tables for **Game 2.5** (`k*` programmed into `H_KDF` on fiber `ss*`, while
`H_FO` and `H_ss` are unprogrammed base tables). -/
def game25Tables (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (kStar : T.AeadKey) (ss : T.SharedSecret) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) :=
  mergeTables .H_KDF (dropOracle E.baseTables .H_KDF) (E.kdfOracleG kStar ss)

/-- Multi-oracle tables for **Game 0** (`mat_seed` programmed into `H_div` and `z` programmed into
`H_fb` on top of `game2Tables`). -/
def game0Tables (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (kStar : T.AeadKey) (ss : T.SharedSecret) (ms z : T.Seed) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => E.divOracleG ms
  | .H_fb => E.fbOracleG z
  | .H_FO => E.foOracleG
  | .H_ss => E.ssOracleG ss
  | .H_KDF => E.kdfOracleG kStar ss
  | .H_ct => E.baseTables .H_ct
  | .H_pk => E.baseTables .H_pk

/-- Multi-oracle tables for **Game Mid** (`z` programmed into `H_fb`, `H_div` unprogrammed). -/
def gameMidTables (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (kStar : T.AeadKey) (ss : T.SharedSecret) (z : T.Seed) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_fb => E.fbOracleG z
  | .H_FO => E.foOracleG
  | .H_ss => E.ssOracleG ss
  | .H_KDF => E.kdfOracleG kStar ss
  | .H_div => E.baseTables .H_div
  | .H_ct => E.baseTables .H_ct
  | .H_pk => E.baseTables .H_pk

/-- Real guarded `O_Dec^{U12}` classical decryption oracle for Game 0 / Game 1 (using `s` and
`rhoIndep`, independent of `H_div` and `H_fb`). -/
def realDecapOracle (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (kStar : T.AeadKey) (ss : T.SharedSecret) (pv : PublicView T M) :
    DecapQuery T → U12Outcome T.Note :=
  decapU12Oracle E.alg E.secretVec E.rhoIndep E.ivkC pv.challenge
    (E.codec.toTables (E.game2Tables kStar ss))

/-- Secret-free guarded compressed-database `O_Dec^{U12}` simulator for Game 2–4 (**zero access
to `s`**). Uses `E.baseTables` so it is independent of the reprogrammed challenge fibers in
Hop 2 → 3 and Hop 3 → 4. -/
def simDecapOracle (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (pv : PublicView T M) : DecapQuery T → U12Outcome T.Note :=
  fun q =>
    if q = pv.challenge then .botStage1
    else simDecapU12FromDB E.alg E.codec.toFoRand
      (fun j => (pv.diversifiers j, pv.pubKeys j)) E.ivkC
      (E.codec.toTables E.baseTables) E.simDb E.simMsgs q

/-- Joint distribution over `(instK, instC, kStar)` for Games 0–3 (real `M`-block key MLWR,
real `1`-block ciphertext MLWR, fresh uniform AEAD key `k*`). -/
noncomputable def gameRealSampleDist
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m) :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (mlwrRealDist E.keyCfg M).bind fun instK =>
    (mlwrRealDist E.encCfg 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

/-- Joint distribution over `(instK, instC, kStar)` for Game 3.5 (uniform `M` keys, real `1`-block
ciphertext MLWR, fresh uniform AEAD key `k*`). -/
noncomputable def gameUnifKeysSampleDist
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m) :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (mlwrUniformDist Matrix Sample M).bind fun instK =>
    (mlwrRealDist E.encCfg 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

/-- Joint distribution over `(instK, instC, kStar)` for Game 4 (uniform `M` keys, uniform `ct*_X`,
fresh uniform AEAD key `k*`). -/
noncomputable def game4SampleDist
    (_E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m) :
    PMF (MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (mlwrUniformDist Matrix Sample M).bind fun instK =>
    (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun instC =>
      (uniform T.AeadKey).map fun kStar => (instK, instC, kStar)

/-- **Game 0 acceptance probability** of the single interactive 7-oracle adversary `A` on challenge
bit `b` (real `H_div(mat_seed, ·)`, real `H_fb(z, ·)`, real `O_Dec^{U12}` using `s`, coupled
`(r*, ss*, k*)`, real `M` keys, real `ct*_X`, classical `ivk_c` exposed). -/
noncomputable def probGame0 {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        (∑ z : T.Seed,
          (∑ ms : T.Seed,
            let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
            interactiveProb (A.toInteractiveQAlg pv) (E.game0Tables s.2.2 ss ms z)
              (fun _ => E.realDecapOracle s.2.2 ss pv)) /
          (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **Game Mid acceptance probability** (intermediate in Hop 0 → 1: `H_div(mat_seed, ·)` decoupled,
`H_fb(z, ·)` still coupled). -/
noncomputable def probMid {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        (∑ z : T.Seed,
          let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
          interactiveProb (A.toInteractiveQAlg pv) (E.gameMidTables s.2.2 ss z)
            (fun _ => E.realDecapOracle s.2.2 ss pv)) /
        (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **Game 1 acceptance probability** (`mat_seed` and `z` both decoupled from `H_div` and `H_fb`,
real `O_Dec^{U12}` using `s`). -/
noncomputable def probGame1 {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
          (fun _ => E.realDecapOracle s.2.2 ss pv)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **Game 2 acceptance probability** (secret-free `simDecapOracle` with zero access to `s`,
`(r*, ss*, k*)` still coupled to `H_FO`, `H_ss`, `H_KDF`). -/
noncomputable def probGame2 {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
          (fun _ => E.simDecapOracle pv)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **Game 2.5 acceptance probability** (intermediate in Hop 2 → 3: `(r*, ss*)` decoupled from
`H_FO` and `H_ss`, `k*` still coupled to `H_KDF` on fiber `ss*`). -/
noncomputable def probGame25 {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv) (E.game25Tables s.2.2 ss)
          (fun _ => E.simDecapOracle pv)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- **Game 3 acceptance probability** (`(r*, ss*, k*)` all decoupled from random oracles,
secret-free `simDecapOracle`, real `M` keys and real `ct*_X`). -/
noncomputable def probGame3 {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameRealSampleDist s).toReal *
      (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
       interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))

/-- **Game 3.5 acceptance probability** (intermediate in Hop 3 → 4: uniform `M` keys, real `ct*_X`). -/
noncomputable def probUnifKeys {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.gameUnifKeysSampleDist s).toReal *
      (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
       interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))

/-- **Game 4 acceptance probability** (uniform `M` keys, uniform `ct*_X`, fresh uniform `k*`,
secret-free `simDecapOracle`). -/
noncomputable def probGame4 {qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑ s : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
    (E.game4SampleDist s).toReal *
      (let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
       interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))

end InteractiveXiphosEnv

/-! ## Direct construction of `QromGame01Data` from ONE `InteractiveXiphosQAdv` -/

/-- **Direct construction of `QromGame01Data` from ONE `InteractiveXiphosQAdv` (zero unproved
assumptions).** Uses `projectToSingleOracle` on `.H_div` and `.H_fb` together with
`pmf_expect_abs_le_exists_max` and `abs_avg_le_exists_max` to discharge `hDivStep` and `hFbStep`. -/
noncomputable def buildQromGame01Data {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    QromGame01Data (T := T) (m := m) (qDiv := A.qRO .H_div) (qFb := A.qRO .H_fb)
      (Z_div := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_div)
      (Z_fb := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_fb) := by
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Nonempty T.Seed := T.nonemptySeed
  letI : DecidableEq T.Seed := T.decEqSeed
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  -- Extract maximizing `(s_div, ss_div, z_div)` for the `H_div` hop via finite averaging.
  let divGap :
      (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
      T.SharedSecret → T.Seed → ℝ := fun s ss z =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ ms : T.Seed,
        interactiveProb (A.toInteractiveQAlg pv) (E.game0Tables s.2.2 ss ms z)
          (fun _ => E.realDecapOracle s.2.2 ss pv)) /
      (Fintype.card T.Seed : ℝ)) -
    interactiveProb (A.toInteractiveQAlg pv) (E.gameMidTables s.2.2 ss z)
      (fun _ => E.realDecapOracle s.2.2 ss pv)
  have hdiv_exists :
      ∃ p : (MLWRInstance Matrix Sample M ×
          MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ×
          T.SharedSecret × T.Seed,
        |E.probGame0 A b - E.probMid A b| ≤ |divGap p.1 p.2.1 p.2.2| := by
    have hdiff : E.probGame0 A b - E.probMid A b =
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret,
            (∑ z : T.Seed, divGap s ss z) / (Fintype.card T.Seed : ℝ)) /
            (Fintype.card T.SharedSecret : ℝ)) := by
      unfold InteractiveXiphosEnv.probGame0 InteractiveXiphosEnv.probMid
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
      congr 2
      refine Finset.sum_congr rfl fun ss _ => ?_
      rw [← sub_div, ← Finset.sum_sub_distrib]
    obtain ⟨s₀, hs₀⟩ := pmf_expect_abs_le_exists_max E.gameRealSampleDist
      (fun s => (∑ ss : T.SharedSecret,
        (∑ z : T.Seed, divGap s ss z) / (Fintype.card T.Seed : ℝ)) /
        (Fintype.card T.SharedSecret : ℝ))
    obtain ⟨ss₀, hss₀⟩ := abs_avg_le_exists_max
      (fun ss : T.SharedSecret => (∑ z : T.Seed, divGap s₀ ss z) / (Fintype.card T.Seed : ℝ))
    obtain ⟨z₀, hz₀⟩ := abs_avg_le_exists_max (fun z : T.Seed => divGap s₀ ss₀ z)
    refine ⟨(s₀, ss₀, z₀), ?_⟩
    rw [hdiff]
    exact hs₀.trans (hss₀.trans hz₀)
  let pDiv := Classical.choose hdiv_exists
  have hpDiv := Classical.choose_spec hdiv_exists
  let pvDiv := E.viewOf pDiv.1.1 pDiv.1.2.1
    (E.alg.aeadEncrypt pDiv.1.2.2 (if b then E.pt1 else E.pt0))
  let HrestDiv := dropOracle (E.gameMidTables pDiv.1.2.2 pDiv.2.1 pDiv.2.2) .H_div
  let OdecDiv : Fin qD → DecapQuery T → U12Outcome T.Note :=
    fun _ => E.realDecapOracle pDiv.1.2.2 pDiv.2.1 pvDiv
  -- Extract maximizing `(s_fb, ss_fb)` for the `H_fb` hop via finite averaging.
  let fbGap :
      (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
      T.SharedSecret → ℝ := fun s ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ z : T.Seed,
        interactiveProb (A.toInteractiveQAlg pv) (E.gameMidTables s.2.2 ss z)
          (fun _ => E.realDecapOracle s.2.2 ss pv)) /
      (Fintype.card T.Seed : ℝ)) -
    interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
      (fun _ => E.realDecapOracle s.2.2 ss pv)
  have hfb_exists :
      ∃ p : (MLWRInstance Matrix Sample M ×
          MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ×
          T.SharedSecret,
        |E.probMid A b - E.probGame1 A b| ≤ |fbGap p.1 p.2| := by
    have hdiff : E.probMid A b - E.probGame1 A b =
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret, fbGap s ss) / (Fintype.card T.SharedSecret : ℝ)) := by
      unfold InteractiveXiphosEnv.probMid InteractiveXiphosEnv.probGame1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    obtain ⟨s₀, hs₀⟩ := pmf_expect_abs_le_exists_max E.gameRealSampleDist
      (fun s => (∑ ss : T.SharedSecret, fbGap s ss) / (Fintype.card T.SharedSecret : ℝ))
    obtain ⟨ss₀, hss₀⟩ := abs_avg_le_exists_max (fun ss : T.SharedSecret => fbGap s₀ ss)
    refine ⟨(s₀, ss₀), ?_⟩
    rw [hdiff]
    exact hs₀.trans hss₀
  let pFb := Classical.choose hfb_exists
  have hpFb := Classical.choose_spec hfb_exists
  let pvFb := E.viewOf pFb.1.1 pFb.1.2.1
    (E.alg.aeadEncrypt pFb.1.2.2 (if b then E.pt1 else E.pt0))
  let HrestFb := dropOracle (E.game2Tables pFb.1.2.2 pFb.2) .H_fb
  let OdecFb : Fin qD → DecapQuery T → U12Outcome T.Note :=
    fun _ => E.realDecapOracle pFb.1.2.2 pFb.2 pvFb
  exact
    { probGame0 := E.probGame0 A b
      probMid := E.probMid A b
      probGame1 := E.probGame1 A b
      divAlg := projectToSingleOracle (A.toInteractiveQAlg pvDiv) .H_div HrestDiv OdecDiv
      divOracleG := E.divOracleG
      divOracleH := E.baseTables .H_div
      divAgree := fun ms p hp => by simp [InteractiveXiphosEnv.divOracleG, hp]
      divProj := projectOutProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv
      divProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv
      hDivStep := by
        refine hpDiv.trans (le_of_eq ?_)
        congr 1
        have h1 : ∀ ms : T.Seed,
            mergeTables .H_div HrestDiv (E.divOracleG ms) =
              E.game0Tables pDiv.1.2.2 pDiv.2.1 ms pDiv.2.2 := by
          intro ms; funext i
          cases i <;> simp [mergeTables, HrestDiv, dropOracle,
            InteractiveXiphosEnv.game0Tables, InteractiveXiphosEnv.gameMidTables]
        have h2 :
            mergeTables .H_div HrestDiv (E.baseTables .H_div) =
              E.gameMidTables pDiv.1.2.2 pDiv.2.1 pDiv.2.2 := by
          funext i
          cases i <;> simp [mergeTables, HrestDiv, dropOracle, InteractiveXiphosEnv.gameMidTables]
        have hm1 : ∀ ms : T.Seed,
            measProb (projectOutProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv)
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg pvDiv) .H_div HrestDiv OdecDiv)
                (E.divOracleG ms)) =
            interactiveProb (A.toInteractiveQAlg pvDiv)
              (E.game0Tables pDiv.1.2.2 pDiv.2.1 ms pDiv.2.2) OdecDiv := fun ms => by
          rw [measProb_projectToSingleOracle_eq_interactiveProb, h1 ms]
        have hm2 :
            measProb (projectOutProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv)
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg pvDiv) .H_div HrestDiv OdecDiv)
                (E.baseTables .H_div)) =
            interactiveProb (A.toInteractiveQAlg pvDiv)
              (E.gameMidTables pDiv.1.2.2 pDiv.2.1 pDiv.2.2) OdecDiv := by
          rw [measProb_projectToSingleOracle_eq_interactiveProb, h2]
        have hsum :
            (∑ ms : T.Seed,
              interactiveProb (A.toInteractiveQAlg pvDiv)
                (E.game0Tables pDiv.1.2.2 pDiv.2.1 ms pDiv.2.2) OdecDiv) =
            ∑ ms : T.Seed,
              measProb (projectOutProj (A.toInteractiveQAlg pvDiv) .H_div OdecDiv)
                (runQAlgBitVec
                  (projectToSingleOracle (A.toInteractiveQAlg pvDiv) .H_div HrestDiv OdecDiv)
                  (E.divOracleG ms)) :=
          Finset.sum_congr rfl fun ms _ => (hm1 ms).symm
        change ((∑ ms : T.Seed,
              interactiveProb (A.toInteractiveQAlg pvDiv)
                (E.game0Tables pDiv.1.2.2 pDiv.2.1 ms pDiv.2.2) OdecDiv) /
            (Fintype.card T.Seed : ℝ)) -
          interactiveProb (A.toInteractiveQAlg pvDiv)
            (E.gameMidTables pDiv.1.2.2 pDiv.2.1 pDiv.2.2) OdecDiv = _
        rw [hsum, ← hm2]
        rfl
      fbAlg := projectToSingleOracle (A.toInteractiveQAlg pvFb) .H_fb HrestFb OdecFb
      fbOracleG := E.fbOracleG
      fbOracleH := E.baseTables .H_fb
      fbAgree := fun z p hp => by simp [InteractiveXiphosEnv.fbOracleG, hp]
      fbProj := projectOutProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb
      fbProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb
      hFbStep := by
        refine hpFb.trans (le_of_eq ?_)
        congr 1
        have h1 : ∀ z : T.Seed,
            mergeTables .H_fb HrestFb (E.fbOracleG z) =
              E.gameMidTables pFb.1.2.2 pFb.2 z := by
          intro z; funext i
          cases i <;> simp [mergeTables, HrestFb, dropOracle,
            InteractiveXiphosEnv.gameMidTables, InteractiveXiphosEnv.game2Tables]
        have h2 :
            mergeTables .H_fb HrestFb (E.baseTables .H_fb) =
              E.game2Tables pFb.1.2.2 pFb.2 := by
          funext i
          cases i <;> simp [mergeTables, HrestFb, dropOracle, InteractiveXiphosEnv.game2Tables]
        have hm1 : ∀ z : T.Seed,
            measProb (projectOutProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb)
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg pvFb) .H_fb HrestFb OdecFb)
                (E.fbOracleG z)) =
            interactiveProb (A.toInteractiveQAlg pvFb)
              (E.gameMidTables pFb.1.2.2 pFb.2 z) OdecFb := fun z => by
          rw [measProb_projectToSingleOracle_eq_interactiveProb, h1 z]
        have hm2 :
            measProb (projectOutProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb)
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg pvFb) .H_fb HrestFb OdecFb)
                (E.baseTables .H_fb)) =
            interactiveProb (A.toInteractiveQAlg pvFb)
              (E.game2Tables pFb.1.2.2 pFb.2) OdecFb := by
          rw [measProb_projectToSingleOracle_eq_interactiveProb, h2]
        have hsum :
            (∑ z : T.Seed,
              interactiveProb (A.toInteractiveQAlg pvFb)
                (E.gameMidTables pFb.1.2.2 pFb.2 z) OdecFb) =
            ∑ z : T.Seed,
              measProb (projectOutProj (A.toInteractiveQAlg pvFb) .H_fb OdecFb)
                (runQAlgBitVec
                  (projectToSingleOracle (A.toInteractiveQAlg pvFb) .H_fb HrestFb OdecFb)
                  (E.fbOracleG z)) :=
          Finset.sum_congr rfl fun z _ => (hm1 z).symm
        change ((∑ z : T.Seed,
              interactiveProb (A.toInteractiveQAlg pvFb)
                (E.gameMidTables pFb.1.2.2 pFb.2 z) OdecFb) /
            (Fintype.card T.Seed : ℝ)) -
          interactiveProb (A.toInteractiveQAlg pvFb)
            (E.game2Tables pFb.1.2.2 pFb.2) OdecFb = _
        rw [hsum, ← hm2]
        rfl }

/-- Boundary projection equations for `buildQromGame01Data`. -/
theorem buildQromGame01Data_wire {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    (buildQromGame01Data E A b).probGame0 = E.probGame0 A b ∧
      (buildQromGame01Data E A b).probGame1 = E.probGame1 A b := by
  unfold buildQromGame01Data
  exact ⟨rfl, rfl⟩

/-! ## Interactive Hop 1 → 2 lifting: Zhandry collisions, DFMS22 extraction, and `qD`-round telescoping -/

/-- **Interactive 7-Oracle Zhandry `H_ct` and `H_pk` Collision Bound.** For any public view `pv`
and classical decryption oracle `O_dec` (independent of `H_ct` / `H_pk`), compressing `H_ct` and
`H_pk` in `InteractiveXiphosQAdv` yields collision probabilities bounded by
`qromCollBound (A.qRO .H_ct) m` and `qromCollBound (A.qRO .H_pk) m`. -/
theorem interactive_hct_hpk_collision_prob_le {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (O_ct : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct →
      Fin qD → DecapQuery T → U12Outcome T.Note)
    (O_pk : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk →
      Fin qD → DecapQuery T → U12Outcome T.Note) :
    let _ : DecidableEq T.Ct := T.decEqCt
    let _ : DecidableEq T.Pk := T.decEqPk
    ((∑ H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct,
        measProb dbCollisionProj
          (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg pv) .H_ct H_rest (O_ct H_rest)))) /
      (Fintype.card (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct) : ℝ) ≤
      qromCollBound (A.qRO .H_ct) m) ∧
    ((∑ H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk,
        measProb dbCollisionProj
          (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg pv) .H_pk H_rest (O_pk H_rest)))) /
      (Fintype.card (OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk) : ℝ) ≤
      qromCollBound (A.qRO .H_pk) m) := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Pk := T.decEqPk
  exact ⟨multi_comp_collision_lift_prob_le (A.toInteractiveQAlg pv) .H_ct O_ct,
    multi_comp_collision_lift_prob_le (A.toInteractiveQAlg pv) .H_pk O_pk⟩

/-- **Interactive 7-Oracle DFMS22 Straight-Line `H_FO` Extraction Disturbance.** At any classical
decryption round `start ≤ qD` of `InteractiveXiphosQAdv`, measuring the compressed `H_FO` database
projector `dbRelProj (foEncRel ... ct)` disturbs the remaining interactive suffix (with `q₂`
remaining `H_FO` queries) by at most `8 * q₂ * 2 ^ (-γ / 2)` under `H_pk` injectivity and
`γ`-spreadness. -/
theorem interactive_fo_extract_disturbance_error_bound {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD γ : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (start : ℕ) (hstart : start ≤ qD)
    (ψ : QState ((T.Msg × T.PkHash) × BitVec m ×
      ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_FO ×
      DB (T.Msg × T.PkHash) m)) :
    let _ : Fintype T.Msg := T.fintypeMsg
    let _ : Fintype T.PkHash := T.fintypePkHash
    let _ : DecidableEq T.Msg := T.decEqMsg
    let _ : DecidableEq T.PkHash := T.decEqPkHash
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
  dsimp only
  have hfib := foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread
  have hbase := multi_comp_extract_lift_prob_le (A.toInteractiveQAlg pv) .H_FO H_rest O_dec
    start hstart (foEncRel alg toFoRand pubKeys pubPkh ct) Γ hfib hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
    calc
      Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ))
          ≤ Real.sqrt (((2 : ℝ) ^ γ)⁻¹) := Real.sqrt_le_sqrt hγ
      _ = (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := Real.sqrt_inv ((2 : ℝ) ^ γ)
  exact hbase.trans (by gcongr)

/-- **Interactive `qD`-Round Adaptive Classical-Oracle U-12 Break Bound.** Switching all `qD`
classical `O_Dec^{U12}` rounds of `InteractiveXiphosQAdv` from real `decapU12Oracle` (using `s`)
to secret-free `simDecapU12FromDB` (zero access to `s`) changes `interactiveProb` by at most the
`qD`-round sum of probabilities that the adversary queries a ciphertext `q ≠ pv.challenge`
producing a non-fabricable `QromClosureFoBreak` (computed by `closureFoSimReduction`). -/
theorem interactive_u12_multi_round_break_prob_le {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (alg : XiphosAlg T) (codec : XiphosOracleCodec T m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (ivkC : T.ClassicalIvk)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (D_FO : DB (T.Msg × T.PkHash) m)
    (hcons : ∀ x rBits, D_FO x = some rBits → codec.toFoRand rBits = codec.toTables H .H_FO x)
    (msgs : List T.Msg)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (Bad : DecapQuery T → Prop) [DecidablePred Bad]
    (hBad : ∀ q : DecapQuery T,
      Nonempty (QromClosureFoBreak alg s rhoOf pubKeys ivkC (codec.toTables H) D_FO msgs q) →
      Bad q) :
    let O_real := decapU12Oracle alg s rhoOf ivkC pv.challenge (codec.toTables H)
    let O_sim := fun q : DecapQuery T =>
      if q = pv.challenge then .botStage1
      else simDecapU12FromDB alg codec.toFoRand pubKeys ivkC (codec.toTables H) D_FO msgs q
    |interactiveProb (A.toInteractiveQAlg pv) H (fun _ => O_real) -
      interactiveProb (A.toInteractiveQAlg pv) H (fun _ => O_sim)| ≤
      ∑ r : Fin qD,
        roundEventProb (A.toInteractiveQAlg pv) H
          (hybridClassicalOracle O_real O_sim r.castSucc) Bad r := by
  refine multi_round_bad_event_prob_le (A.toInteractiveQAlg pv) H _ _ Bad ?_
  intro q hne
  by_cases hch : q = pv.challenge
  · exfalso; apply hne; simp [decapU12Oracle, hch]
  · have hne' : decapU12With alg s rhoOf ivkC (codec.toTables H) q ≠
        simDecapU12FromDB alg codec.toFoRand pubKeys ivkC (codec.toTables H) D_FO msgs q := by
      simpa [decapU12Oracle, hch] using hne
    exact hBad q ⟨closureFoSimReduction alg codec.toFoRand s rhoOf pubKeys hpub ivkC
      (codec.toTables H) D_FO hcons msgs q hne'⟩

/-- **Explicit residual interactive Hop 1 → 2 bridge (`InteractiveClosureFoBridge`).**
Connects the concrete `InteractiveXiphosQAdv` Game 1 and Game 2 probabilities across the three
HHM22 + DFMS22 hybrid stages (`probNoColl`, `probExt`), using `projectToSingleOracle` to
construct `ctCollAlg` and `pkCollAlg` directly from `A` while explicitly stating the per-bit
collision-exclusion, multi-round DFMS22 extraction/`γ`-spread/AEAD-forgery, and multi-round
HHM22 `M-FFP-NG` bridge hypotheses. -/
structure InteractiveClosureFoBridge {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W] (Z_ffp : Type) [Fintype Z_ffp]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (γ : ℕ) (ε_ik aeadForge : ℝ) where
  /-- Intermediate acceptance probability after excluding `H_ct` and `H_pk` collisions. -/
  probNoColl : Bool → ℝ
  /-- Intermediate acceptance probability after compressed-database `H_FO` online extraction. -/
  probExt : Bool → ℝ
  /-- Reference public view for `ctCollAlg` projection. -/
  ctView : Bool → PublicView T M
  /-- Fixed non-`H_ct` oracle tables for `ctCollAlg` projection. -/
  ctRest : Bool → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_ct
  /-- Fixed classical oracle for `ctCollAlg` projection. -/
  ctDecap : Bool → Fin qD → DecapQuery T → U12Outcome T.Note
  /-- Reference public view for `pkCollAlg` projection. -/
  pkView : Bool → PublicView T M
  /-- Fixed non-`H_pk` oracle tables for `pkCollAlg` projection. -/
  pkRest : Bool → OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_pk
  /-- Fixed classical oracle for `pkCollAlg` projection. -/
  pkDecap : Bool → Fin qD → DecapQuery T → U12Outcome T.Note
  /-- `M-FFP-NG` adversary extracted from real-vs-simulated `O_Dec^{U12}` discrepancies. -/
  ffpAdv : Bool → MFfpNgAdversary T M m Z_ffp (A.qRO .H_FO)
  /-- Hybrid 1 (collision exclusion): bounded by the compressed-oracle collision probabilities of
  the `projectToSingleOracle` projections on `.H_ct` and `.H_pk` (discharged downstream by
  `CompressedOracle.qrom_collision_prob_le`). -/
  hCollStep : ∀ b,
    let _ : DecidableEq T.Ct := T.decEqCt
    let _ : DecidableEq T.Pk := T.decEqPk
    |E.probGame1 A b - probNoColl b| ≤
      measProb dbCollisionProj
        (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg (ctView b)) .H_ct
          (ctRest b) (ctDecap b))) +
      measProb dbCollisionProj
        (runCompAlg (projectToSingleOracle (A.toInteractiveQAlg (pkView b)) .H_pk
          (pkRest b) (pkDecap b)))
  /-- Hybrid 2 (multi-round DFMS22 extraction + `γ`-spread + key-independent error + AEAD). -/
  hExtStep : ∀ b, |probNoColl b - probExt b| ≤
    ε_ik + gammaSpreadError qD (A.qRO .H_FO) γ + aeadForge
  /-- Hybrid 3 (multi-round HHM22 `M-FFP-NG` bound across `qD + 1` points). -/
  hFfpStep : ∀ b, |probExt b - E.probGame2 A b| ≤
    2 * ((qD : ℝ) + 1) *
      mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC (ffpAdv b)

/-- Construct `QromClosureFoHybrid` directly from `InteractiveXiphosQAdv` and
`InteractiveClosureFoBridge` (with `ctCollAlg` and `pkCollAlg` built by `projectToSingleOracle`). -/
noncomputable def buildQromClosureFoHybrid {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge) (b : Bool) :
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
  ctCollAlg := projectToSingleOracle (A.toInteractiveQAlg (B.ctView b)) .H_ct
    (B.ctRest b) (B.ctDecap b)
  pkCollAlg := projectToSingleOracle (A.toInteractiveQAlg (B.pkView b)) .H_pk
    (B.pkRest b) (B.pkDecap b)
  ffpAdv := B.ffpAdv b
  hCollStep := B.hCollStep b
  hExtStep := B.hExtStep b
  hFfpStep := B.hFfpStep b

/-! ## Direct construction of `QromGame23Data` from ONE `InteractiveXiphosQAdv` -/

/-- **Direct construction of `QromGame23Data` from ONE `InteractiveXiphosQAdv` (zero unproved
assumptions).** Uses `projectToTwoOracles` on `(.H_FO, .H_ss)` (`qOw = A.qRO .H_FO + A.qRO .H_ss`)
for the semi-classical O2H step and `projectToSingleOracle` on `.H_KDF` for the hidden-`ss*_X`
fiber step, discharging both `hOwStep` and `hKdfStep`. -/
noncomputable def buildQromGame23Data {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    QromGame23Data (T := T) (m := m) (qOw := A.qRO .H_FO + A.qRO .H_ss) (qKdf := A.qRO .H_KDF)
      (X_ow := (T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash))
      (Z_ow := PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)
      (Z_kdf := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) := by
  letI : Fintype T.Msg := T.fintypeMsg
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : Fintype T.PkHash := T.fintypePkHash
  letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : Fintype T.CtHash := T.fintypeCtHash
  letI : DecidableEq T.CtHash := T.decEqCtHash
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Nonempty T.SharedSecret := T.nonemptySharedSecret
  letI : DecidableEq T.SharedSecret := T.decEqSharedSecret
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  -- 1. Extract maximizing `(s_ow, ss_ow)` for Game 2 → Game 2.5 (`H_FO` + `H_ss`).
  let owGap :
      (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) →
      T.SharedSecret → ℝ := fun s ss =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) (E.game2Tables s.2.2 ss)
      (fun _ => E.simDecapOracle pv) -
    interactiveProb (A.toInteractiveQAlg pv) (E.game25Tables s.2.2 ss)
      (fun _ => E.simDecapOracle pv)
  have how_exists :
      ∃ p : (MLWRInstance Matrix Sample M ×
          MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) ×
          T.SharedSecret,
        |E.probGame2 A b - E.probGame25 A b| ≤ |owGap p.1 p.2| := by
    have hdiff : E.probGame2 A b - E.probGame25 A b =
        ∑ s, (E.gameRealSampleDist s).toReal *
          ((∑ ss : T.SharedSecret, owGap s ss) / (Fintype.card T.SharedSecret : ℝ)) := by
      unfold InteractiveXiphosEnv.probGame2 InteractiveXiphosEnv.probGame25
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    obtain ⟨s₀, hs₀⟩ := pmf_expect_abs_le_exists_max E.gameRealSampleDist
      (fun s => (∑ ss : T.SharedSecret, owGap s ss) / (Fintype.card T.SharedSecret : ℝ))
    obtain ⟨ss₀, hss₀⟩ := abs_avg_le_exists_max (fun ss : T.SharedSecret => owGap s₀ ss)
    refine ⟨(s₀, ss₀), ?_⟩
    rw [hdiff]
    exact hs₀.trans hss₀
  let pOw := Classical.choose how_exists
  have hpOw := Classical.choose_spec how_exists
  let pvOw := E.viewOf pOw.1.1 pOw.1.2.1
    (E.alg.aeadEncrypt pOw.1.2.2 (if b then E.pt1 else E.pt0))
  let HrestOw := dropOracle2 (E.game25Tables pOw.1.2.2 pOw.2) .H_FO .H_ss
  let OdecOw : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.simDecapOracle pvOw
  let hneOw : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
  let owSet : Set ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) :=
    {x | Sum.elim Prod.fst Prod.fst x = E.challengeMsg}
  -- 2. Extract maximizing `s_kdf` for Game 2.5 → Game 3 (`H_KDF`).
  let kdfGap :
      (MLWRInstance Matrix Sample M ×
        MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey) → ℝ := fun s =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    ((∑ ss : T.SharedSecret,
        interactiveProb (A.toInteractiveQAlg pv) (E.game25Tables s.2.2 ss)
          (fun _ => E.simDecapOracle pv)) /
      (Fintype.card T.SharedSecret : ℝ)) -
    interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv)
  have hkdf_exists :
      ∃ s : MLWRInstance Matrix Sample M ×
          MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey,
        |E.probGame25 A b - E.probGame3 A b| ≤ |kdfGap s| := by
    have hdiff : E.probGame25 A b - E.probGame3 A b =
        ∑ s, (E.gameRealSampleDist s).toReal * kdfGap s := by
      unfold InteractiveXiphosEnv.probGame25 InteractiveXiphosEnv.probGame3
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_sub]
    obtain ⟨s₀, hs₀⟩ := pmf_expect_abs_le_exists_max E.gameRealSampleDist kdfGap
    refine ⟨s₀, ?_⟩
    rw [hdiff]
    exact hs₀
  let sKdf := Classical.choose hkdf_exists
  have hsKdf := Classical.choose_spec hkdf_exists
  let pvKdf := E.viewOf sKdf.1 sKdf.2.1
    (E.alg.aeadEncrypt sKdf.2.2 (if b then E.pt1 else E.pt0))
  let HrestKdf := dropOracle E.baseTables .H_KDF
  let OdecKdf : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ => E.simDecapOracle pvKdf
  exact
    { probGame2 := E.probGame2 A b
      probGame25 := E.probGame25 A b
      probGame3 := E.probGame3 A b
      owAlg := projectToTwoOracles (A.toInteractiveQAlg pvOw) hneOw rfl rfl
        (E.challengeMsg, E.challengePkh) HrestOw OdecOw
      owOracleG := Sum.elim E.foOracleG (E.ssOracleG pOw.2)
      owOracleH := Sum.elim (E.baseTables .H_FO) (E.baseTables .H_ss)
      owSet := owSet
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
      hOwStep := by
        refine hpOw.trans (le_of_eq ?_)
        congr 1
        have h1 : mergeTables2 .H_FO .H_ss HrestOw E.foOracleG (E.ssOracleG pOw.2) =
            E.game2Tables pOw.1.2.2 pOw.2 := by
          funext i
          cases i <;> simp [mergeTables2, HrestOw, dropOracle2,
            InteractiveXiphosEnv.game2Tables, InteractiveXiphosEnv.game25Tables, mergeTables,
            dropOracle]
        have h2 : mergeTables2 .H_FO .H_ss HrestOw (E.baseTables .H_FO) (E.baseTables .H_ss) =
            E.game25Tables pOw.1.2.2 pOw.2 := by
          funext i
          cases i <;> simp [mergeTables2, HrestOw, dropOracle2,
            InteractiveXiphosEnv.game25Tables, mergeTables, dropOracle]
        have hm1 :
            measProb (projectTwoOutProj (A.toInteractiveQAlg pvOw) .H_FO .H_ss OdecOw)
              (runQAlgBitVec
                (projectToTwoOracles (A.toInteractiveQAlg pvOw) hneOw rfl rfl
                  (E.challengeMsg, E.challengePkh) HrestOw OdecOw)
                (Sum.elim E.foOracleG (E.ssOracleG pOw.2))) =
            interactiveProb (A.toInteractiveQAlg pvOw) (E.game2Tables pOw.1.2.2 pOw.2) OdecOw := by
          have hm := measProb_projectToTwoOracles_eq_interactiveProb (A.toInteractiveQAlg pvOw)
            hneOw rfl rfl (E.challengeMsg, E.challengePkh) HrestOw E.foOracleG (E.ssOracleG pOw.2)
            OdecOw
          rwa [h1] at hm
        have hm2 :
            measProb (projectTwoOutProj (A.toInteractiveQAlg pvOw) .H_FO .H_ss OdecOw)
              (runQAlgBitVec
                (projectToTwoOracles (A.toInteractiveQAlg pvOw) hneOw rfl rfl
                  (E.challengeMsg, E.challengePkh) HrestOw OdecOw)
                (Sum.elim (E.baseTables .H_FO) (E.baseTables .H_ss))) =
            interactiveProb (A.toInteractiveQAlg pvOw) (E.game25Tables pOw.1.2.2 pOw.2) OdecOw := by
          have hm := measProb_projectToTwoOracles_eq_interactiveProb (A.toInteractiveQAlg pvOw)
            hneOw rfl rfl (E.challengeMsg, E.challengePkh) HrestOw
            (E.baseTables .H_FO) (E.baseTables .H_ss) OdecOw
          rwa [h2] at hm
        change interactiveProb (A.toInteractiveQAlg pvOw) (E.game2Tables pOw.1.2.2 pOw.2) OdecOw -
          interactiveProb (A.toInteractiveQAlg pvOw) (E.game25Tables pOw.1.2.2 pOw.2) OdecOw = _
        rw [← hm1, ← hm2]
        rfl
      kdfAlg := projectToSingleOracle (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf
      kdfOracleG := E.kdfOracleG sKdf.2.2
      kdfOracleH := E.baseTables .H_KDF
      kdfAgree := fun ss t ht => by simp [InteractiveXiphosEnv.kdfOracleG, ht]
      kdfProj := projectOutProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf
      kdfProj_isProj := projectOutProj_isProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf
      hKdfStep := by
        refine hsKdf.trans (le_of_eq ?_)
        congr 1
        have h1 : ∀ ss : T.SharedSecret,
            mergeTables .H_KDF HrestKdf (E.kdfOracleG sKdf.2.2 ss) =
              E.game25Tables sKdf.2.2 ss := fun _ => rfl
        have h2 : mergeTables .H_KDF HrestKdf (E.baseTables .H_KDF) = E.baseTables :=
          mergeTables_dropOracle E.baseTables .H_KDF
        have hm1 : ∀ ss : T.SharedSecret,
            measProb (projectOutProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf)
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf)
                (E.kdfOracleG sKdf.2.2 ss)) =
            interactiveProb (A.toInteractiveQAlg pvKdf)
              (E.game25Tables sKdf.2.2 ss) OdecKdf := fun ss => by
          rw [measProb_projectToSingleOracle_eq_interactiveProb, h1 ss]
        have hm2 :
            measProb (projectOutProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf)
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf)
                (E.baseTables .H_KDF)) =
            interactiveProb (A.toInteractiveQAlg pvKdf) E.baseTables OdecKdf := by
          rw [measProb_projectToSingleOracle_eq_interactiveProb, h2]
        have hsum :
            (∑ ss : T.SharedSecret,
              interactiveProb (A.toInteractiveQAlg pvKdf)
                (E.game25Tables sKdf.2.2 ss) OdecKdf) =
            ∑ ss : T.SharedSecret,
              measProb (projectOutProj (A.toInteractiveQAlg pvKdf) .H_KDF OdecKdf)
                (runQAlgBitVec
                  (projectToSingleOracle (A.toInteractiveQAlg pvKdf) .H_KDF HrestKdf OdecKdf)
                  (E.kdfOracleG sKdf.2.2 ss)) :=
          Finset.sum_congr rfl fun ss _ => (hm1 ss).symm
        change ((∑ ss : T.SharedSecret,
              interactiveProb (A.toInteractiveQAlg pvKdf)
                (E.game25Tables sKdf.2.2 ss) OdecKdf) /
            (Fintype.card T.SharedSecret : ℝ)) -
          interactiveProb (A.toInteractiveQAlg pvKdf) E.baseTables OdecKdf = _
        rw [hsum, ← hm2]
        rfl }

/-- Boundary projection equations for `buildQromGame23Data`. -/
theorem buildQromGame23Data_wire {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    (buildQromGame23Data E A b).probGame2 = E.probGame2 A b ∧
      (buildQromGame23Data E A b).probGame3 = E.probGame3 A b := by
  unfold buildQromGame23Data
  exact ⟨rfl, rfl⟩

/-! ## Direct construction of `QromGame34Data` and `AeadIndCpaAdversary` from ONE `InteractiveXiphosQAdv` -/

/-- Helper factoring a nested three-level `PMF.bind` into a flat sample distribution. -/
theorem three_bind_bernoulli_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μα : PMF α) (μβ : PMF β) (μγ : PMF γ) (f : α × β × γ → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ((μα.bind fun a =>
      μβ.bind fun b =>
        μγ.bind fun c => bernoulliPMF (f (a, b, c)) (hf (a, b, c)).1 (hf (a, b, c)).2) true).toReal =
      ∑ x : α × β × γ,
        (((μα.bind fun a => μβ.bind fun b => μγ.map fun c => (a, b, c)) x)).toReal * f x := by
  have hbind :
      (μα.bind fun a =>
        μβ.bind fun b =>
          μγ.bind fun c => bernoulliPMF (f (a, b, c)) (hf (a, b, c)).1 (hf (a, b, c)).2) =
      (μα.bind fun a => μβ.bind fun b => μγ.map fun c => (a, b, c)).bind
        fun x => bernoulliPMF (f x) (hf x).1 (hf x).2 := by
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hbind, pmfBind_bernoulli_true_toReal _ f hf]

/-- **Direct construction of `QromGame34Data` from ONE `InteractiveXiphosQAdv` (zero unproved
assumptions).** Builds the one-shot `M`-block MLWR distinguisher `keysDist` and `1`-block
ciphertext MLWR distinguisher `ctDist` directly via `bernoulliPMF`, discharging both `hKeysStep`
and `hCtStep` with exact equality. -/
noncomputable def buildQromGame34Data {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    QromGame34Data E.keyCfg E.encCfg M := by
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  let f : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey → ℝ := fun s =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv)
  have hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun s =>
    ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  let keysDist : MLWRDistinguisher Matrix Sample M :=
    { run := fun instK =>
        (mlwrRealDist E.encCfg 1).bind fun instC =>
          (uniform T.AeadKey).bind fun kStar =>
            bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 }
  let ctDist : MLWRDistinguisher (Matrix × Sample) (CtU × CtMask) 1 :=
    { run := fun instC =>
        (mlwrUniformDist Matrix Sample M).bind fun instK =>
          (uniform T.AeadKey).bind fun kStar =>
            bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 }
  have hkeysReal : (((mlwrRealDist E.keyCfg M).bind keysDist.run) true).toReal = E.probGame3 A b :=
    three_bind_bernoulli_eq (mlwrRealDist E.keyCfg M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf
  have hkeysUnif :
      (((mlwrUniformDist Matrix Sample M).bind keysDist.run) true).toReal = E.probUnifKeys A b :=
    three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf
  have hctSwap : ∀ (μC : PMF (MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)),
      (μC.bind ctDist.run) =
        ((mlwrUniformDist Matrix Sample M).bind fun instK =>
          μC.bind fun instC =>
            (uniform T.AeadKey).bind fun kStar =>
              bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2) := by
    intro μC
    exact PMF.bind_comm μC (mlwrUniformDist Matrix Sample M) _
  have hctReal :
      (((mlwrRealDist E.encCfg 1).bind ctDist.run) true).toReal = E.probUnifKeys A b := by
    rw [hctSwap]
    exact three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M) (mlwrRealDist E.encCfg 1)
      (uniform T.AeadKey) f hf
  have hctUnif :
      (((mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind ctDist.run) true).toReal =
        E.probGame4 A b := by
    rw [hctSwap]
    exact three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M)
      (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1) (uniform T.AeadKey) f hf
  exact
    { probGame3 := E.probGame3 A b
      probUnifKeys := E.probUnifKeys A b
      probGame4 := E.probGame4 A b
      keysDist := keysDist
      ctDist := ctDist
      hKeysStep := by rw [hkeysReal, hkeysUnif]
      hCtStep := by rw [hctReal, hctUnif] }

/-- Boundary projection equations for `buildQromGame34Data`. -/
theorem buildQromGame34Data_wire {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    (buildQromGame34Data E A b).probGame3 = E.probGame3 A b ∧
      (buildQromGame34Data E A b).probGame4 = E.probGame4 A b := by
  unfold buildQromGame34Data
  exact ⟨rfl, rfl⟩

/-- **Direct construction of the Game 4 AEAD Q-IND-CPA adversary from ONE `InteractiveXiphosQAdv`.**
Samples uniform `M` keys and uniform `ct*_X` as auxiliary state, receives `C*_enc`, and runs `A`
with secret-free `simDecapOracle`. -/
noncomputable def buildInteractiveAeadAdv {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) :
    AeadIndCpaAdversary
      (MLWRInstance Matrix Sample M × MLWRInstance (Matrix × Sample) (CtU × CtMask) 1)
      T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist Matrix Sample M).bind fun instK =>
      (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).map fun instC =>
        (E.pt0, E.pt1, (instK, instC))
  guess := fun st cEnc =>
    let pv := E.viewOf st.1 st.2 cEnc
    bernoulliPMF
      (interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv))
      (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

/-- Exact equality between `aeadIndCpaGame` on `buildInteractiveAeadAdv` and `E.probGame4 A b`. -/
theorem aeadIndCpaGame_buildInteractiveAeadAdv_eq {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey
    let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A) b) true).toReal =
      E.probGame4 A b := by
  intro _ _
  let f : MLWRInstance Matrix Sample M ×
      MLWRInstance (Matrix × Sample) (CtU × CtMask) 1 × T.AeadKey → ℝ := fun s =>
    let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
    interactiveProb (A.toInteractiveQAlg pv) E.baseTables (fun _ => E.simDecapOracle pv)
  have hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun s =>
    ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
  have hgame :
      aeadIndCpaGame ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A) b =
        (mlwrUniformDist Matrix Sample M).bind fun instK =>
          (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1).bind fun instC =>
            (uniform T.AeadKey).bind fun kStar =>
              bernoulliPMF (f (instK, instC, kStar)) (hf _).1 (hf _).2 := by
    unfold aeadIndCpaGame buildInteractiveAeadAdv
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rfl
  rw [hgame]
  exact three_bind_bernoulli_eq (mlwrUniformDist Matrix Sample M)
    (mlwrUniformDist (Matrix × Sample) (CtU × CtMask) 1) (uniform T.AeadKey) f hf

/-! ## Complete assembly of `QromIndCcaU12Game` and unified interactive theorems -/

/-- **Complete assembly of `QromIndCcaU12Game` from ONE `InteractiveXiphosQAdv`.**
Directly constructs `hop01`, `hop12`, `hop23`, `hop34`, and `aeadAdv` from the single interactive
adversary `A`, verifying every boundary wiring equality directly. -/
noncomputable def buildQromIndCcaU12Game {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge) :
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
    let _ : Fintype T.AeadKey := T.fintypeAeadKey
    let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    rw [aeadIndCpaGame_buildInteractiveAeadAdv_eq E A false,
      aeadIndCpaGame_buildInteractiveAeadAdv_eq E A true]

/-- **Interactive 7-Oracle QROM Theorem 1 (Berik U-12 Zero-`s` Leakage).**
For a single interactive 7-oracle quantum-classical adversary `A` explicitly holding classical
`ivk_c` and all `M` diversified public keys, switching all `qD` classical `O_Dec^{U12}` rounds
from real `O_Dec^{U12}` (`E.probGame1 A b`) to secret-free `simDecapOracle` (`E.probGame2 A b`,
zero access to `s`) changes acceptance probability by at most `closureFoSimBound`. -/
theorem xiphos_interactive_qrom_u12_zero_s_leakage_prob_le {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge) (b : Bool) :
    |E.probGame1 A b - E.probGame2 A b| ≤
      closureFoSimBound qD (A.qRO .H_FO) (A.qRO .H_ct) (A.qRO .H_pk) m γ
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (B.ffpAdv b))
        ε_ik aeadForge :=
  qrom_u12_zero_s_leakage_prob_le (buildQromIndCcaU12Game E A B) b

/-- **Interactive 7-Oracle QROM End-to-End IND-CCA2 + Berik U-12 Theorem.**
Bounds `|E.probGame0 A false - E.probGame0 A true|` for ONE single interactive 7-oracle
quantum-classical adversary `A` by chaining all five games (`buildQromIndCcaU12Game`), with
Hops 0→1, 2→3, 3→4, and Game 4 AEAD discharged directly from `A` and Hop 1→2 routed through
`InteractiveClosureFoBridge`. -/
theorem xiphos_interactive_qrom_ind_cca2_u12_prob_le {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey
    let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    |E.probGame0 A false - E.probGame0 A true| ≤
      G.perBitHopBound false + G.perBitHopBound true +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal :=
  qrom_ind_cca2_u12_prob_le (buildQromIndCcaU12Game E A B)

/-! ## Interactive 7-Oracle QROM Diversified Public-Key Unlinkability -/

/-- Interactive 7-oracle quantum unlinkability adversary receiving `UnlinkabilityView Matrix Sample M`
(the `M` keys from `sk_0`, `M` keys from `sk_1`, and challenge key from `sk_b`) and making
superposition XOR queries across all seven Xiphos random oracles (including `H_div`). -/
structure InteractiveUnlinkQAdv (T : XiphosTypes) (Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    (M m : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Concrete multi-oracle query schedule for the single quantum block (`qD = 0`). -/
  sched : Fin 1 → List XiphosOracleId
  /-- Initial unit-norm quantum state conditioned on the unlinkability view. -/
  initStateOf : UnlinkabilityView Matrix Sample M →
    QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit-norm certificate for `initStateOf view`. -/
  initStateOf_norm : ∀ view, ‖initStateOf view‖ = 1
  /-- Unitary transitions conditioned on the unlinkability view. -/
  blockUnitariesOf : UnlinkabilityView Matrix Sample M → (r : Fin 1) →
    Transcript Unit Unit r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every block transition operator is unitary. -/
  blockUnitariesOf_unitary : ∀ view r τ k, IsUnitary (blockUnitariesOf view r τ k)
  /-- Final guess-bit measurement projector (accepting when the adversary outputs `true` for
  `sk_1`). -/
  outProjOf : UnlinkabilityView Matrix Sample M → Transcript Unit Unit 0 →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Every final output projector is an orthogonal projector. -/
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

/-- Guessing probability of `InteractiveUnlinkQAdv` against a fixed multi-oracle table family `H`
on challenge bit `b` and unlinkability view `view`: accepts `true` iff guess equals `b`. -/
noncomputable def InteractiveUnlinkQAdv.guessCorrectProb {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) : ℝ :=
  let p := interactiveProb (A.toInteractiveQAlg view) H (fun k => Fin.elim0 k)
  if b then p else 1 - p

/-- Environment for the interactive 7-oracle QROM diversified public-key unlinkability game. -/
structure InteractiveUnlinkEnv (T : XiphosTypes) (Secret Matrix Sample : Type)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    (M m : ℕ) where
  /-- MLWR configuration for diversified key generation. -/
  cfg : MLWRConfig Secret Matrix Sample
  /-- Independent diversified matrix-seed bits for secret key `sk_0`. -/
  rhoBits0 : T.Div → BitVec m
  /-- Independent diversified matrix-seed bits for secret key `sk_1`. -/
  rhoBits1 : T.Div → BitVec m
  /-- Base 7-oracle bit-vector tables `H_base`. -/
  baseTables : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)

/-- `H_div` table with `mat_seed_1` programmed to `rhoBits1`. -/
def InteractiveUnlinkEnv.oracle1 {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M m : ℕ}
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m) (ms1 : T.Seed)
    (p : T.Seed × T.Div) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms1 then E.rhoBits1 p.2 else E.baseTables .H_div p

/-- `H_div` table with both `mat_seed_0` (to `rhoBits0`) and `mat_seed_1` (to `rhoBits1`)
programmed. -/
def InteractiveUnlinkEnv.oracle01 {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample] {M m : ℕ}
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m) (ms1 ms0 : T.Seed)
    (p : T.Seed × T.Div) : BitVec m :=
  letI : DecidableEq T.Seed := T.decEqSeed
  if p.1 = ms0 then E.rhoBits0 p.2 else E.oracle1 ms1 p

/-- Real QROM unlinkability guessing probability of `InteractiveUnlinkQAdv` (both `mat_seed_0`
and `mat_seed_1` programmed into `H_div`). -/
noncomputable def InteractiveUnlinkEnv.probQromGuess {T : XiphosTypes}
    {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed
  letI : DecidableEq T.Seed := T.decEqSeed
  (1 / 2 : ℝ) *
    (∑ b : Bool,
      ∑ view : UnlinkabilityView Matrix Sample M,
        (unlinkRealView E.cfg M b view).toReal *
          ((∑ ms1 : T.Seed,
            (∑ ms0 : T.Seed,
              A.guessCorrectProb
                (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0))
                view b) /
            (Fintype.card T.Seed : ℝ)) /
          (Fintype.card T.Seed : ℝ)))

/-- Intermediate QROM unlinkability guessing probability (`mat_seed_0` decoupled, `mat_seed_1`
still programmed in `H_div`). -/
noncomputable def InteractiveUnlinkEnv.probMidGuess {T : XiphosTypes}
    {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed
  letI : DecidableEq T.Seed := T.decEqSeed
  (1 / 2 : ℝ) *
    (∑ b : Bool,
      ∑ view : UnlinkabilityView Matrix Sample M,
        (unlinkRealView E.cfg M b view).toReal *
          ((∑ ms1 : T.Seed,
            A.guessCorrectProb
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
              view b) /
          (Fintype.card T.Seed : ℝ)))

/-- Re-order `unlinkGuessGame` so `uniform Bool` is sampled first, exposing `unlinkRealView`. -/
theorem unlinkGuessGame_eq_uniform_bind {Secret Matrix Sample : Type*}
    [Fintype Matrix] [Nonempty Matrix] (cfg : MLWRConfig Secret Matrix Sample) (M : ℕ)
    (A : UnlinkabilityAdversary Matrix Sample M) :
    unlinkGuessGame cfg M A =
      (uniform Bool).bind fun b =>
        (unlinkRealView cfg M b).bind fun view =>
          (A.run view).map fun b' => decide (b' = b) := by
  unfold unlinkGuessGame unlinkRealView
  have h1 :
      (mlwrRealDist cfg (M + 1)).bind (fun inst0 =>
        (mlwrRealDist cfg (M + 1)).bind fun inst1 =>
          (uniform Bool).bind fun b =>
            (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)) =
      (mlwrRealDist cfg (M + 1)).bind (fun inst0 =>
        (uniform Bool).bind fun b =>
          (mlwrRealDist cfg (M + 1)).bind fun inst1 =>
            (A.run (unlinkViewFromPair inst0 inst1 b)).map fun b' => decide (b' = b)) := by
    refine congrArg ((mlwrRealDist cfg (M + 1)).bind ·) (funext fun inst0 => ?_)
    exact PMF.bind_comm (mlwrRealDist cfg (M + 1)) (uniform Bool) _
  rw [h1, PMF.bind_comm (mlwrRealDist cfg (M + 1)) (uniform Bool)]
  refine congrArg ((uniform Bool).bind ·) (funext fun b => ?_)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- MLWR unlinkability adversary extracted from `InteractiveUnlinkQAdv` via `bernoulliPMF`. -/
noncomputable def unlinkMlwrAdv {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) :
    UnlinkabilityAdversary Matrix Sample M where
  run view :=
    bernoulliPMF
      (interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k))
      (interactiveProb_nonneg _ _ _) (interactiveProb_le_one _ _ _)

/-- Exact expectation formula for `unlinkGuessGame` on `unlinkMlwrAdv`. -/
theorem unlinkGuessGame_unlinkMlwrAdv_eq {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) :
    ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal =
      (1 / 2 : ℝ) *
        (∑ b : Bool,
          ∑ view : UnlinkabilityView Matrix Sample M,
            (unlinkRealView E.cfg M b view).toReal *
              A.guessCorrectProb E.baseTables view b) := by
  have hinner : ∀ b : Bool,
      (((unlinkRealView E.cfg M b).bind fun view =>
          ((unlinkMlwrAdv E A).run view).map fun guess => decide (guess = b)) true).toReal =
        ∑ view : UnlinkabilityView Matrix Sample M,
          (unlinkRealView E.cfg M b view).toReal * A.guessCorrectProb E.baseTables view b := by
    intro b
    have hf : ∀ view : UnlinkabilityView Matrix Sample M,
        0 ≤ A.guessCorrectProb E.baseTables view b ∧
          A.guessCorrectProb E.baseTables view b ≤ 1 := fun view => by
      unfold InteractiveUnlinkQAdv.guessCorrectProb
      have hnn := interactiveProb_nonneg (A.toInteractiveQAlg view) E.baseTables
        (fun k => Fin.elim0 k)
      have hle := interactiveProb_le_one (A.toInteractiveQAlg view) E.baseTables
        (fun k => Fin.elim0 k)
      split_ifs
      · exact ⟨hnn, hle⟩
      · exact ⟨by linarith, by linarith⟩
    have hmap : ∀ view : UnlinkabilityView Matrix Sample M,
        (((unlinkMlwrAdv E A).run view).map fun guess => decide (guess = b)) =
          bernoulliPMF (A.guessCorrectProb E.baseTables view b) (hf view).1 (hf view).2 := by
      intro view
      ext out
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases b <;> cases out <;>
        simp [unlinkMlwrAdv, bernoulliPMF_apply, InteractiveUnlinkQAdv.guessCorrectProb]
    simp_rw [hmap]
    exact pmfBind_bernoulli_true_toReal _ _ hf
  have htop :
      ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal =
        (1 / 2 : ℝ) *
          ((((unlinkRealView E.cfg M true).bind fun view =>
              ((unlinkMlwrAdv E A).run view).map fun guess => decide (guess = true)) true).toReal +
           (((unlinkRealView E.cfg M false).bind fun view =>
              ((unlinkMlwrAdv E A).run view).map fun guess => decide (guess = false)) true).toReal) := by
    rw [unlinkGuessGame_eq_uniform_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hcard : Fintype.card Bool = 2 := by decide
    have hu : ∀ b : Bool, uniform Bool b = (2 : ℝ≥0∞)⁻¹ := fun b => by
      rw [uniform_apply, hcard]; norm_num
    simp_rw [hu]
    have h1 : (2 : ℝ≥0∞)⁻¹ * (((unlinkRealView E.cfg M true).bind fun view =>
        ((unlinkMlwrAdv E A).run view).map fun guess => decide (guess = true)) true) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))
    have h2 : (2 : ℝ≥0∞)⁻¹ * (((unlinkRealView E.cfg M false).bind fun view =>
        ((unlinkMlwrAdv E A).run view).map fun guess => decide (guess = false)) true) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp)
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by
      rw [ENNReal.toReal_inv]; norm_num
    rw [hhalf]
    ring
  rw [htop, hinner true, hinner false, Fintype.sum_bool]

/-- Pointwise signed difference identity for `guessCorrectProb`. -/
private theorem guessCorrectProb_sub {T : XiphosTypes} {Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W)
    (H₁ H₂ : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (view : UnlinkabilityView Matrix Sample M) (b : Bool) :
    A.guessCorrectProb H₁ view b - A.guessCorrectProb H₂ view b =
      (if b then (1 : ℝ) else -1) *
        (interactiveProb (A.toInteractiveQAlg view) H₁ (fun k => Fin.elim0 k) -
         interactiveProb (A.toInteractiveQAlg view) H₂ (fun k => Fin.elim0 k)) := by
  cases b <;> simp [InteractiveUnlinkQAdv.guessCorrectProb]

/-- Existence of a maximizing `(view, ms1)` witnessing the `mat_seed_0` unlinkability hop. -/
theorem unlink_step0_exists {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) :
    ∃ p : UnlinkabilityView Matrix Sample M × T.Seed,
      let _ : Fintype T.Seed := T.fintypeSeed
      |E.probQromGuess A - E.probMidGuess A| ≤
        |((∑ ms0 : T.Seed,
            interactiveProb (A.toInteractiveQAlg p.1)
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 p.2 ms0))
              (fun k => Fin.elim0 k)) /
          (Fintype.card T.Seed : ℝ)) -
         interactiveProb (A.toInteractiveQAlg p.1)
           (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 p.2))
           (fun k => Fin.elim0 k)| := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let gap0 : UnlinkabilityView Matrix Sample M → T.Seed → ℝ := fun view ms1 =>
    ((∑ ms0 : T.Seed,
        interactiveProb (A.toInteractiveQAlg view)
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0))
          (fun k => Fin.elim0 k)) /
      (Fintype.card T.Seed : ℝ)) -
    interactiveProb (A.toInteractiveQAlg view)
      (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
      (fun k => Fin.elim0 k)
  have hdiff : E.probQromGuess A - E.probMidGuess A =
      (1 / 2 : ℝ) *
        ∑ b : Bool,
          ∑ view : UnlinkabilityView Matrix Sample M,
            (unlinkRealView E.cfg M b view).toReal *
              ((if b then (1 : ℝ) else -1) *
                ((∑ ms1 : T.Seed, gap0 view ms1) / (Fintype.card T.Seed : ℝ))) := by
    unfold InteractiveUnlinkEnv.probQromGuess InteractiveUnlinkEnv.probMidGuess
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun view _ => ?_
    rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ ms1 : T.Seed,
        ((∑ ms0 : T.Seed,
            A.guessCorrectProb
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0))
              view b) / (Fintype.card T.Seed : ℝ)) -
          A.guessCorrectProb
            (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1)) view b =
          (if b then (1 : ℝ) else -1) * gap0 view ms1 := by
      intro ms1
      have hpos : (Fintype.card T.Seed : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
      have hrew :
          ((∑ ms0 : T.Seed,
              A.guessCorrectProb
                (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0))
                view b) / (Fintype.card T.Seed : ℝ)) -
            A.guessCorrectProb
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1)) view b =
            (∑ ms0 : T.Seed,
              (A.guessCorrectProb
                  (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle01 ms1 ms0))
                  view b -
                A.guessCorrectProb
                  (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
                  view b)) / (Fintype.card T.Seed : ℝ) := by
        rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hpos]
      rw [hrew]
      simp_rw [guessCorrectProb_sub, ← Finset.mul_sum, mul_div_assoc]
      congr 1
      dsimp only [gap0]
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hpos]
    simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
  have hbit : ∀ b : Bool,
      ∃ p : UnlinkabilityView Matrix Sample M × T.Seed,
        |∑ view : UnlinkabilityView Matrix Sample M,
            (unlinkRealView E.cfg M b view).toReal *
              ((if b then (1 : ℝ) else -1) *
                ((∑ ms1 : T.Seed, gap0 view ms1) / (Fintype.card T.Seed : ℝ)))| ≤
          |gap0 p.1 p.2| := by
    intro b
    obtain ⟨view₀, hv₀⟩ := pmf_expect_abs_le_exists_max (unlinkRealView E.cfg M b)
      (fun view => (if b then (1 : ℝ) else -1) *
        ((∑ ms1 : T.Seed, gap0 view ms1) / (Fintype.card T.Seed : ℝ)))
    obtain ⟨ms1₀, hms1₀⟩ := abs_avg_le_exists_max (fun ms1 : T.Seed => gap0 view₀ ms1)
    refine ⟨(view₀, ms1₀), hv₀.trans ?_⟩
    rw [abs_mul]
    have hsign : |(if b then (1 : ℝ) else -1)| = 1 := by cases b <;> norm_num
    rw [hsign, one_mul]
    exact hms1₀
  obtain ⟨pt, hpt⟩ := hbit true
  obtain ⟨pf, hpf⟩ := hbit false
  have habs_bound : |E.probQromGuess A - E.probMidGuess A| ≤
      (1 / 2 : ℝ) * (|gap0 pt.1 pt.2| + |gap0 pf.1 pf.2|) := by
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Fintype.sum_bool]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hpt hpf)) (by norm_num)
  rcases le_total |gap0 pt.1 pt.2| |gap0 pf.1 pf.2| with hle | hle
  · exact ⟨pf, by linarith⟩
  · exact ⟨pt, by linarith⟩

/-- Existence of a maximizing `view` witnessing the `mat_seed_1` unlinkability hop. -/
theorem unlink_step1_exists {T : XiphosTypes} {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) :
    ∃ view : UnlinkabilityView Matrix Sample M,
      let _ : Fintype T.Seed := T.fintypeSeed
      |E.probMidGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal| ≤
        |((∑ ms1 : T.Seed,
            interactiveProb (A.toInteractiveQAlg view)
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
              (fun k => Fin.elim0 k)) /
          (Fintype.card T.Seed : ℝ)) -
         interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)| := by
  let _ : Fintype T.Seed := T.fintypeSeed
  let _ : Nonempty T.Seed := T.nonemptySeed
  let gap1 : UnlinkabilityView Matrix Sample M → ℝ := fun view =>
    ((∑ ms1 : T.Seed,
        interactiveProb (A.toInteractiveQAlg view)
          (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
          (fun k => Fin.elim0 k)) /
      (Fintype.card T.Seed : ℝ)) -
    interactiveProb (A.toInteractiveQAlg view) E.baseTables (fun k => Fin.elim0 k)
  have hdiff : E.probMidGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal =
      (1 / 2 : ℝ) *
        ∑ b : Bool,
          ∑ view : UnlinkabilityView Matrix Sample M,
            (unlinkRealView E.cfg M b view).toReal *
              ((if b then (1 : ℝ) else -1) * gap1 view) := by
    rw [unlinkGuessGame_unlinkMlwrAdv_eq]
    unfold InteractiveUnlinkEnv.probMidGuess
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun view _ => ?_
    rw [← mul_sub]
    congr 1
    have hpos : (Fintype.card T.Seed : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
    have hrew :
        ((∑ ms1 : T.Seed,
            A.guessCorrectProb
              (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
              view b) / (Fintype.card T.Seed : ℝ)) -
          A.guessCorrectProb E.baseTables view b =
          (∑ ms1 : T.Seed,
            (A.guessCorrectProb
                (mergeTables .H_div (dropOracle E.baseTables .H_div) (E.oracle1 ms1))
                view b -
              A.guessCorrectProb E.baseTables view b)) / (Fintype.card T.Seed : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hpos]
    rw [hrew]
    simp_rw [guessCorrectProb_sub, ← Finset.mul_sum, mul_div_assoc]
    congr 1
    dsimp only [gap1]
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hpos]
  have hbit : ∀ b : Bool,
      ∃ view : UnlinkabilityView Matrix Sample M,
        |∑ view : UnlinkabilityView Matrix Sample M,
            (unlinkRealView E.cfg M b view).toReal *
              ((if b then (1 : ℝ) else -1) * gap1 view)| ≤
          |gap1 view| := by
    intro b
    obtain ⟨view₀, hv₀⟩ := pmf_expect_abs_le_exists_max (unlinkRealView E.cfg M b)
      (fun view => (if b then (1 : ℝ) else -1) * gap1 view)
    refine ⟨view₀, hv₀.trans ?_⟩
    rw [abs_mul]
    have hsign : |(if b then (1 : ℝ) else -1)| = 1 := by cases b <;> norm_num
    rw [hsign, one_mul]
  obtain ⟨vt, hvt⟩ := hbit true
  obtain ⟨vf, hvf⟩ := hbit false
  have habs_bound :
      |E.probMidGuess A - ((unlinkGuessGame E.cfg M (unlinkMlwrAdv E A)) true).toReal| ≤
        (1 / 2 : ℝ) * (|gap1 vt| + |gap1 vf|) := by
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Fintype.sum_bool]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hvt hvf)) (by norm_num)
  rcases le_total |gap1 vt| |gap1 vf| with hle | hle
  · exact ⟨vf, by linarith⟩
  · exact ⟨vt, by linarith⟩

/-- **Direct construction of `QromUnlinkabilityGame` from ONE `InteractiveUnlinkQAdv` (zero
unproved assumptions).** Builds `mlwrAdv` via `unlinkMlwrAdv` and `alg0`, `alg1` via
`projectToSingleOracle` on `.H_div`, discharging both `hStep0` and `hStep1`. -/
noncomputable def buildQromUnlinkabilityGame {T : XiphosTypes}
    {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Seed := T.decEqSeed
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
    { probQromGuess := E.probQromGuess A
      probMidGuess := E.probMidGuess A
      mlwrAdv := unlinkMlwrAdv E A
      alg0 := projectToSingleOracle (A.toInteractiveQAlg p0.1) .H_div Hrest (fun k => Fin.elim0 k)
      oracleG0 := E.oracle01 p0.2
      oracleH0 := E.oracle1 p0.2
      agree0 := fun ms0 p hp => by simp [InteractiveUnlinkEnv.oracle01, hp]
      proj0 := projectOutProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k)
      proj0_isProj := projectOutProj_isProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k)
      hStep0 := by
        refine hp0.trans (le_of_eq ?_)
        congr 1
        have hm1 : ∀ ms0 : T.Seed,
            measProb (projectOutProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k))
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg p0.1) .H_div Hrest
                  (fun k => Fin.elim0 k))
                (E.oracle01 p0.2 ms0)) =
            interactiveProb (A.toInteractiveQAlg p0.1)
              (mergeTables .H_div Hrest (E.oracle01 p0.2 ms0)) (fun k => Fin.elim0 k) :=
          fun ms0 => measProb_projectToSingleOracle_eq_interactiveProb
            (A.toInteractiveQAlg p0.1) .H_div Hrest (E.oracle01 p0.2 ms0) (fun k => Fin.elim0 k)
        have hm2 :
            measProb (projectOutProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k))
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg p0.1) .H_div Hrest
                  (fun k => Fin.elim0 k))
                (E.oracle1 p0.2)) =
            interactiveProb (A.toInteractiveQAlg p0.1)
              (mergeTables .H_div Hrest (E.oracle1 p0.2)) (fun k => Fin.elim0 k) :=
          measProb_projectToSingleOracle_eq_interactiveProb
            (A.toInteractiveQAlg p0.1) .H_div Hrest (E.oracle1 p0.2) (fun k => Fin.elim0 k)
        have hsum :
            (∑ ms0 : T.Seed,
              interactiveProb (A.toInteractiveQAlg p0.1)
                (mergeTables .H_div Hrest (E.oracle01 p0.2 ms0)) (fun k => Fin.elim0 k)) =
            ∑ ms0 : T.Seed,
              measProb (projectOutProj (A.toInteractiveQAlg p0.1) .H_div (fun k => Fin.elim0 k))
                (runQAlgBitVec
                  (projectToSingleOracle (A.toInteractiveQAlg p0.1) .H_div Hrest
                    (fun k => Fin.elim0 k))
                  (E.oracle01 p0.2 ms0)) :=
          Finset.sum_congr rfl fun ms0 _ => (hm1 ms0).symm
        change ((∑ ms0 : T.Seed,
              interactiveProb (A.toInteractiveQAlg p0.1)
                (mergeTables .H_div Hrest (E.oracle01 p0.2 ms0)) (fun k => Fin.elim0 k)) /
            (Fintype.card T.Seed : ℝ)) -
          interactiveProb (A.toInteractiveQAlg p0.1)
            (mergeTables .H_div Hrest (E.oracle1 p0.2)) (fun k => Fin.elim0 k) = _
        rw [hsum, ← hm2]
        rfl
      alg1 := projectToSingleOracle (A.toInteractiveQAlg v1) .H_div Hrest (fun k => Fin.elim0 k)
      oracleG1 := E.oracle1
      oracleH1 := E.baseTables .H_div
      agree1 := fun ms1 p hp => by simp [InteractiveUnlinkEnv.oracle1, hp]
      proj1 := projectOutProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k)
      proj1_isProj := projectOutProj_isProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k)
      hStep1 := by
        refine hv1.trans (le_of_eq ?_)
        congr 1
        have hbase : mergeTables .H_div Hrest (E.baseTables .H_div) = E.baseTables :=
          mergeTables_dropOracle E.baseTables .H_div
        have hm1 : ∀ ms1 : T.Seed,
            measProb (projectOutProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k))
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg v1) .H_div Hrest
                  (fun k => Fin.elim0 k))
                (E.oracle1 ms1)) =
            interactiveProb (A.toInteractiveQAlg v1)
              (mergeTables .H_div Hrest (E.oracle1 ms1)) (fun k => Fin.elim0 k) :=
          fun ms1 => measProb_projectToSingleOracle_eq_interactiveProb
            (A.toInteractiveQAlg v1) .H_div Hrest (E.oracle1 ms1) (fun k => Fin.elim0 k)
        have hm2 :
            measProb (projectOutProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k))
              (runQAlgBitVec
                (projectToSingleOracle (A.toInteractiveQAlg v1) .H_div Hrest
                  (fun k => Fin.elim0 k))
                (E.baseTables .H_div)) =
            interactiveProb (A.toInteractiveQAlg v1) E.baseTables (fun k => Fin.elim0 k) := by
          rw [← hbase]
          exact measProb_projectToSingleOracle_eq_interactiveProb
            (A.toInteractiveQAlg v1) .H_div Hrest (E.baseTables .H_div) (fun k => Fin.elim0 k)
        have hsum :
            (∑ ms1 : T.Seed,
              interactiveProb (A.toInteractiveQAlg v1)
                (mergeTables .H_div Hrest (E.oracle1 ms1)) (fun k => Fin.elim0 k)) =
            ∑ ms1 : T.Seed,
              measProb (projectOutProj (A.toInteractiveQAlg v1) .H_div (fun k => Fin.elim0 k))
                (runQAlgBitVec
                  (projectToSingleOracle (A.toInteractiveQAlg v1) .H_div Hrest
                    (fun k => Fin.elim0 k))
                  (E.oracle1 ms1)) :=
          Finset.sum_congr rfl fun ms1 _ => (hm1 ms1).symm
        change ((∑ ms1 : T.Seed,
              interactiveProb (A.toInteractiveQAlg v1)
                (mergeTables .H_div Hrest (E.oracle1 ms1)) (fun k => Fin.elim0 k)) /
            (Fintype.card T.Seed : ℝ)) -
          interactiveProb (A.toInteractiveQAlg v1) E.baseTables (fun k => Fin.elim0 k) = _
        rw [hsum, ← hm2]
        rfl }

/-- **Interactive 7-Oracle QROM Diversified Public-Key Unlinkability (`M` keys per secret key).**
Bounds the guessing probability of a single interactive 7-oracle quantum unlinkability adversary
`A` by `1 / 2 + 4 * qDiv / √|Seed|` plus two one-shot `(M + 1)`-block Multi-Sample Decision-MLWR
advantages (zero factor-of-`M` loss, zero unproved lift assumptions), conditional on `mat_seed`
secrecy (Finding F-01). -/
theorem xiphos_interactive_qrom_unlinkability_prob_le {T : XiphosTypes}
    {Secret Matrix Sample : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    {M m : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveUnlinkEnv T Secret Matrix Sample M m)
    (A : InteractiveUnlinkQAdv T Matrix Sample M m W) :
    E.probQromGuess A ≤
      (1 / 2 : ℝ) +
        4 * (totalQueryCount A.sched .H_div : ℝ) /
          Real.sqrt (@Fintype.card T.Seed T.fintypeSeed : ℝ) +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist0 E.cfg M (unlinkMlwrAdv E A))).toReal +
        (mlwrAdvantage E.cfg (M + 1) (unlinkDist1 Matrix Sample M (unlinkMlwrAdv E A))).toReal :=
  qrom_unlinkability_prob_le (buildQromUnlinkabilityGame E A)

/-! ## Deployed-literal interactive 7-oracle capstones (Xiphos-768 and Xiphos-1024) -/

/-- Parametric 256-bit uniform-`qH` bound helper over abstract `(M, m)` with `hm : m = 256`,
avoiding kernel reduction of `BitVec 256` or `Fin (10 ^ 6)` inside `buildQromIndCcaU12Game`. -/
private theorem interactive_qrom_256_bound {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD qH γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge)
    (hm : m = 256)
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, A.qRO i ≤ qH) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey
    let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    |E.probGame0 A false - E.probGame0 A true| ≤
      qromStatOverhead qH qD γ +
      2 * ((qD : ℝ) + 1) *
        (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (B.ffpAdv false) +
         mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
          (B.ffpAdv true)) +
      2 * ε_ik + 2 * aeadForge +
      (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 false).owCpaFindProb) +
       2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 true).owCpaFindProb)) +
      ((mlwrAdvantage E.keyCfg M (G.hop34 false).keysDist).toReal +
       (mlwrAdvantage E.encCfg 1 (G.hop34 false).ctDist).toReal +
       (mlwrAdvantage E.keyCfg M (G.hop34 true).keysDist).toReal +
       (mlwrAdvantage E.encCfg 1 (G.hop34 true).ctDist).toReal) +
      (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal := by
  intro _ _ G
  have hmain := xiphos_interactive_qrom_ind_cca2_u12_prob_le E A B
  have hbit : ∀ b : Bool,
      G.perBitHopBound b ≤
        (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
          2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) +
        (2 * ((qD : ℝ) + 1) *
            mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
              (B.ffpAdv b) +
          ε_ik + aeadForge) +
        2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 b).owCpaFindProb) +
        ((mlwrAdvantage E.keyCfg M (G.hop34 b).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 b).ctDist).toReal) := by
    intro b
    unfold QromIndCcaU12Game.perBitHopBound closureFoSimBound
    rw [hSeed, hSS, sqrt_two_pow_256_eq]
    have hdiv : (A.qRO .H_div : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr (hqRO .H_div)
    have hfb : (A.qRO .H_fb : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr (hqRO .H_fb)
    have hkdf : (A.qRO .H_KDF : ℝ) ≤ (qH : ℝ) := Nat.cast_le.mpr (hqRO .H_KDF)
    have hfo : gammaSpreadError qD (A.qRO .H_FO) γ ≤ gammaSpreadError qD qH γ :=
      gammaSpreadError_mono_queries le_rfl (hqRO .H_FO)
    have hct : qromCollBound (A.qRO .H_ct) m ≤ qromCollBound qH 256 :=
      (qromCollBound_mono (hqRO .H_ct)).trans (le_of_eq (by rw [hm]))
    have hpk : qromCollBound (A.qRO .H_pk) m ≤ qromCollBound qH 256 :=
      (qromCollBound_mono (hqRO .H_pk)).trans (le_of_eq (by rw [hm]))
    have h01 :
        2 * (A.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (A.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ) ≤
          4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by
      calc
        2 * (A.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (A.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ)
            ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
        _ = 4 * (qH : ℝ) / (2 ^ 128 : ℝ) := by ring
    have hkdf_le :
        2 * (A.qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ) ≤ 2 * (qH : ℝ) / (2 ^ 128 : ℝ) := by gcongr
    change 2 * (A.qRO .H_div : ℝ) / (2 ^ 128 : ℝ) + 2 * (A.qRO .H_fb : ℝ) / (2 ^ 128 : ℝ) +
        (2 * ((qD : ℝ) + 1) *
            mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
              (B.ffpAdv b) +
          ε_ik + gammaSpreadError qD (A.qRO .H_FO) γ +
          qromCollBound (A.qRO .H_ct) m + qromCollBound (A.qRO .H_pk) m + aeadForge) +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 b).owCpaFindProb) +
          2 * (A.qRO .H_KDF : ℝ) / (2 ^ 128 : ℝ)) +
        ((mlwrAdvantage E.keyCfg M (G.hop34 b).keysDist).toReal +
          (mlwrAdvantage E.encCfg 1 (G.hop34 b).ctDist).toReal) ≤ _
    linarith
  have hf := hbit false
  have ht := hbit true
  have hstat :
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) +
      (4 * (qH : ℝ) / (2 ^ 128 : ℝ) + 2 * (qH : ℝ) / (2 ^ 128 : ℝ) +
        2 * qromCollBound qH 256 + gammaSpreadError qD qH γ) =
      qromStatOverhead qH qD γ := by
    unfold qromStatOverhead qromCollBound
    ring
  linarith

/-- **Xiphos-768 Interactive 7-Oracle QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`, 256-bit
oracles).** Specializes the interactive 7-oracle QROM IND-CCA2 + Berik U-12 theorem to the
deployed Xiphos-768 parameters (`M = 10 ^ 6`, `768,000,000` scalar MLWR samples, 256-bit oracles)
for ONE single interactive 7-oracle quantum-classical adversary `InteractiveXiphosQAdv`
(`qOw = A.qRO .H_FO + A.qRO .H_ss`), with classical `ivk_c` exposed and zero factor-of-`10 ^ 6`
MLWR hybrid loss.

Residual assumptions: `InteractiveClosureFoBridge` for Hop 1 → 2 (`M-FFP-NG`, `ε_{δ_ik}`,
Kopis-768 `γ`-spreadness, AEAD integrity `aeadForge`), semi-classical `M`-key OW-CPA,
Multi-Sample Decision-MLWR at `768,000,000` scalar samples (`M = 10 ^ 6`) and `1` block, and
AEAD Q-IND-CPA. -/
theorem xiphos768_interactive_qrom_capstone {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {qD qH γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask (10 ^ 6) 256)
    (A : InteractiveXiphosQAdv T (10 ^ 6) 256 qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge)
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, A.qRO i ≤ qH) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey
    let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n (10 ^ 6) = 768000000 ∧
      |E.probGame0 A false - E.probGame0 A true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (B.ffpAdv false) +
           mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (B.ffpAdv true)) +
        2 * ε_ik + 2 * aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 false).owCpaFindProb) +
         2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 true).owCpaFindProb)) +
        ((mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 false).ctDist).toReal +
         (mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal :=
  ⟨xiphos768_qrom_bridge_eq.1, interactive_qrom_256_bound E A B rfl hSeed hSS hqRO⟩

/-- **Xiphos-1024 Interactive 7-Oracle QROM IND-CCA2 + Berik U-12 Capstone (`M = 10 ^ 6`, 256-bit
oracles).** Specializes the interactive 7-oracle QROM IND-CCA2 + U-12 theorem to Xiphos-1024
(`1,024,000,000` scalar LWR samples, zero factor-of-`10 ^ 6` MLWR loss, classical `ivk_c`
exposed). Same residual assumptions and scope as `xiphos768_interactive_qrom_capstone`. -/
theorem xiphos1024_interactive_qrom_capstone {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {qD qH γ : ℕ} {W Z_ffp : Type} [Fintype W] [DecidableEq W] [Fintype Z_ffp]
    {ε_ik aeadForge : ℝ}
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask (10 ^ 6) 256)
    (A : InteractiveXiphosQAdv T (10 ^ 6) 256 qD W)
    (B : InteractiveClosureFoBridge Z_ffp E A γ ε_ik aeadForge)
    (hSeed : @Fintype.card T.Seed T.fintypeSeed = 2 ^ 256)
    (hSS : @Fintype.card T.SharedSecret T.fintypeSharedSecret = 2 ^ 256)
    (hqRO : ∀ i, A.qRO i ≤ qH) :
    let _ : Fintype T.AeadKey := T.fintypeAeadKey
    let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
    let G := buildQromIndCcaU12Game E A B
    mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n (10 ^ 6) = 1024000000 ∧
      |E.probGame0 A false - E.probGame0 A true| ≤
        qromStatOverhead qH qD γ +
        2 * ((qD : ℝ) + 1) *
          (mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (B.ffpAdv false) +
           mFfpNgAdvantage E.alg E.codec.toFoRand E.secretVec E.pubKeysRef E.pubPkhRef E.ivkC
            (B.ffpAdv true)) +
        2 * ε_ik + 2 * aeadForge +
        (2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 false).owCpaFindProb) +
         2 * Real.sqrt (((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) * (G.hop23 true).owCpaFindProb)) +
        ((mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 false).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 false).ctDist).toReal +
         (mlwrAdvantage E.keyCfg (10 ^ 6) (G.hop34 true).keysDist).toReal +
         (mlwrAdvantage E.encCfg 1 (G.hop34 true).ctDist).toReal) +
        (aeadIndCpaAdvantage ⟨E.alg.aeadEncrypt⟩ (buildInteractiveAeadAdv E A)).toReal :=
  ⟨xiphos1024_qrom_bridge_eq.1, interactive_qrom_256_bound E A B rfl hSeed hSS hqRO⟩

end Xiphos.QROM
