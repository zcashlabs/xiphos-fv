module

public import Xiphos.QROM.KopisTight
public import Xiphos.Review.Assumptions

@[expose] public section

/-!
# Conditional quantum reduction for selective confidentiality

Fix the messages, target index and ephemeral key before sampling. The adversary sees the
challenge and classical viewing key. It can adapt classical decapsulation queries.
The oracle names and order of its quantum queries are fixed before the view.

## Reading the bounds

`game0` gives the probability of output one. For each challenge bit, `perBit` charges the
distance to the last hybrid. The final comparison pays AEAD privacy once. The two Kopis
specializations still assume a sampler bound, matching failure events, coefficient tails
and fresh-key acceptance. Neither fixes the oracle width `m` or supplies a numerical bound
on the computational terms.
-/

open Xiphos Xiphos.QROM Xiphos.Kopis Xiphos.Kopis.SpreadBridge Xiphos.Oracle Xiphos.Security
open scoped ENNReal

namespace Xiphos.Review.Quantum

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}

/-! ## Game 0 -/

/-- The oracle family H programs entire rows for diversification and fallback.
FO, shared secret and KDF each program a single challenge point. -/
def tables (cfg : HonestQromConfig T M m) (s : HonestSample T m)
    (ms z : T.Seed) (fb : T.CtHash → BitVec m) (ct : T.Ct → BitVec m)
    (pk : T.Pk → BitVec m) (fo : T.Msg × T.PkHash → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => fun x => if x.1 = ms then cfg.codec.toSeedEquiv.symm (s.rhoOf x.2) else s.hDiv x
  | .H_ct => ct
  | .H_ss => programAt (s.mStar, s.challengeCth cfg ct) s.ssStarBits s.hSs
  | .H_fb => fun x => if x.1 = z then fb x.2 else s.hFb x
  | .H_pk => pk
  | .H_FO => programAt (s.mStar, s.challengePkh cfg pk) s.rStarBits fo
  | .H_KDF => programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, s.ssStar cfg)
      s.kStarBits s.hKdf

example : @tables = @HonestSample.honestGame0Tables := rfl

/-- O_Dec rejects exactly the challenge triple at the replay guard.
Every other query uses U-12 and the same tables as the quantum queries. -/
def decap (cfg : HonestQromConfig T M m) (s : HonestSample T m) (b : Bool)
    (ms z : T.Seed) (fb : T.CtHash → BitVec m) (ct : T.Ct → BitVec m)
    (pk : T.Pk → BitVec m) (fo : T.Msg × T.PkHash → BitVec m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  let H := cfg.codec.toTables (tables cfg s ms z fb ct pk fo)
  if q = s.challengeQuery cfg b then .botStage1
  else
    let msg := cfg.alg.pkeDecrypt s.secretVec q.ctX
    let ss := H .H_ss (msg, H .H_ct q.ctX)
    let key := H .H_KDF (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss)
    match cfg.alg.aeadDecrypt key q.aeadCt with
    | none => .botStage1
    | some pt =>
      let pkD := cfg.alg.derivePk s.secretVec (H .H_div (ms, cfg.alg.extractDiv pt))
      let r := H .H_FO (msg, H .H_pk pkD)
      if q.ctX = cfg.alg.pkeEncrypt r pkD msg then
        match cfg.alg.checkNote cfg.ivkC q.epk pt with
        | none => .botStage2
        | some n => .note n
      else .botStage1

example : @decap = @honestRealDecapOracle := rfl

/-- View V_b contains all published keys derived from one secret and the challenge triple. -/
def view (cfg : HonestQromConfig T M m) (s : HonestSample T m) (b : Bool) : PublicView T M :=
  let pk := fun j => cfg.alg.derivePk s.secretVec (s.rhoOf (cfg.diversifiers j))
  let payload := cfg.alg.aeadEncrypt (s.kStar cfg) (if b then cfg.pt1 else cfg.pt0)
  let kem := cfg.alg.pkeEncrypt (s.rStar cfg) (pk cfg.challengeIdx) s.mStar
  Review.view cfg.diversifiers pk cfg.ivkC cfg.epkStar payload kem

example : @view = @honestView := rfl

section Experiment
variable [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- A chooses its schedule before seeing the view V. The unitaries U and final projector P
depend on V and the transcript. Each readout produces one classical query. -/
def adversary (sched : Fin (qD + 1) → List XiphosOracleId)
    (ψ : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W))
    (norm : ∀ V, ‖ψ V‖ = 1)
    (U : PublicView T M → (r : Fin (qD + 1)) →
      Transcript (DecapQuery T) (U12Outcome T.Note) r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W)))
    (unitary : ∀ V r τ k, IsUnitary (U V r τ k))
    (readout : PublicView T M → Fin qD →
      MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T)
    (P : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note) qD →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W)))
    (projector : ∀ V τ, IsProj (P V τ)) : InteractiveXiphosQAdv T M m qD W :=
  ⟨sched, ψ, norm, U, unitary, readout, P, projector⟩

example (A : InteractiveXiphosQAdv T M m qD W) :
    adversary A.sched A.initStateOf A.initStateOf_norm A.blockUnitariesOf
      A.blockUnitariesOf_unitary A.queryExtractOf A.outProjOf A.outProjOf_isProj = A := rfl

/-- The joint law μ samples one secret for all diversifiers and independent challenge coins. -/
noncomputable def sample (cfg : HonestQromConfig T M m) : PMF (HonestSample T m) :=
  cfg.secretDist.bind fun s =>
  (uniform (T.Div → T.Seed)).bind fun ρ =>
  (uniform T.Msg).bind fun msg =>
  (uniform (BitVec m)).bind fun r =>
  (uniform (BitVec m)).bind fun ss =>
  (uniform (BitVec m)).bind fun k =>
  (uniform (T.Seed × T.Div → BitVec m)).bind fun div =>
  (uniform (T.Msg × T.CtHash → BitVec m)).bind fun shared =>
  (uniform (T.Seed × T.CtHash → BitVec m)).bind fun fb =>
  (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun kdf =>
  ⟨s, ρ, msg, r, ss, k, div, shared, fb, kdf⟩

example (cfg : HonestQromConfig T M m) : sample cfg = honestSampleDist cfg := rfl

/-- P_b = Pr[A(V_b) = 1]. Average over μ, the fallback row, both secret prefixes and
the three remaining tables for ciphertext hash, public-key hash and FO randomness. -/
noncomputable def game0 (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W)
    (b : Bool) : ℝ :=
  ∑' s, (sample cfg s).toReal * (
    (∑ fb : T.CtHash → BitVec m,
      (∑ z : T.Seed,
        (∑ ms : T.Seed,
          avgCtPkFo fun ct pk fo =>
            interactiveProb (A.toInteractiveQAlg (view cfg s b))
              (tables cfg s ms z fb ct pk fo)
              (fun _ => decap cfg s b ms z fb ct pk fo)) /
        (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)) /
    (Fintype.card (T.CtHash → BitVec m) : ℝ))

example (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) :
    game0 cfg A = probHonestGame0 cfg A := rfl

end Experiment

/-! ## Inputs to the reduction -/

/-- Unpublished spread εᵤ averages over both the seed and FO coins at each supported secret. -/
def unpublished (cfg : HonestQromConfig T M m) (ε : ℝ) : Prop :=
  ∀ (s : T.SecretVec) (_ : s ∈ cfg.secretDist.support) (msg : T.Msg) (ct : T.Ct),
    (∑ ρ : T.Seed, ∑ r : T.FoRand,
      if cfg.alg.pkeEncrypt r (cfg.alg.derivePk s ρ) msg = ct then (1 : ℝ) else 0) /
      ((Fintype.card T.Seed : ℝ) * (Fintype.card T.FoRand : ℝ)) ≤ ε

example : @unpublished = @SeedAvgUnpubSpreadBound := rfl

/-- Published spread εₚ averages over FO coins alone at each admissible reachable key. -/
def published (cfg : HonestQromConfig T M m) (good : T.Pk → Prop) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ (s : T.SecretVec) (_ : s ∈ cfg.secretDist.support) (ρ : T.Seed)
    (msg : T.Msg) (ct : T.Ct), good (cfg.alg.derivePk s ρ) →
    ((Finset.univ.filter fun r : T.FoRand =>
        cfg.alg.pkeEncrypt r (cfg.alg.derivePk s ρ) msg = ct).card : ℝ) /
      (Fintype.card T.FoRand : ℝ) ≤ ε

example : @published = @PublishedKeySpreadBound := rfl

/-- F(c) is the fraction of AEAD keys accepting a fixed ciphertext. -/
noncomputable def fresh (alg : XiphosAlg T) (c : T.AeadCt) : ℝ :=
  ((Finset.univ.filter fun k : T.AeadKey => (alg.aeadDecrypt k c).isSome).card : ℝ) /
    (Fintype.card T.AeadKey : ℝ)

example : @fresh = @aeadFreshAcceptProb := rfl

variable [Fintype T.Div] [Fintype T.ClassicalSS] [Fintype T.Epk]

/-- B is the probability of at least one inadmissible published key. -/
noncomputable def badKey (cfg : HonestQromConfig T M m) (good : T.Pk → Prop) : ℝ :=
  letI : DecidablePred good := fun _ => Classical.propDecidable _
  honestSampleAvg cfg fun s => if ∀ j : Fin M, good (s.pubKeys cfg j).2 then 0 else 1

example (cfg : HonestQromConfig T M m) : badKey cfg = badPublishedKeyProb cfg := rfl

/-- δ bounds the expectation of the largest failure probability over key indices and messages. -/
def worstKey (cfg : HonestQromConfig T M m) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ honestSampleAvg cfg (fun s =>
    (⨆ j : Fin M, ⨆ msg : T.Msg, (uniform T.FoRand).toOuterMeasure
      {r | cfg.alg.pkeDecrypt s.secretVec
        (cfg.alg.pkeEncrypt r (s.pubKeys cfg j).2 msg) ≠ msg}).toReal) ≤ δ

example (cfg : HonestQromConfig T M m) : worstKey cfg = PublishedKeyDfrBound cfg := rfl

/-- δ★ is the failure probability for the honest challenge alone. -/
noncomputable def challengeFailure (cfg : HonestQromConfig T M m) : ℝ :=
  honestSampleAvg cfg fun s =>
    if cfg.alg.pkeDecrypt s.secretVec (s.challengeCt cfg) ≠ s.mStar then 1 else 0

example [Fintype T.Ct] [Fintype T.Pk] [Fintype T.AeadCt] [Fintype T.Note]
    (cfg : HonestQromConfig T M m) : challengeFailure cfg = pkeChallengeDfr cfg := rfl

/-! ## The complete per-bit cost -/

variable {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.Ct] [Fintype T.Pk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype W] [DecidableEq W]
  [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]

/-- E_b charges the failure of the actual challenge separately from the worst-key rate δ.
The one-way guessing term vanishes when neither FO nor shared-secret queries occur. -/
noncomputable def perBit (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (εᵤ εₚ B δ F : ℝ) : ℝ :=
  let N : ℝ := 2 ^ m
  let q : XiphosOracleId → ℝ := fun i => totalQueryCount A.sched i
  let D : ℝ := qD
  let users : ℝ := M
  let δStar := challengeFailure cfg
  (2 * (q .H_div + q .H_fb) / Real.sqrt N + users * (users - 1) / N) +
    D * (2 * users / N + 2 * (q .H_pk + q .H_FO) / Real.sqrt N + εᵤ) +
    (δStar + 32 * q .H_ct ^ 3 / N + 288 * ((qD * (M + 1) : ℕ) : ℝ) / N +
      64 * ((M + 1 : ℕ) : ℝ) * q .H_ss ^ 2 / N) +
    (B + δStar + ((M - 1 : ℕ) : ℝ) * εₚ + D * εₚ) +
    (B + D * εₚ) +
    (B + 2 * D * Real.sqrt (2 * εₚ)) +
    (B + δStar + 48 * q .H_FO ^ 2 * δ +
      16 * q .H_ss * Real.sqrt (2 * ((M + 1 : ℕ) : ℝ) / N) +
      16 * q .H_ss * Real.sqrt (2 * users * εₚ) +
      16 * Real.sqrt 2 * q .H_ct * Real.sqrt (q .H_ct / N)) +
    (if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt ((((mlwrRealDist (br.pke.keyCfg.ofSeeded br.genMat) M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            ((implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos).guess inst
              (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
                (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal)
    else 0) +
    (2 * D / N + D * F + 10 * q .H_KDF / Real.sqrt N) +
    (forgery cfg.alg (cfg.challengePt b) (implIntCtxtAdversary cfg A)).toReal +
    (sampleGap br.genSecret br.pke.encSecretDist
      (implGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A b)).toReal +
    (decisionGap (br.pke.ofSeeded br.genMat).keyCfg M
      (implGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A b)).toReal +
    (decisionGap (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (implGame34CtDist cfg br.pke br.encodePk br.encodeCt A b)).toReal

example (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) :
    perBit cfg br A = implicitHqTightPerBitBound cfg br A := rfl

/-- The last privacy test saves uniform seed/sample pairs, a uniform ciphertext pair
and seven independent tables. The last is H_q indexed by ciphertext. The reduction
handles FO separately and computes the final guess. This specifies its distribution only. -/
noncomputable def privacyTest (cfg : HonestQromConfig T M m)
    (key : T.Seed → Sample → T.Pk) (ct : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) :
    AeadIndCpaAdversary (((Fin M → T.Seed) × (Fin M → Sample)) × CtU × CtTag ×
      (T.Seed × T.Div → BitVec m) × (T.Ct → BitVec m) × (T.Msg × T.CtHash → BitVec m) ×
      (T.Seed × T.CtHash → BitVec m) × (T.Pk → BitVec m) ×
      (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m) × (T.Ct → BitVec m))
      T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist T.Seed Sample M).bind fun x =>
    (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
    implBind7Tables cfg fun div hct ss fb pk kdf q =>
      PMF.pure (cfg.pt0, cfg.pt1, (x, u, v, div, hct, ss, fb, pk, kdf, q))
  guess := (implAeadIndCpaAdv cfg key ct A).guess

example (cfg : HonestQromConfig T M m) (key : T.Seed → Sample → T.Pk)
    (ct : CtU × CtTag → T.Ct) (A : InteractiveXiphosQAdv T M m qD W) :
    privacyTest cfg key ct A = implAeadIndCpaAdv cfg key ct A := rfl

end Xiphos.Review.Quantum

namespace Xiphos.TrustedDefs

open Xiphos.Review.Quantum
open Xiphos.Review (P768 P1024 privacy sampleGap matrixGap admissible vectorTest badOne badAny)

/-! ## Conditional selective confidentiality with U-12 -/

section General

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]

/-- **Quantum hybrid bound.** Unpublished and published spread use different averages.
The bad-key probability, expected worst-key failure and fresh-key acceptance are inputs. -/
theorem honest_implicit_hq_tight_ind_cca2_u12_prob_le
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    {admissiblePk : T.Pk → Prop}
    {εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ}
    (hspreadUnpub : unpublished cfg εSpreadUnpub)
    (hspread : published cfg admissiblePk εSpread)
    (hbadKey : badKey cfg admissiblePk ≤ εBadKey)
    (hdfr : worstKey cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, fresh cfg.alg c ≤ εFresh) :
    |game0 cfg A false - game0 cfg A true| ≤
      perBit cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh +
      perBit cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh +
      (privacy ⟨cfg.alg.aeadEncrypt⟩
        (privacyTest cfg br.encodePk br.encodeCt A)).toReal :=
  QROM.honest_implicit_hq_tight_ind_cca2_u12_prob_le cfg br A hspreadUnpub hspread hbadKey
    hdfr hfresh

end General

example : @honest_implicit_hq_tight_ind_cca2_u12_prob_le =
    @QROM.honest_implicit_hq_tight_ind_cca2_u12_prob_le := rfl

/-! ## Kopis specializations

The bridge `br` preserves the secret law, derived keys and encryption.
The wiring `w` extracts the compressed vector from each honest ciphertext.
`hSam` only applies on admissible generated matrices. `hfail` equates failure events
for all inputs. `hTail0` bounds each coefficient for every published index at message zero.
See `Review.coefficientTail_iff` for the equivalent noise event in `KopisCoeffTailBound`.
The two matrix gaps remain in the bound.
-/

section Kopis

variable {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
  [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  [Fintype W] [DecidableEq W]
  [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
  (cfg : HonestQromConfig T (10 ^ 6) m)

/-- **Kopis-768.** The assumptions above give 2⁻¹³⁶ for the challenge and
2⁻¹¹⁶ for expected worst-key failure across one million published keys. -/
theorem kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P768.q) P768.n P768.ℓ)
      (Matrix := MatR (ZMod P768.q) P768.n P768.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring P768 cfg br)
    (eSec : T.SecretVec → VecR (ZMod P768.q) P768.n P768.ℓ)
    (eMsg : T.Msg ≃ Poly2 P768)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ ρ : T.Seed,
      admissible P768 ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ (br.genMat ρ) →
      ∀ c, sampleGap br.genSecret (cbdSecretPMF P768)
        (vectorTest P768 (br.genMat ρ) c) ≤ ENNReal.ofReal εSam)
    (hfail : ∀ s ρ msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s ρ) msg) ≠ msg ↔
      pkeDecrypt P768 (eSec s)
        (pkeEncryptFromNonce P768 (pkeKeyGenFromSamples P768 (br.genMat ρ) (eSec s))
          (eMsg msg) (br.genSecret r)) ≠ eMsg msg)
    (hTail0 : ∀ j : Fin (10 ^ 6),
      KopisCoeffTailBound P768
        (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
        (fun ω => br.genMat (ω.2.1 (cfg.diversifiers j)))
        (fun ω => eSec ω.1) (fun ω => br.genSecret ω.2.2) 0 (2 ^ 144 : ℝ)⁻¹)
    (hfresh : ∀ c : T.AeadCt, fresh cfg.alg c ≤ εFresh) :
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
      (matrixGap 1 br.genMat (badOne P768 τ)).toReal
    let εBadKey : ℝ := ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
      (matrixGap (10 ^ 6) br.genMat (badAny P768 (10 ^ 6) τ)).toReal
    challengeFailure cfg ≤ (2 ^ 136 : ℝ)⁻¹ ∧
      |game0 cfg A false - game0 cfg A true| ≤
        perBit cfg br A false εSpreadUnpub εSpread εBadKey (2 ^ 116 : ℝ)⁻¹ εFresh +
        perBit cfg br A true εSpreadUnpub εSpread εBadKey (2 ^ 116 : ℝ)⁻¹ εFresh +
        (privacy ⟨cfg.alg.aeadEncrypt⟩
          (privacyTest cfg br.encodePk br.encodeCt A)).toReal :=
  QROM.kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le cfg br w eSec eMsg A
    hεSam_nn hSam hfail hTail0 hfresh

/-- **Kopis-1024.** The assumptions above give 2⁻¹⁶⁵ for the challenge and
2⁻¹⁴⁵ for expected worst-key failure across one million published keys. -/
theorem kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P1024.q) P1024.n P1024.ℓ)
      (Matrix := MatR (ZMod P1024.q) P1024.n P1024.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring P1024 cfg br)
    (eSec : T.SecretVec → VecR (ZMod P1024.q) P1024.n P1024.ℓ)
    (eMsg : T.Msg ≃ Poly2 P1024)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : ∀ ρ : T.Seed,
      admissible P1024 ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ (br.genMat ρ) →
      ∀ c, sampleGap br.genSecret (cbdSecretPMF P1024)
        (vectorTest P1024 (br.genMat ρ) c) ≤ ENNReal.ofReal εSam)
    (hfail : ∀ s ρ msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s ρ) msg) ≠ msg ↔
      pkeDecrypt P1024 (eSec s)
        (pkeEncryptFromNonce P1024 (pkeKeyGenFromSamples P1024 (br.genMat ρ) (eSec s))
          (eMsg msg) (br.genSecret r)) ≠ eMsg msg)
    (hTail0 : ∀ j : Fin (10 ^ 6),
      KopisCoeffTailBound P1024
        (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
        (fun ω => br.genMat (ω.2.1 (cfg.diversifiers j)))
        (fun ω => eSec ω.1) (fun ω => br.genSecret ω.2.2) 0 (2 ^ 173 : ℝ)⁻¹)
    (hfresh : ∀ c : T.AeadCt, fresh cfg.alg c ≤ εFresh) :
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
      (matrixGap 1 br.genMat (badOne P1024 τ)).toReal
    let εBadKey : ℝ := ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
      (matrixGap (10 ^ 6) br.genMat (badAny P1024 (10 ^ 6) τ)).toReal
    challengeFailure cfg ≤ (2 ^ 165 : ℝ)⁻¹ ∧
      |game0 cfg A false - game0 cfg A true| ≤
        perBit cfg br A false εSpreadUnpub εSpread εBadKey (2 ^ 145 : ℝ)⁻¹ εFresh +
        perBit cfg br A true εSpreadUnpub εSpread εBadKey (2 ^ 145 : ℝ)⁻¹ εFresh +
        (privacy ⟨cfg.alg.aeadEncrypt⟩
          (privacyTest cfg br.encodePk br.encodeCt A)).toReal :=
  QROM.kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le cfg br w eSec eMsg A
    hεSam_nn hSam hfail hTail0 hfresh

end Kopis

example : @kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le =
    @QROM.kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le := rfl

example : @kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le =
    @QROM.kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le := rfl

end Xiphos.TrustedDefs
