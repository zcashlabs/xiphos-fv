module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Kopis.Serialize
public import Xiphos.QROM.ImplicitHq
public import Xiphos.QROM.LiveCapstone
public import Xiphos.Spec

@[expose] public section

/-!
# Residual Reductions: OW Bridge, Leaner `LiveHop12Witness`, and Spec Bridges

Packages three residual-assumption reductions without editing the Wave 9–11 counterexamples in
`Xiphos.QROM.LiveCapstone` or the witness-free stack in `Xiphos.QROM.ImplicitHq`.

## Contents

1. **Seeded single-guess OW-CPA bridge** (`seededOwCpaGame`, `owGenSecretDist`,
   `pmfDist_seededOwCpaGame_mKeyOwCpaGame_eq`, `seededOwCpaGame_dist_mKeyOwCpaGame_le`,
   `seededOwCpaGame_le_seededMlwr`, `implicitHq{,GoodCoins}PerBitBound_le_mKeyOwCpa`,
   `honest_implicit_hq{,_goodCoins}_ind_cca2_u12_mKeyOwCpa_prob_le`,
   `liveOwStepBound_le_mKeyOwCpa_sqrt`) — *proven*. Bridges the `rStar ← uniform FoRand` /
   `genSecret rStar` OW experiment inside `implicitHq{,GoodCoins}PerBitBound` and
   `liveOwStepBound_le_owCpa_sqrt` to sampler-based `mKeyOwCpaGame (pke.ofSeeded genMat)`:
   under the square root with multiplier `2 * (q_FO + q_ss)`, the bridged OW term is
   `2 * (q_FO + q_ss) * (√mKeyOwCpaGame + √samplerDistAdvantage)`; further expanding via
   `seededOwCpaGame_le_seededMlwr` yields the four terms `seededMlwrAdvantage` (`M`-block keys),
   `mlwrAdvantage` (`1`-block encryption), `|Msg|⁻¹`, and `samplerDistAdvantage`. Also proves
   `seeded_mKeyOwCpa_of_matrix_le` for adversaries that inspect each seed only through `genMat`.
2. **Reduced `LiveHop12Witness`** (`ReducedLiveHop12Witness`, `toLiveHop12Witness`,
   `reduced_live_hop12_conditional_prob_le`, `reducedLiveHop12_q0_witness_exists`) — *proven
   (still conditional)*. Derives the decryption-oracle wrappers (`intOtherDecap`, `intRealDecap`,
   `diffOtherDecap`, `diffRealDecap`, `hSameAgree`, `hDiffAgree`), the `H_KDF` quantum algorithm
   and `pkHashNoColl`-masked projector (`kdfAlg`, `kdfProj`, `kdfProj_isProj`, eliminating the
   free workspace type `Z_int`), all seven redundant scalar probabilities, the
   `hSameEnd`/`hDiffStart` link, the five `unpubDivError` slack variables, and the
   `εTable13`/`εTable32` slack binders (reducing `66` fields to `28`). `canonicalKdfDecap` uses
   the programmed `H_FO` table `smp.programHFO` (independent of `ssStarBits`) and preserves
   `isDiffEpkForgery` against unprogrammed `ctx.hSs` and `ctx.hKdf`;
   `reducedLiveHop12_q0_witness_exists` proves inhabitance for an always-accepting
   `M = 2, qD = 0, qRO = 0` adversary with `unpubDivError = 0` and active `pkHashNoColl` masking;
   `reducedLiveHop12_q1_witness_exists` proves inhabitance at `M = 2, qD = 1, qRO = 0` on
   zero-DFR `r0Alg` with an active `isDiffEpkForgery` query (`r0Diff_reducedProbNoUnpub_eq_eighth`
   pins `reducedProbNoUnpub = 1 / 8`, exercising both `programHFO` and `isDiffEpkForgery`, and
   `canonicalKdfDecap_sameEpk_uses_programHFO` exercises `programHFO` on `isSameEpkForgery`).
   Conversely, `canonicalKdfDecap_diffEpk_ne_honestDecapOracle` exhibits a pointwise mismatch on
   `isDiffEpkForgery` (`ctx.hSs` vs `programHSs`), and `reducedLiveHop12_q0_qss1_isEmpty` proves
   `ReducedLiveHop12Witness` is empty on `r0M1Config` (`M = 1, m = 1, qD = 0, q_ss = 1`) because
   `canonicalKdfAlg` leaves `ctx.hSs` unprogrammed (`|7/8 - 3/4| = 1/8 > 0 = unpubDivError`).
   Note that removing the `εTable13`/`εTable32` slack binders does **not** bound the underlying
   Game-1 ↔ Game-3 gap, that for `qD ≥ 1` (with nonzero DFR or `nonChalDecap` needing `ctx.hKdf`)
   or `qRO .H_ss ≥ 1` non-`unpubDivError` gaps remain in `hUnpub`, and that `nonChalDecap`,
   `extSpecs`/`extFinalSteps`/`extProj`/`extInit`, and
   `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand` remain witness-chosen
   here; the Wave 11 `ImplicitHq` stack already bypasses `LiveHop12Witness` completely.
3. **Spec-fidelity bridges** (`uniform_foOutput_pkeRand_eq`, `uniform_foTable_pkeRand_eq`,
   `kopis_serializePk_bijective`) — *proven*. Formalizes that taking the second half of a uniform
   64-byte `DOMSEP_FO` output preserves exact uniformity, and packages bijectivity of Kopis's
   wire public-key encodings (distinguishing them from external note-layer `checkNote`).

## Residual assumptions not discharged here

* Seed-visible `M`-key OW-CPA and Decision-MLWR (in `implOwCpaAdversary`, `encodePk` exposes the
  raw seed `rho_j`, so `seeded_mKeyOwCpa_of_matrix_le` does not apply to it).
* Deployed deterministic `H_kg`, `TurboSHAKE256`, `BLAKE2b-256`, AEAD IND-CPA/INT-CTXT/`εFresh`,
  selective challenge scope, `Stage1LeafCTContracts`, and external note-layer `checkNote`.
-/

namespace Xiphos.QROM

open Xiphos.Kopis Xiphos.Oracle Xiphos.Security Xiphos.Spec
open scoped ENNReal

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Seeded single-guess OW-CPA bridge -/

section OwBridge

variable {Secret EncSecret Seed Matrix Sample CtU CtMask CtTag Msg FoRand : Type*}
  [Fintype Seed] [Nonempty Seed] [Fintype Msg] [Nonempty Msg] [DecidableEq Msg]
  [Fintype FoRand] [Nonempty FoRand] {M : ℕ}

/-- Seeded single-guess `M`-key OW-CPA game sampling `rStar ← uniform FoRand` and expanding it
via `genSecret rStar`. Matches the exact OW experiment inside `implicitHqPerBitBound`,
`implicitHqGoodCoinsPerBitBound`, and `liveOwStepBound_le_owCpa_sqrt` definitionally. -/
noncomputable def seededOwCpaGame
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) : PMF Bool :=
  (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
    (uniform Msg).bind fun mStar =>
      (uniform FoRand).bind fun rStar =>
        (B.guess inst (pke.encrypt (genMat (inst.1 B.challengeIdx)) (inst.2 B.challengeIdx)
          (genSecret rStar) mStar)).map fun m' => decide (mStar = m')

/-- Distinguisher separating `(uniform FoRand).map genSecret` from `pke.encSecretDist` by running
the seeded single-guess `M`-key OW-CPA experiment with a supplied ephemeral secret `s'`. -/
noncomputable def owGenSecretDist
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) : EncSecret → PMF Bool :=
  fun s' =>
    (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
      (uniform Msg).bind fun mStar =>
        (B.guess inst (pke.encrypt (genMat (inst.1 B.challengeIdx)) (inst.2 B.challengeIdx)
          s' mStar)).map fun m' => decide (mStar = m')

private theorem seededOwCpaGame_eq_bind_owGenSecretDist
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    seededOwCpaGame pke genMat genSecret B =
      ((uniform FoRand).map genSecret).bind (owGenSecretDist pke genMat B) := by
  unfold seededOwCpaGame owGenSecretDist
  rw [PMF.bind_map]
  calc (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind (fun inst =>
          (uniform Msg).bind fun mStar => (uniform FoRand).bind fun rStar =>
            (B.guess inst (pke.encrypt (genMat (inst.1 B.challengeIdx)) (inst.2 B.challengeIdx)
              (genSecret rStar) mStar)).map fun m' => decide (mStar = m'))
      = (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind (fun inst =>
          (uniform FoRand).bind fun rStar => (uniform Msg).bind fun mStar =>
            (B.guess inst (pke.encrypt (genMat (inst.1 B.challengeIdx)) (inst.2 B.challengeIdx)
              (genSecret rStar) mStar)).map fun m' => decide (mStar = m')) :=
        congrArg ((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind ·)
          (funext fun _ => PMF.bind_comm _ _ _)
    _ = _ := PMF.bind_comm _ _ _

private theorem mKeyOwCpaGame_ofSeeded_eq_bind_owGenSecretDist
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    mKeyOwCpaGame (pke.ofSeeded genMat) B =
      pke.encSecretDist.bind (owGenSecretDist pke genMat B) := by
  unfold mKeyOwCpaGame MKeyPkeScheme.ofSeeded owGenSecretDist
  calc (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind (fun inst =>
          (uniform Msg).bind fun mStar => pke.encSecretDist.bind fun s' =>
            (B.guess inst (pke.encrypt (genMat (inst.1 B.challengeIdx)) (inst.2 B.challengeIdx)
              s' mStar)).map fun m' => decide (mStar = m'))
      = (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind (fun inst =>
          pke.encSecretDist.bind fun s' => (uniform Msg).bind fun mStar =>
            (B.guess inst (pke.encrypt (genMat (inst.1 B.challengeIdx)) (inst.2 B.challengeIdx)
              s' mStar)).map fun m' => decide (mStar = m')) :=
        congrArg ((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind ·)
          (funext fun _ => PMF.bind_comm _ _ _)
    _ = _ := PMF.bind_comm _ _ _

/-- Exact `PMF` distance identity between seeded single-guess OW-CPA and sampler-based
`mKeyOwCpaGame (pke.ofSeeded genMat) B`: the difference is `samplerDistAdvantage` for
`owGenSecretDist`. -/
theorem pmfDist_seededOwCpaGame_mKeyOwCpaGame_eq
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    pmfDist (seededOwCpaGame pke genMat genSecret B) (mKeyOwCpaGame (pke.ofSeeded genMat) B) =
      samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B) := by
  rw [seededOwCpaGame_eq_bind_owGenSecretDist, mKeyOwCpaGame_ofSeeded_eq_bind_owGenSecretDist]
  rfl

/-- **Seeded-to-sampler OW-CPA bridge (two-sided).** Replacing `genSecret rStar` (for uniform
`rStar`) with `pke.encSecretDist` in `mKeyOwCpaGame` shifts the win probability by at most
`samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B)`. -/
theorem seededOwCpaGame_dist_mKeyOwCpaGame_le
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    |(seededOwCpaGame pke genMat genSecret B true).toReal -
      (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal| ≤
      (samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B)).toReal := by
  rw [← pmfDist_seededOwCpaGame_mKeyOwCpaGame_eq]
  exact (pmfDist_toReal_eq_abs _ _).le

/-- One-sided `ℝ≥0∞` bound relating `seededOwCpaGame` to `mKeyOwCpaGame (pke.ofSeeded genMat)`. -/
theorem seededOwCpaGame_le_mKeyOwCpaGame_add_sampler
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    seededOwCpaGame pke genMat genSecret B true ≤
      mKeyOwCpaGame (pke.ofSeeded genMat) B true +
        samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B) := by
  rw [← pmfDist_seededOwCpaGame_mKeyOwCpaGame_eq]
  exact le_add_pmfDist _ _

/-- Square-root corollary of `seededOwCpaGame_dist_mKeyOwCpaGame_le`: splits
`√Pr[seededOw]` into `√Pr[mKeyOw] + √Adv_sampler`. -/
theorem sqrt_seededOwCpaGame_le_add_sqrt_sampler
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    Real.sqrt (seededOwCpaGame pke genMat genSecret B true).toReal ≤
      Real.sqrt (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal +
        Real.sqrt
          (samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B)).toReal := by
  have hle : (seededOwCpaGame pke genMat genSecret B true).toReal ≤
      (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal +
        (samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B)).toReal := by
    have h := seededOwCpaGame_dist_mKeyOwCpaGame_le pke genMat genSecret B
    linarith [le_abs_self ((seededOwCpaGame pke genMat genSecret B true).toReal -
      (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal)]
  have hsub : Real.sqrt ((mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal +
        (samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B)).toReal) ≤
      Real.sqrt (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal +
        Real.sqrt
          (samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B)).toReal := by
    have hnn1 : 0 ≤ (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal := ENNReal.toReal_nonneg
    have hnn2 : 0 ≤ (samplerDistAdvantage genSecret pke.encSecretDist
        (owGenSecretDist pke genMat B)).toReal := ENNReal.toReal_nonneg
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (mKeyOwCpaGame (pke.ofSeeded genMat) B true).toReal)
      (Real.sqrt_nonneg (samplerDistAdvantage genSecret pke.encSecretDist
        (owGenSecretDist pke genMat B)).toReal)]
  exact (Real.sqrt_le_sqrt hle).trans hsub

/-- **Seeded single-guess OW-CPA to Decision-MLWR decomposition.** Chains
`seededOwCpaGame_le_mKeyOwCpaGame_add_sampler` with `mKey_owCpa_prob_le` into four explicit terms:
`seededMlwrAdvantage` (`M`-block keys), `mlwrAdvantage` (`1`-block encryption), `|Msg|⁻¹`, and
`samplerDistAdvantage` (separating `genSecret` on uniform `FoRand` from `pke.encSecretDist`). -/
theorem seededOwCpaGame_le_seededMlwr
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix) (genSecret : FoRand → EncSecret)
    (B : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M) :
    seededOwCpaGame pke genMat genSecret B true ≤
      seededMlwrAdvantage pke.keyCfg genMat M
        (mKeyKeysDistinguisher (pke.ofSeeded genMat) B.toListAdversary) +
      mlwrAdvantage (pke.ofSeeded genMat).encMlwrConfig 1
        (mKeyCtDistinguisher (pke.ofSeeded genMat) B.toListAdversary) +
      (Fintype.card Msg : ℝ≥0∞)⁻¹ +
      samplerDistAdvantage genSecret pke.encSecretDist (owGenSecretDist pke genMat B) := by
  have h1 := seededOwCpaGame_le_mKeyOwCpaGame_add_sampler pke genMat genSecret B
  have h2 := mKey_owCpa_prob_le (pke.ofSeeded genMat) B
  refine h1.trans ((add_le_add_left h2 _).trans_eq rfl)

/-- **Seeded-to-matrix `M`-key OW-CPA bridge (for matrix-only adversaries).** When `B` accesses
every seed `rho_j` strictly through `genMat rho_j`, `mKeyOwCpaGame (pke.ofSeeded genMat) B` is
within one `genMatDistAdvantage` of matrix-only `mKeyOwCpaGame pke Bmat`. Does **not** apply to
`implOwCpaAdversary`, whose `encodePk` exposes raw seeds `rho_j`. -/
theorem seeded_mKeyOwCpa_of_matrix_le
    [Fintype Matrix] [Nonempty Matrix]
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag Msg)
    (genMat : Seed → Matrix)
    (Bmat : MKeyOwCpaAdversary Matrix Sample CtU CtTag Msg M) :
    let Bseed : MKeyOwCpaAdversary Seed Sample CtU CtTag Msg M :=
      ⟨Bmat.challengeIdx, fun inst ct => Bmat.guess (fun j => genMat (inst.1 j), inst.2) ct⟩
    mKeyOwCpaGame (pke.ofSeeded genMat) Bseed true ≤
      mKeyOwCpaGame pke Bmat true +
      genMatDistAdvantage M genMat (fun A =>
        pke.keyCfg.secretDist.bind fun s =>
          (uniform Msg).bind fun m =>
            pke.encSecretDist.bind fun s' =>
              (Bmat.guess (A, fun j => pke.keyCfg.roundProd (A j) s)
                (pke.encrypt (A Bmat.challengeIdx)
                  (pke.keyCfg.roundProd (A Bmat.challengeIdx) s) s' m)).map
                fun m' => decide (m = m')) := by
  intro Bseed
  have hR : mKeyOwCpaGame (pke.ofSeeded genMat) Bseed =
      ((uniform (Fin M → Seed)).map fun r j => genMat (r j)).bind fun A =>
        pke.keyCfg.secretDist.bind fun s =>
          (uniform Msg).bind fun m =>
            pke.encSecretDist.bind fun s' =>
              (Bmat.guess (A, fun j => pke.keyCfg.roundProd (A j) s)
                (pke.encrypt (A Bmat.challengeIdx)
                  (pke.keyCfg.roundProd (A Bmat.challengeIdx) s) s' m)).map
                fun m' => decide (m = m') := by
    simp only [mKeyOwCpaGame, MKeyPkeScheme.ofSeeded, mlwrRealDist, MLWRConfig.ofSeeded, Bseed,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  have hM : mKeyOwCpaGame pke Bmat =
      (uniform (Fin M → Matrix)).bind fun A =>
        pke.keyCfg.secretDist.bind fun s =>
          (uniform Msg).bind fun m =>
            pke.encSecretDist.bind fun s' =>
              (Bmat.guess (A, fun j => pke.keyCfg.roundProd (A j) s)
                (pke.encrypt (A Bmat.challengeIdx)
                  (pke.keyCfg.roundProd (A Bmat.challengeIdx) s) s' m)).map
                fun m' => decide (m = m') := by
    simp only [mKeyOwCpaGame, mlwrRealDist, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hR, hM]
  exact le_add_pmfDist _ _

end OwBridge

/-! ### Instantiation on `ImplicitHq` and `LiveCapstone` -/

section ImplicitHqOwBridge

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.SecretVec] [DecidableEq T.SecretVec]
  [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]

/-- The exact OW-CPA summand appearing in both `implicitHqPerBitBound` and
`implicitHqGoodCoinsPerBitBound`, rewritten through `seededOwCpaGame`. -/
noncomputable def implicitHqOwTerm (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
    2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      Real.sqrt ((seededOwCpaGame br.pke br.genMat br.genSecret
        (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos) true).toReal)
  else 0

omit [Fintype T.SecretVec] [DecidableEq T.SecretVec] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- Bridges `implicitHqOwTerm` directly to sampler-based `mKeyOwCpaGame (br.pke.ofSeeded br.genMat)`
plus an explicit `√samplerDistAdvantage` term (zero loss of generality; `0` when
`A.qRO .H_FO + A.qRO .H_ss = 0`). -/
theorem implicitHqOwTerm_le_mKeyOwCpa_sqrt (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    implicitHqOwTerm cfg br A b ≤
      if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
        2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
          (Real.sqrt ((mKeyOwCpaGame (br.pke.ofSeeded br.genMat)
              (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos) true).toReal) +
            Real.sqrt ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
              (owGenSecretDist br.pke br.genMat
                (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos))).toReal))
      else 0 := by
  unfold implicitHqOwTerm
  split_ifs with hqOwPos
  · exact mul_le_mul_of_nonneg_left
      (sqrt_seededOwCpaGame_le_add_sqrt_sampler br.pke br.genMat br.genSecret _) (by positivity)
  · exact le_rfl

omit [Fintype T.SecretVec] [DecidableEq T.SecretVec] [Fintype CtTag] [Nonempty CtTag] in
/-- Per-bit bound obtained by replacing the seeded OW term in `implicitHqPerBitBound` with
`mKeyOwCpaGame (br.pke.ofSeeded br.genMat)` plus `√samplerDistAdvantage`. -/
theorem implicitHqPerBitBound_le_mKeyOwCpa (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ) :
    implicitHqPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh ≤
      implicitHqPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh -
        implicitHqOwTerm cfg br A b +
        (if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
          2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (Real.sqrt ((mKeyOwCpaGame (br.pke.ofSeeded br.genMat)
                (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos) true).toReal) +
              Real.sqrt ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
                (owGenSecretDist br.pke br.genMat
                  (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos))).toReal))
        else 0) := by
  linarith [implicitHqOwTerm_le_mKeyOwCpa_sqrt cfg br A b]

omit [Fintype T.SecretVec] [DecidableEq T.SecretVec] [Fintype CtTag] [Nonempty CtTag] in
/-- Per-bit bound obtained by replacing the seeded OW term in `implicitHqGoodCoinsPerBitBound`
with `mKeyOwCpaGame (br.pke.ofSeeded br.genMat)` plus `√samplerDistAdvantage`. -/
theorem implicitHqGoodCoinsPerBitBound_le_mKeyOwCpa (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ) :
    implicitHqGoodCoinsPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh ≤
      implicitHqGoodCoinsPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh -
        implicitHqOwTerm cfg br A b +
        (if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
          2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
            (Real.sqrt ((mKeyOwCpaGame (br.pke.ofSeeded br.genMat)
                (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos) true).toReal) +
              Real.sqrt ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
                (owGenSecretDist br.pke br.genMat
                  (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos))).toReal))
        else 0) := by
  linarith [implicitHqOwTerm_le_mKeyOwCpa_sqrt cfg br A b]

omit [Fintype T.SecretVec] [DecidableEq T.SecretVec] in
/-- **Implicit-`H_q(ct)` capstone restated against sampler-based `mKeyOwCpaGame`.** Same
hypotheses and game chain as `honest_implicit_hq_ind_cca2_u12_prob_le`; replaces each bit's seeded
OW term with `2 * (q_FO + q_ss) * (√mKeyOwCpaGame + √samplerDistAdvantage)` over
`br.pke.ofSeeded br.genMat` (further reducible into four terms by `seededOwCpaGame_le_seededMlwr`).
-/
theorem honest_implicit_hq_ind_cca2_u12_mKeyOwCpa_prob_le
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    {admissiblePk : T.Pk → Prop}
    {εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (hbadKey : badPublishedKeyProb cfg admissiblePk ≤ εBadKey)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let mKeyOwTerm (b : Bool) : ℝ :=
      if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
        2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
          (Real.sqrt ((mKeyOwCpaGame (br.pke.ofSeeded br.genMat)
              (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos) true).toReal) +
            Real.sqrt ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
              (owGenSecretDist br.pke br.genMat
                (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos))).toReal))
      else 0
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      (implicitHqPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh -
        implicitHqOwTerm cfg br A false + mKeyOwTerm false) +
      (implicitHqPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh -
        implicitHqOwTerm cfg br A true + mKeyOwTerm true) +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  have h := honest_implicit_hq_ind_cca2_u12_prob_le cfg br A hspreadUnpub hspread hbadKey hdfr hfresh
  have h0 := implicitHqPerBitBound_le_mKeyOwCpa cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh
  have h1 := implicitHqPerBitBound_le_mKeyOwCpa cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh
  linarith

omit [Fintype T.SecretVec] [DecidableEq T.SecretVec] in
/-- **Linear-in-`δ` `goodCoins` capstone restated against sampler-based `mKeyOwCpaGame`.** Same
hypotheses and game chain as `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le`; replaces each
bit's seeded OW term with `2 * (q_FO + q_ss) * (√mKeyOwCpaGame + √samplerDistAdvantage)` over
`br.pke.ofSeeded br.genMat` (further reducible into four terms by `seededOwCpaGame_le_seededMlwr`).
-/
theorem honest_implicit_hq_goodCoins_ind_cca2_u12_mKeyOwCpa_prob_le
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    {admissiblePk : T.Pk → Prop}
    {εSpreadUnpub εSpread εBadKey εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg admissiblePk εSpread)
    (hbadKey : badPublishedKeyProb cfg admissiblePk ≤ εBadKey)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let mKeyOwTerm (b : Bool) : ℝ :=
      if hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss then
        2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
          (Real.sqrt ((mKeyOwCpaGame (br.pke.ofSeeded br.genMat)
              (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos) true).toReal) +
            Real.sqrt ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
              (owGenSecretDist br.pke br.genMat
                (implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos))).toReal))
      else 0
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      (implicitHqGoodCoinsPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey εDfr εFresh -
        implicitHqOwTerm cfg br A false + mKeyOwTerm false) +
      (implicitHqGoodCoinsPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey εDfr εFresh -
        implicitHqOwTerm cfg br A true + mKeyOwTerm true) +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  have h := honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le cfg br A
    hspreadUnpub hspread hbadKey hdfr hfresh
  have h0 := implicitHqGoodCoinsPerBitBound_le_mKeyOwCpa cfg br A false
    εSpreadUnpub εSpread εBadKey εDfr εFresh
  have h1 := implicitHqGoodCoinsPerBitBound_le_mKeyOwCpa cfg br A true
    εSpreadUnpub εSpread εBadKey εDfr εFresh
  linarith

omit [Fintype T.SecretVec] [DecidableEq T.SecretVec] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- Legacy `LiveCapstone.liveOwStepBound` bridged to sampler-based
`mKeyOwCpaGame (br.pke.ofSeeded br.genMat)` plus `√samplerDistAdvantage`. -/
theorem liveOwStepBound_le_mKeyOwCpa_sqrt (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    let B := liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos
    liveOwStepBound cfg br A msgEnum b ≤
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        (Real.sqrt ((mKeyOwCpaGame (br.pke.ofSeeded br.genMat) B true).toReal) +
          Real.sqrt ((samplerDistAdvantage br.genSecret br.pke.encSecretDist
            (owGenSecretDist br.pke br.genMat B)).toReal)) := by
  have h1 := liveOwStepBound_le_owCpa_sqrt cfg br A msgEnum b hqOwPos
  have h2 := sqrt_seededOwCpaGame_le_add_sqrt_sampler br.pke br.genMat br.genSecret
    (liveOwCpaAdversary cfg br.encodePk br.encodeCt A msgEnum b hqOwPos)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

end ImplicitHqOwBridge

/-! ## Canonical reduction of `LiveHop12Witness` -/

section ReducedHop12

/-- Outer sample context omitting `kStarBits`, `ssStarBits`, and `hKdf` so that `nonChalDecap`
syntactically cannot read the challenge AEAD key, provisional shared secret, or `H_KDF` table. -/
structure HonestCtxNoKSsKdf (T : XiphosTypes) (m : ℕ) where
  /-- Shared Xiphos secret vector `s`. -/
  secretVec : T.SecretVec
  /-- Diversified matrix-seed table `rhoOf : T.Div → T.Seed`. -/
  rhoOf : T.Div → T.Seed
  /-- Challenge encapsulation randomness / PKE message `m*`. -/
  mStar : T.Msg
  /-- Challenge FO randomness bit-vector `r*`. -/
  rStarBits : BitVec m
  /-- Base auxiliary oracle table `H_div`. -/
  hDiv : T.Seed × T.Div → BitVec m
  /-- Base auxiliary oracle table `H_ss`. -/
  hSs : T.Msg × T.CtHash → BitVec m
  /-- Base auxiliary oracle table `H_fb`. -/
  hFb : T.Seed × T.CtHash → BitVec m
  /-- Decompressed ciphertext-hash oracle table `H_ct`. -/
  hCt : T.Ct → BitVec m
  /-- Decompressed public-key-hash oracle table `H_pk`. -/
  hPk : T.Pk → BitVec m
  /-- Base `H_FO` oracle table. -/
  hFO : T.Msg × T.PkHash → BitVec m

/-- Forget `ssStarBits` from `HonestCtxNoSs` to obtain an `HonestCtxNoK` (setting `ssStarBits`
to `0#m`, since `canonicalKdfDecap` ignores it). -/
def HonestCtxNoSs.toNoK {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoSs T m) : HonestCtxNoK T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, 0#m,
   ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hKdf, ctx.hCt, ctx.hPk, ctx.hFO⟩

/-- Forget `ssStarBits` and `hKdf` from `HonestCtxNoK` to obtain an `HonestCtxNoKSsKdf`. -/
def HonestCtxNoK.toNoKSsKdf {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoK T m) :
    HonestCtxNoKSsKdf T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits,
   ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hCt, ctx.hPk, ctx.hFO⟩

/-- Forget `kStarBits` from `HonestCtxNoSsKdf` to obtain an `HonestCtxNoKSsKdf`. -/
def HonestCtxNoSsKdf.toNoKSsKdf {T : XiphosTypes} {m : ℕ} (ctx : HonestCtxNoSsKdf T m) :
    HonestCtxNoKSsKdf T m :=
  ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits,
   ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hCt, ctx.hPk, ctx.hFO⟩

/-- Forget `kStarBits`, `ssStarBits`, and `hKdf` from an `HonestSample`. -/
def HonestSample.toNoKSsKdf {T : XiphosTypes} {m : ℕ} (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) :
    HonestCtxNoKSsKdf T m :=
  ⟨smp.secretVec, smp.rhoOf, smp.mStar, smp.rStarBits,
   smp.hDiv, smp.hSs, smp.hFb, hCt, hPk, hFO⟩

/-- Re-encryption and `checkNote` check under a supplied AEAD key `k`, matching `decapU12With`
(`Xiphos.Security.Model`) on challenge-ciphertext forgery branches. -/
def canonicalFoCheckWithKey {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (k : T.AeadKey) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  match cfg.alg.aeadDecrypt k q.aeadCt with
  | none => .botStage1
  | some pt =>
    let msg := cfg.alg.pkeDecrypt s q.ctX
    let d := cfg.alg.extractDiv pt
    let pkD := cfg.alg.derivePk s (rhoOf d)
    let pkhD := cfg.codec.toPkHashEquiv (hPk pkD)
    let rPrime := cfg.codec.toFoRandEquiv (hFO (msg, pkhD))
    let ctPrime := cfg.alg.pkeEncrypt rPrime pkD msg
    if q.ctX = ctPrime then
      match cfg.alg.checkNote cfg.ivkC q.epk pt with
      | none => .botStage2
      | some n => .note n
    else .botStage1

/-- Canonical `diffOtherDecap`: returns `.botStage1` on the challenge ciphertext `ctStar` and
delegates all other ciphertexts to `nonChalDecap` (without exposing `kStar`, `ssStar`, or `hKdf`). -/
def canonicalDiffOtherDecap {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSsKdf T m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = (ctx.withSsKdf 0#m (fun _ => 0#m)).challengeCt cfg then .botStage1
  else nonChalDecap ctx.toNoKSsKdf q

/-- Canonical `intRealDecap`: executes `canonicalFoCheckWithKey` under `kStar` on
`isSameEpkForgery` queries and delegates elsewhere to `intOtherDecap`. -/
def canonicalIntRealDecap {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m) (b : Bool)
    (intOtherDecap : HonestCtxNoK T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoK T m) (kStar : T.AeadKey) (q : DecapQuery T) : U12Outcome T.Note :=
  let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
  let qStar : DecapQuery T :=
    ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
  if isSameEpkForgery qStar q then
    canonicalFoCheckWithKey cfg ctx.secretVec ctx.rhoOf ctx.hPk ctx.hFO kStar q
  else intOtherDecap ctx q

/-- `canonicalIntRealDecap` automatically satisfies `LiveHop12Witness.hSameAgree`. -/
theorem canonicalIntRealDecap_agree {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (b : Bool) (intOtherDecap : HonestCtxNoK T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoK T m) (kStar : T.AeadKey) (q : DecapQuery T)
    (h : ¬ (isSameEpkForgery
      ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b),
        (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt cfg⟩ q ∧
      (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) :
    canonicalIntRealDecap cfg b intOtherDecap ctx kStar q =
      guardSameEpkOracle
        ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b),
          (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt cfg⟩
        (intOtherDecap ctx) q := by
  unfold canonicalIntRealDecap guardSameEpkOracle
  by_cases hf : isSameEpkForgery
      ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b),
        (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt cfg⟩ q
  · rw [ite_eq_left hf, ite_eq_left hf]
    have hnone : cfg.alg.aeadDecrypt kStar q.aeadCt = none := by
      cases hd : cfg.alg.aeadDecrypt kStar q.aeadCt with
      | none => rfl
      | some pt => exact absurd ⟨hf, by simp [hd]⟩ h
    simp [canonicalFoCheckWithKey, hnone]
  · rw [ite_eq_right hf, ite_eq_right hf]

/-- Canonical `diffRealDecap`: executes `canonicalFoCheckWithKey` under the real `hKdf` key on
`isDiffEpkForgery` queries and delegates elsewhere to `diffOtherDecap`. -/
def canonicalDiffRealDecap {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m) (b : Bool)
    (diffOtherDecap : HonestCtxNoSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSsKdf T m) (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
  let pv := honestView cfg smp b
  if isDiffEpkForgery pv.challenge q then
    let k := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))
    canonicalFoCheckWithKey cfg ctx.secretVec ctx.rhoOf ctx.hPk ctx.hFO k q
  else diffOtherDecap ctx q

/-- `canonicalDiffRealDecap` automatically satisfies `LiveHop12Witness.hDiffAgree`. -/
theorem canonicalDiffRealDecap_agree {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (b : Bool) (diffOtherDecap : HonestCtxNoSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSsKdf T m) (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T)
    (h : ¬ (isDiffEpkForgery
      (honestView cfg (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf) b).challenge q ∧
      (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt).isSome)) :
    canonicalDiffRealDecap cfg b diffOtherDecap ctx ss hKdf q =
      guardDiffEpkOracle
        (honestView cfg (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf) b).challenge
        (diffOtherDecap ctx) q := by
  unfold canonicalDiffRealDecap guardDiffEpkOracle
  by_cases hf : isDiffEpkForgery
      (honestView cfg (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf) b).challenge q
  · rw [ite_eq_left hf, ite_eq_left hf]
    have hnone : cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
        (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt = none := by
      cases hd : cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
          (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt with
      | none => rfl
      | some pt => exact absurd ⟨hf, by simp [hd]⟩ h
    simp [canonicalFoCheckWithKey, hnone]
  · rw [ite_eq_right hf, ite_eq_right hf]

/-- Canonical `intOtherDecap`: derives the same-`epk`-guarded oracle directly from
`canonicalDiffRealDecap` and `canonicalDiffOtherDecap`. -/
def canonicalIntOtherDecap {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoK T m) (q : DecapQuery T) : U12Outcome T.Note :=
  canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
    ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, 0#m,
     ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hCt, ctx.hPk, ctx.hFO⟩
    (cfg.codec.toSharedSecretEquiv ctx.ssStarBits) ctx.hKdf q

/-- Pointwise agreement linking `hSameEnd` and `hDiffStart`: wrapping `canonicalIntOtherDecap` in
`guardSameEpkOracle` yields `canonicalDiffRealDecap` identically on every sample `smp`. -/
theorem canonicalIntOtherDecap_guardSame_eq_diffReal {T : XiphosTypes} {M m : ℕ}
    (cfg : HonestQromConfig T M m) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (q : DecapQuery T) :
    let ctxK : HonestCtxNoK T m :=
      ⟨smp.secretVec, smp.rhoOf, smp.mStar, smp.rStarBits, smp.ssStarBits,
       smp.hDiv, smp.hSs, smp.hFb, smp.hKdf, hCt, hPk, hFO⟩
    let ctxSK : HonestCtxNoSsKdf T m :=
      ⟨smp.secretVec, smp.rhoOf, smp.mStar, smp.rStarBits, smp.kStarBits,
       smp.hDiv, smp.hSs, smp.hFb, hCt, hPk, hFO⟩
    guardSameEpkOracle (smp.challengeQuery cfg b)
      (canonicalIntOtherDecap cfg b nonChalDecap ctxK) q =
    canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
      ctxSK (cfg.codec.toSharedSecretEquiv smp.ssStarBits) smp.hKdf q := by
  let _ : DecidableEq T.Ct := T.decEqCt
  intro ctxK ctxSK
  unfold guardSameEpkOracle canonicalIntOtherDecap canonicalDiffRealDecap canonicalDiffOtherDecap
  by_cases hsame : isSameEpkForgery (smp.challengeQuery cfg b) q
  · rw [ite_eq_left hsame]
    have hndiff : ¬ isDiffEpkForgery
        (honestView cfg (ctxSK.withSsKdf (cfg.codec.toSharedSecretEquiv.symm
          (cfg.codec.toSharedSecretEquiv smp.ssStarBits)) smp.hKdf) b).challenge q :=
      fun hd => hd.2 hsame.2.1
    rw [ite_eq_right hndiff]
    have hct : q.ctX = (ctxSK.withSsKdf 0#m (fun _ => 0#m)).challengeCt cfg := hsame.1
    rw [ite_eq_left hct]
  · rw [ite_eq_right hsame]
    rfl

/-- Canonical `ss*`-free decryption oracle for the compiled `H_KDF` hidden-fiber algorithm.
On `isSameEpkForgery`, it runs `canonicalFoCheckWithKey` under `k*` with the programmed `H_FO`
table `smp.programHFO cfg ctx.hPk ctx.hFO` (which does not depend on `ssStarBits`).
On `isDiffEpkForgery`, it derives `kDiff` from unprogrammed `ctx.hSs` and `ctx.hKdf` (matching
`canonicalKdfAlg`'s tables since `programHKdf` leaves `epk ≠ epk*` unchanged) and runs
`canonicalFoCheckWithKey` with `smp.programHFO`. It rejects `qStar` with `.botStage1` and
delegates `q.ctX ≠ ctStar` to `nonChalDecap`. -/
def canonicalKdfDecap {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSs T m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  let kStar := cfg.codec.toAeadKeyEquiv ctx.kStarBits
  let smp := ctx.toNoK.withK ctx.kStarBits
  let hFOProg := smp.programHFO cfg ctx.hPk ctx.hFO
  let qStar : DecapQuery T :=
    ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
  if isSameEpkForgery qStar q then
    canonicalFoCheckWithKey cfg ctx.secretVec ctx.rhoOf ctx.hPk hFOProg kStar q
  else if isDiffEpkForgery qStar q then
    let msg := cfg.alg.pkeDecrypt ctx.secretVec q.ctX
    let cth := cfg.codec.toCtHashEquiv (ctx.hCt q.ctX)
    let ssX := cfg.codec.toSharedSecretEquiv (ctx.hSs (msg, cth))
    let kDiff := cfg.codec.toAeadKeyEquiv (ctx.hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    canonicalFoCheckWithKey cfg ctx.secretVec ctx.rhoOf ctx.hPk hFOProg kDiff q
  else if q.ctX = smp.challengeCt cfg then .botStage1
  else nonChalDecap ctx.toNoK.toNoKSsKdf q

section CanonicalKdf

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- Canonical single-oracle `H_KDF` algorithm compiled directly from `A` via
`projectToSingleOracle`, eliminating the witness-chosen `kdfAlg` field and free type `Z_int`.
Keeps `.H_FO` programmed with `rStarBits` and leaves `.H_ss` at the uniform base table `ctx.hSs`
rather than a sentinel `0#m` (since `HonestCtxNoSs` omits `ssStarBits`). -/
noncomputable def canonicalKdfAlg (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSs T m) :
    LiveKdfQAlg T m (A.qRO .H_KDF)
      (ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) :=
  let smp0 := ctx.withSs 0#m
  let B := A.toInteractiveQAlg (honestView cfg smp0 b)
  let H_rest := dropOracle
    (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk
      (smp0.programHFO cfg ctx.hPk ctx.hFO) ctx.hKdf) .H_KDF
  projectToSingleOracle B .H_KDF H_rest (fun _ => canonicalKdfDecap cfg b nonChalDecap ctx)

/-- Canonical measurement projector for `canonicalKdfAlg`, compiled via `projectOutProj` and
masked by `pkHashNoColl cfg (ctx.withSs 0#m) ctx.hPk` to match `probHonestGame1NoColl` and
`reducedProbSameStart`. Because `pkHashNoColl` ignores `ssStarBits`, the mask is constant across
the `ss` fiber. -/
noncomputable def canonicalKdfProj (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSs T m) :
    QState (LiveKdfDom T × BitVec m ×
        ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) →ₗ[ℂ]
      QState (LiveKdfDom T × BitVec m ×
        ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF) :=
  if pkHashNoColl cfg (ctx.withSs 0#m) ctx.hPk then
    projectOutProj (A.toInteractiveQAlg (honestView cfg (ctx.withSs 0#m) b)) .H_KDF
      (fun _ => canonicalKdfDecap cfg b nonChalDecap ctx)
  else 0

/-- `canonicalKdfProj` is always an orthogonal projector (both branches are projectors). -/
theorem canonicalKdfProj_isProj (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note)
    (ctx : HonestCtxNoSs T m) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    IsProj (canonicalKdfProj cfg A b nonChalDecap ctx) := by
  unfold canonicalKdfProj
  split_ifs
  · exact projectOutProj_isProj _ _ _
  · exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩

/-- Derived `probNoUnpub` evaluated from `canonicalKdfAlg` and `canonicalKdfProj` against the
structurally pinned `programHKdf` table. -/
noncomputable def reducedProbNoUnpub (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note) : ℝ :=
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑' ctx : HonestCtxNoSs T m, (honestCtxNoSsDist cfg ctx).toReal *
    ((∑ ss : T.SharedSecret, measProb (canonicalKdfProj cfg A b nonChalDecap ctx)
      (runQAlgBitVec (canonicalKdfAlg cfg A b nonChalDecap ctx)
        ((ctx.withSs (cfg.codec.toSharedSecretEquiv.symm ss)).programHKdf cfg))) /
      (Fintype.card T.SharedSecret : ℝ))

/-- Derived `probKdfGuard` evaluated from `canonicalKdfAlg` and `canonicalKdfProj` against the
unprogrammed base table `ctx.hKdf`. -/
noncomputable def reducedProbKdfGuard (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note) : ℝ :=
  ∑' ctx : HonestCtxNoSs T m, (honestCtxNoSsDist cfg ctx).toReal *
    measProb (canonicalKdfProj cfg A b nonChalDecap ctx)
      (runQAlgBitVec (canonicalKdfAlg cfg A b nonChalDecap ctx) ctx.hKdf)

/-- Derived `probSameStart` evaluated on `honestGame3Tables` with `canonicalIntRealDecap`. -/
noncomputable def reducedProbSameStart (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
    ((∑ kStar : T.AeadKey,
      let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
      let qStar : DecapQuery T :=
        ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
      let pv : PublicView T M :=
        ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
      if pkHashNoColl cfg smp ctx.hPk then
        interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => canonicalIntRealDecap cfg b (canonicalIntOtherDecap cfg b nonChalDecap)
            ctx kStar)
      else 0) / (Fintype.card T.AeadKey : ℝ))

/-- Derived `probSameGuard` evaluated on `honestGame3Tables` with `guardSameEpkOracle` wrapping
`canonicalIntOtherDecap`. -/
noncomputable def reducedProbSameGuard (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  ∑' ctx : HonestCtxNoK T m, (honestCtxNoKDist cfg ctx).toReal *
    ((∑ kStar : T.AeadKey,
      let smp := ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)
      let qStar : DecapQuery T :=
        ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), smp.challengeCt cfg⟩
      let pv : PublicView T M :=
        ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
      if pkHashNoColl cfg smp ctx.hPk then
        interactiveProb (A.toInteractiveQAlg pv) (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => guardSameEpkOracle qStar (canonicalIntOtherDecap cfg b nonChalDecap ctx))
      else 0) / (Fintype.card T.AeadKey : ℝ))

/-- Derived `probGuarded` evaluated on `honestGame3Tables` with `guardDiffEpkOracle` wrapping
`canonicalDiffOtherDecap`. -/
noncomputable def reducedProbGuarded (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note) : ℝ :=
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  ∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
    ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
      let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
      if pkHashNoColl cfg smp ctx.hPk then
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
          (fun _ => guardDiffEpkOracle (honestView cfg smp b).challenge
            (canonicalDiffOtherDecap cfg nonChalDecap ctx))
      else 0) / ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)))

/-- **Automatic `hSameEnd = hDiffStart` identity.** Because `guardSameEpkOracle` wrapping
`canonicalIntOtherDecap` equals `canonicalDiffRealDecap` pointwise, and both factorings recover
`honestFullDist cfg`, `reducedProbSameGuard` equals the `honestCtxNoSsKdfDist` expectation of
`canonicalDiffRealDecap` identically. -/
theorem reducedProbSameGuard_eq_diffStart (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note) :
    letI : Fintype T.SharedSecret := T.fintypeSharedSecret
    reducedProbSameGuard cfg A b nonChalDecap =
      ∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
        ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
          let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
                ctx ss hKdf)
          else 0) / ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ))) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey
  let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Nonempty T.SharedSecret := T.nonemptySharedSecret
  let F (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame3Tables hCt hPk hFO)
        (fun _ => canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
          ⟨smp.secretVec, smp.rhoOf, smp.mStar, smp.rStarBits, smp.kStarBits,
           smp.hDiv, smp.hSs, smp.hFb, hCt, hPk, hFO⟩
          (cfg.codec.toSharedSecretEquiv smp.ssStarBits) smp.hKdf)
    else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by
      dsimp only [F]; split_ifs
      · exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hlhs : reducedProbSameGuard cfg A b nonChalDecap = honestFullAvg cfg F := by
    rw [honestFullAvg_eq_bind_bernoulli cfg F hF (honestCtxNoKDist cfg)
      (fun ctx => (uniform T.AeadKey).map fun kStar =>
        (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoK_bind cfg)]
    unfold reducedProbSameGuard
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist cfg ctx).toReal * ·) ?_
    rw [show (uniform T.AeadKey).map (fun kStar =>
            (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO)) =
          (uniform T.AeadKey).bind fun kStar =>
            PMF.pure (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO)
        from rfl, PMF.bind_bind]
    simp_rw [PMF.pure_bind]
    rw [pmfBind_bernoulli_true_toReal _ _ (fun kStar => hF _ _ _ _)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun kStar _ => ?_)
    have hqeq : (⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b),
          (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt cfg⟩ : DecapQuery T) =
        (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).challengeQuery cfg b := by
      unfold HonestSample.challengeQuery HonestSample.challengeAeadCt HonestSample.kStar
      simp [HonestCtxNoK.withK]
    have hpv : (⟨cfg.diversifiers,
          fun j => ((ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).pubKeys cfg j).2, cfg.ivkC,
          ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b),
            (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)).challengeCt cfg⟩⟩ :
        PublicView T M) =
        honestView cfg (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)) b := by
      unfold honestView; rw [hqeq]
    dsimp only [F]
    by_cases hnc : pkHashNoColl cfg (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)) ctx.hPk
    · rw [ite_eq_left hnc, ite_eq_left hnc, hpv, hqeq]
      congr 1; funext _ q
      exact canonicalIntOtherDecap_guardSame_eq_diffReal cfg b nonChalDecap
        (ctx.withK (cfg.codec.toAeadKeyEquiv.symm kStar)) ctx.hCt ctx.hPk ctx.hFO q
    · rw [ite_eq_right hnc, ite_eq_right hnc]
  have hrhs : (∑' ctx : HonestCtxNoSsKdf T m, (honestCtxNoSsKdfDist cfg ctx).toReal *
        ((∑ ss : T.SharedSecret, ∑ hKdf : LiveKdfTbl T m,
          let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
                ctx ss hKdf)
          else 0) / ((Fintype.card T.SharedSecret : ℝ) * (Fintype.card (LiveKdfTbl T m) : ℝ)))) =
      honestFullAvg cfg F := by
    rw [honestFullAvg_eq_bind_bernoulli cfg F hF (honestCtxNoSsKdfDist cfg)
      (fun ctx => (uniform T.SharedSecret).bind fun ss =>
        (uniform (LiveKdfTbl T m)).map fun hKdf =>
          (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoSsKdf_bind cfg)]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoSsKdfDist cfg ctx).toReal * ·) ?_
    rw [show (uniform T.SharedSecret).bind (fun ss =>
          (uniform (LiveKdfTbl T m)).map fun hKdf =>
            (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf, ctx.hCt, ctx.hPk, ctx.hFO)) =
          (uniform T.SharedSecret).bind (fun ss =>
            (uniform (LiveKdfTbl T m)).bind fun hKdf =>
              PMF.pure (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf,
                ctx.hCt, ctx.hPk, ctx.hFO)) from rfl,
      PMF.bind_bind]
    have hinner : ∀ ss : T.SharedSecret,
        (((uniform (LiveKdfTbl T m)).bind fun hKdf =>
            bernoulliPMF (F (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf)
              ctx.hCt ctx.hPk ctx.hFO) (hF _ _ _ _).1 (hF _ _ _ _).2) true).toReal =
        (∑ hKdf : LiveKdfTbl T m,
          let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl cfg smp ctx.hPk then
            interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
                ctx ss hKdf)
          else 0) / (Fintype.card (LiveKdfTbl T m) : ℝ) := fun ss => by
      rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf => hF _ _ _ _)]
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
      refine congrArg (· / _) (Finset.sum_congr rfl fun hKdf _ => ?_)
      dsimp only [F]
      simp only [HonestCtxNoSsKdf.withSsKdf, Equiv.apply_symm_apply]
      rw [show (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, ctx.hCt, ctx.hPk, ctx.hFO⟩ : HonestCtxNoSsKdf T m) = ctx
        from rfl]
      congr 1
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun ss _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ ss))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    have hstep : ∀ ss : T.SharedSecret,
        ((uniform T.SharedSecret) ss *
          (((uniform (LiveKdfTbl T m)).bind fun hKdf =>
            PMF.pure (ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf,
              ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
            bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
        (Fintype.card T.SharedSecret : ℝ)⁻¹ *
          ((∑ hKdf : LiveKdfTbl T m,
            let smp := ctx.withSsKdf (cfg.codec.toSharedSecretEquiv.symm ss) hKdf
            if pkHashNoColl cfg smp ctx.hPk then
              interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
                (fun _ => canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg nonChalDecap)
                  ctx ss hKdf)
            else 0) / (Fintype.card (LiveKdfTbl T m) : ℝ)) := fun ss => by
      rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        PMF.bind_bind]
      simp_rw [PMF.pure_bind]
      rw [hinner ss]
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_div, inv_mul_eq_div, div_div, mul_comm]
  exact hlhs.trans hrhs.symm

end CanonicalKdf

/-- **Strictly leaner Hop 1 → 2 witness (`28` fields vs `66` in `LiveHop12Witness`).**
Canonically removes the free workspace type `Z_int` and `38` fields:
* `kdfAlg`, `kdfProj`, `kdfProj_isProj` (compiled via `projectToSingleOracle` / `projectOutProj`);
* `intOtherDecap`, `intRealDecap`, `hSameAgree`, `diffOtherDecap`, `diffRealDecap`, `hDiffAgree`
  (compiled from `nonChalDecap` using `decapU12With`'s FO + `checkNote` checks);
* `probNoUnpub`, `probKdfGuard`, `probSameStart`, `probSameGuard`, `probGuarded`, `probExtracted`,
  `probFfpEnd`, and the matching equality binders `hKdfStart`, `hKdfEnd`, `hSameStart`, `hSameEnd`,
  `hDiffStart`, `hDiffEnd`, `hExtEnd`, `hFfpEnd`;
* `pDiv`, `pPkFiber`, `pRhoColl`, `pPkhColl`, `pSpread`, `hUnpubEq`, `hUnpubDiv`, `hUnpubPkFiber`,
  `hUnpubColl`, `hUnpubSpread` (collapsed into the equivalent single inequality `hUnpub`);
* `εTable13`, `hεTable13`, `hTable13`, `εTable32`, `hεTable32`, `hTable32` (slack variables set to
  the exact differences — this does **not** reduce the underlying Game-1 ↔ Game-3 gap).

Remaining witness-chosen fields: `nonChalDecap`, `extSpecs`/`extFinalSteps`/`extProj`/`extInit`,
and `ffpChain`/`ffpInit`/`ffpPreStep`/`ffpRS`/`ffpLastState`/`ffpReadCand` (Wave 11's `ImplicitHq`
stack already bypasses `LiveHop12Witness` entirely). -/
structure ReducedLiveHop12Witness {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext State_ffp : Type}
    [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp]
    (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (msgEnum : List T.Msg) (b : Bool) where
  /-- Residual non-challenge decryption oracle (syntactically cannot read `kStar`, `ssStar`, or `hKdf`). -/
  nonChalDecap : HonestCtxNoKSsKdf T m → DecapQuery T → U12Outcome T.Note
  /-- Unpublished-diversifier step bound from `probHonestGame1NoColl` to `reducedProbNoUnpub`.
  Inhabited for `qRO = 0` on zero-DFR `r0Alg` at `qD = 0` (`reducedLiveHop12_q0_witness_exists`)
  and `qD = 1` with an active `isDiffEpkForgery` query (`reducedLiveHop12_q1_witness_exists`).
  Universal discharge for `qRO .H_ss ≥ 1` is refuted by an explicit counterexample at
  `r0M1Config` / `r0SsKdfAdv` (`qD = 0, q_ss = 1, b = false, γ = 1`;
  `reducedLiveHop12_q0_qss1_isEmpty`), where `canonicalKdfAlg` and `canonicalKdfDecap` read base
  `ctx.hSs` instead of `programHSs`; an adversary with the same query schedule and zero output
  projector has gap `0`. Nonzero challenge DFR and `nonChalDecap` omitting `ctx.hKdf` also leave
  non-`unpubDivError` gaps at `qD ≥ 1`. -/
  hUnpub : |probHonestGame1NoColl cfg A b - reducedProbNoUnpub cfg A b nonChalDecap| ≤
    unpubDivError M (A.qRO .H_div) (A.qRO .H_pk) qD (2 ^ m) (2 ^ m) γ
  /-- Fresh-key AEAD acceptance bound `ε_fresh`. -/
  εFresh : ℝ
  /-- `εFresh` dominates `aeadFreshAcceptProb cfg.alg c`. -/
  hFresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh
  /-- Round specs for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extSpecs : Fin qD → RoundSpec X_ext Z_ext α_ext m qD
  /-- Suffix steps for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extFinalSteps : List (SuffixStep X_ext Z_ext α_ext m qD)
  /-- Measurement projector for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extProj : CandState X_ext Z_ext α_ext m qD →ₗ[ℂ] CandState X_ext Z_ext α_ext m qD
  /-- Initial state for `CandidateExtraction`'s hybrid (witness-chosen). -/
  extInit : CandState X_ext Z_ext α_ext m qD
  /-- `‖extInit‖ ≤ 1`. -/
  extInit_norm : ‖extInit‖ ≤ 1
  /-- Validity certificate for `CandidateExtraction`'s hybrid. -/
  extValid : HybridValid extSpecs extFinalSteps extProj ((2 : ℝ) ^ γ)⁻¹
  /-- Query-count bound for `CandidateExtraction`'s hybrid. -/
  extQFO : ∀ k : Fin qD, suffixFOSince extSpecs extFinalSteps k.val ≤ A.qRO .H_FO
  /-- Links `reducedProbGuarded` to the start of `CandidateExtraction`'s hybrid. -/
  hExtStart : reducedProbGuarded cfg A b nonChalDecap =
    measProb extProj (hybridDiag extSpecs extFinalSteps 0 extInit)
  /-- `RecordedHybridChain` for the linear `M-FFP-NG` failure reduction (witness-chosen). -/
  ffpChain : RecordedHybridChain State_ffp qD
  /-- Secret-free initial state map on published keys `Fin M → T.Pk`. -/
  ffpInit : (Fin M → T.Pk) → QState State_ffp
  /-- Norm bound on `ffpInit`. -/
  ffpInit_norm : ∀ pub, ‖ffpInit pub‖ ≤ 1
  /-- Secret-free pre-round step map on published keys `Fin M → T.Pk`. -/
  ffpPreStep : (Fin M → T.Pk) → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpPreStep`. -/
  ffpPreStep_contr : ∀ pub i, IsContraction (ffpPreStep pub i)
  /-- Secret-free simulator round operator map on published keys `Fin M → T.Pk`. -/
  ffpRS : (Fin M → T.Pk) → Fin qD → (QState State_ffp →ₗ[ℂ] QState State_ffp)
  /-- Contraction proof for `ffpRS`. -/
  ffpRS_contr : ∀ pub i, IsContraction (ffpRS pub i)
  /-- Secret-free terminal state map on published keys `Fin M → T.Pk`. -/
  ffpLastState : (Fin M → T.Pk) → QState State_ffp
  /-- Norm bound on `ffpLastState`. -/
  ffpLastState_norm : ∀ pub, ‖ffpLastState pub‖ ≤ 1
  /-- Candidate readout function. -/
  ffpReadCand : State_ffp → Option (FfpCandidate (Fin M) T.Msg T.FoRand)
  /-- Honest challenge failure probability `δ_*`. -/
  δStar : ℝ
  /-- `0 ≤ δStar`. -/
  hδStar : 0 ≤ δStar
  /-- `StoppingSimLink` against the pinned `(canonicalMFfpNgGameOfCfg cfg).toGame`. -/
  ffpLink :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Pk := T.decEqPk
    letI : DecidableEq T.Seed := T.decEqSeed
    StoppingSimLink (canonicalMFfpNgGameOfCfg cfg).toGame
      (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr
        ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand)
      ffpChain.roundFailProb δStar
  /-- Swapped-expectation independent-key failure bound `δInd`. -/
  δInd : ℝ
  /-- `mFfpNgGameIndProb (canonicalMFfpNgGameOfCfg cfg).toGame ffpAdv ≤ δInd`. -/
  hFfpInd :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Pk := T.decEqPk
    letI : DecidableEq T.Seed := T.decEqSeed
    mFfpNgGameIndProb (canonicalMFfpNgGameOfCfg cfg).toGame
      (mkSecretFreeMFfpNgAdv ffpInit ffpInit_norm ffpPreStep ffpPreStep_contr
        ffpRS ffpRS_contr ffpLastState ffpLastState_norm ffpReadCand) ≤ δInd
  /-- Links the end of `CandidateExtraction`'s hybrid to `ffpChain.hybridProb 0`. -/
  hFfpStart : measProb extProj (hybridRecord extSpecs extFinalSteps qD extInit) =
    ffpChain.hybridProb 0

section ReducedBridge

variable {T : XiphosTypes} {M m qD γ : ℕ}
  {W X_ext Z_ext α_ext State_ffp : Type}
  [Fintype T.SecretVec] [DecidableEq T.SecretVec]
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
  [Fintype State_ffp]
  {cfg : HonestQromConfig T M m}
  {A : InteractiveXiphosQAdv T M m qD W} {msgEnum : List T.Msg} {b : Bool}

/-- Exact derived `εTable13` gap (removes slack binders; does **not** reduce the gap). -/
noncomputable def ReducedLiveHop12Witness.εTable13
    (R : ReducedLiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (γ := γ) cfg A msgEnum b) : ℝ :=
  |reducedProbKdfGuard cfg A b R.nonChalDecap - reducedProbSameStart cfg A b R.nonChalDecap|

/-- Exact derived `εTable32` gap (removes slack binders; does **not** reduce the gap). -/
noncomputable def ReducedLiveHop12Witness.εTable32
    (R : ReducedLiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (γ := γ) cfg A msgEnum b) : ℝ :=
  |R.ffpChain.hybridProb (Fin.last qD) - probHonestGame2NoColl cfg A msgEnum b|

/-- Compile a `ReducedLiveHop12Witness` into a full `LiveHop12Witness`, fixing `Z_int` to the
canonical `ProjWorkspace` workspace of `projectToSingleOracle`. -/
noncomputable def ReducedLiveHop12Witness.toLiveHop12Witness
    (R : ReducedLiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (γ := γ) cfg A msgEnum b) :
    LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp)
      (Z_int := ProjWorkspace (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD .H_KDF)
      (γ := γ) cfg A msgEnum b where
  probNoUnpub := reducedProbNoUnpub cfg A b R.nonChalDecap
  probKdfGuard := reducedProbKdfGuard cfg A b R.nonChalDecap
  probSameStart := reducedProbSameStart cfg A b R.nonChalDecap
  εTable13 := R.εTable13
  hεTable13 := abs_nonneg _
  hTable13 := le_rfl
  probSameGuard := reducedProbSameGuard cfg A b R.nonChalDecap
  probGuarded := reducedProbGuarded cfg A b R.nonChalDecap
  probExtracted := measProb R.extProj (hybridRecord R.extSpecs R.extFinalSteps qD R.extInit)
  probFfpEnd := R.ffpChain.hybridProb (Fin.last qD)
  εTable32 := R.εTable32
  hεTable32 := abs_nonneg _
  hTable32 := le_rfl
  pDiv := 2 * (A.qRO .H_div : ℝ) / Real.sqrt (2 ^ m : ℝ)
  pPkFiber := 2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ)
  pRhoColl := (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ)
  pPkhColl := (qD : ℝ) * (M : ℝ) / (2 ^ m : ℝ)
  pSpread := (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹
  hUnpubEq := by
    refine R.hUnpub.trans_eq ?_
    unfold unpubDivError
    push_cast
    ring
  hUnpubDiv := le_rfl
  hUnpubPkFiber := le_rfl
  hUnpubColl := le_rfl
  hUnpubSpread := le_rfl
  kdfAlg := canonicalKdfAlg cfg A b R.nonChalDecap
  kdfProj := canonicalKdfProj cfg A b R.nonChalDecap
  kdfProj_isProj := canonicalKdfProj_isProj cfg A b R.nonChalDecap
  hKdfStart := rfl
  hKdfEnd := rfl
  intOtherDecap := canonicalIntOtherDecap cfg b R.nonChalDecap
  intRealDecap := canonicalIntRealDecap cfg b (canonicalIntOtherDecap cfg b R.nonChalDecap)
  hSameAgree := canonicalIntRealDecap_agree cfg b (canonicalIntOtherDecap cfg b R.nonChalDecap)
  hSameStart := rfl
  hSameEnd := rfl
  εFresh := R.εFresh
  hFresh := R.hFresh
  diffOtherDecap := canonicalDiffOtherDecap cfg R.nonChalDecap
  diffRealDecap := canonicalDiffRealDecap cfg b (canonicalDiffOtherDecap cfg R.nonChalDecap)
  hDiffAgree := canonicalDiffRealDecap_agree cfg b (canonicalDiffOtherDecap cfg R.nonChalDecap)
  hDiffStart := reducedProbSameGuard_eq_diffStart cfg A b R.nonChalDecap
  hDiffEnd := rfl
  extSpecs := R.extSpecs
  extFinalSteps := R.extFinalSteps
  extProj := R.extProj
  extInit := R.extInit
  extInit_norm := R.extInit_norm
  extValid := R.extValid
  extQFO := R.extQFO
  hExtStart := R.hExtStart
  hExtEnd := rfl
  ffpChain := R.ffpChain
  ffpInit := R.ffpInit
  ffpInit_norm := R.ffpInit_norm
  ffpPreStep := R.ffpPreStep
  ffpPreStep_contr := R.ffpPreStep_contr
  ffpRS := R.ffpRS
  ffpRS_contr := R.ffpRS_contr
  ffpLastState := R.ffpLastState
  ffpLastState_norm := R.ffpLastState_norm
  ffpReadCand := R.ffpReadCand
  δStar := R.δStar
  hδStar := R.hδStar
  ffpLink := R.ffpLink
  δInd := R.δInd
  hFfpInd := R.hFfpInd
  hFfpStart := R.hFfpStart
  hFfpEnd := rfl

/-- **Conditional Hop 1 → 2 bound from `ReducedLiveHop12Witness`.** Compiles `R` via
`toLiveHop12Witness` and applies `live_hop12_conditional_prob_le`. -/
theorem reduced_live_hop12_conditional_prob_le
    (R : ReducedLiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (γ := γ) cfg A msgEnum b) :
    let W12 := R.toLiveHop12Witness
    letI : Fintype T.Seed := T.fintypeSeed
    letI : DecidableEq T.Pk := T.decEqPk
    letI : DecidableEq T.Seed := T.decEqSeed
    |probHonestGame1 cfg A b - probHonestGame2 cfg A msgEnum b| ≤
      liveHop12Bound (γ := γ) cfg A.qRO (cfg.challengePt b) W12.intCtxtAdv R.εFresh
        W12.ffpGame.toGame W12.ffpAdv R.δInd R.εTable13 R.εTable32 :=
  live_hop12_conditional_prob_le cfg A msgEnum b R.toLiveHop12Witness

end ReducedBridge

end ReducedHop12

/-! ## Concrete `M = 2, qD = 0` inhabitance witness for `ReducedLiveHop12Witness` -/

section Q0Inhabitance

/-- Minimal two-key type suite (`M = 2`, `m = 1`) for testing `pkHashNoColl` masking and
`ReducedLiveHop12Witness` inhabitance. -/
abbrev r0Types : XiphosTypes where
  Seed := BitVec 1
  Div := BitVec 1
  Msg := BitVec 1
  CtHash := BitVec 1
  PkHash := BitVec 1
  SharedSecret := BitVec 1
  FoRand := BitVec 1
  Pk := BitVec 1 × BitVec 1
  Ct := BitVec 1 × BitVec 1 × BitVec 1
  ClassicalIvk := BitVec 1
  ClassicalSS := BitVec 1
  Epk := BitVec 1
  AeadKey := BitVec 1
  AeadCt := BitVec 1
  Plaintext := BitVec 1
  Note := BitVec 1
  SecretVec := BitVec 1
  decEqSeed := inferInstance
  decEqDiv := inferInstance
  decEqMsg := inferInstance
  decEqCtHash := inferInstance
  decEqPkHash := inferInstance
  decEqSharedSecret := inferInstance
  decEqFoRand := inferInstance
  decEqPk := inferInstance
  decEqCt := inferInstance
  decEqClassicalSS := inferInstance
  decEqEpk := inferInstance
  decEqAeadKey := inferInstance
  decEqAeadCt := inferInstance
  decEqNote := inferInstance
  fintypeSeed := inferInstance
  fintypeMsg := inferInstance
  fintypeCtHash := inferInstance
  fintypePkHash := inferInstance
  fintypeSharedSecret := inferInstance
  fintypeFoRand := inferInstance
  fintypeAeadKey := inferInstance
  nonemptySeed := inferInstance
  nonemptyMsg := inferInstance
  nonemptyCtHash := inferInstance
  nonemptyPkHash := inferInstance
  nonemptySharedSecret := inferInstance
  nonemptyFoRand := inferInstance
  nonemptyAeadKey := inferInstance

/-- Exact XOR-mask PKE and OTP AEAD on `r0Types` (zero decryption failure). -/
def r0Alg : XiphosAlg r0Types where
  derivePk s rho := (s ^^^ rho, rho)
  pkSeed pk := pk.2
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt r pk msg := (pk.2, r, pk.1 ^^^ r ^^^ msg)
  pkeDecrypt s ct := ct.2.2 ^^^ ct.2.1 ^^^ (s ^^^ ct.1)
  kaAgree ivk epk := ivk ^^^ epk
  aeadEncrypt k pt := k ^^^ pt
  aeadDecrypt k ct := some (k ^^^ ct)
  extractDiv pt := pt
  checkNote _ _ pt := some pt
  zeroDiv := 0#1

/-- Two-key (`M = 2`, `m = 1`) honest QROM configuration with distinct diversifiers `0#1, 1#1`. -/
noncomputable def r0Config : HonestQromConfig r0Types 2 1 where
  alg := r0Alg
  codec :=
    { toSeedEquiv := Equiv.refl _
      toCtHashEquiv := Equiv.refl _
      toSharedSecretEquiv := Equiv.refl _
      toPkHashEquiv := Equiv.refl _
      toFoRandEquiv := Equiv.refl _
      toAeadKeyEquiv := Equiv.refl _ }
  secretDist := uniform (BitVec 1)
  diversifiers j := BitVec.ofNat 1 j.val
  diversifiers_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  challengeIdx := ⟨0, by decide⟩
  ivkC := 0#1
  epkStar := 0#1
  pt0 := 0#1
  pt1 := 1#1

/-- Zero initial oracle register for `r0Types`. -/
def r0ZeroReg : MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit :=
  (fun j => match j with
    | .H_div => ((0#1, 0#1), 0#1)
    | .H_ct => ((0#1, 0#1, 0#1), 0#1)
    | .H_ss => ((0#1, 0#1), 0#1)
    | .H_fb => ((0#1, 0#1), 0#1)
    | .H_pk => ((0#1, 0#1), 0#1)
    | .H_FO => ((0#1, 0#1), 0#1)
    | .H_KDF => ((0#1, 0#1, 0#1), 0#1),
    ())

/-- Always-accepting zero-query adversary (`qD = 0`, `qRO = 0`, `outProjOf = LinearMap.id`). -/
noncomputable def r0Adv : InteractiveXiphosQAdv r0Types 2 1 0 Unit where
  sched _ := []
  initStateOf _ := QState.basis r0ZeroReg
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  queryExtractOf pv _ _ := pv.challenge
  outProjOf _ _ := LinearMap.id
  outProjOf_isProj _ _ := ⟨rfl, fun _ _ => rfl⟩

/-- `r0Adv` makes zero queries to every random oracle. -/
theorem r0Adv_qRO_eq_zero (i : XiphosOracleId) : r0Adv.qRO i = 0 := by
  change totalQueryCount r0Adv.sched i = 0
  cases i <;> decide

/-- `unpubDivError` vanishes identically for `r0Adv` (`qD = 0`, `qRO = 0`). -/
theorem r0_unpubDivError_eq_zero :
    unpubDivError 2 (r0Adv.qRO .H_div) (r0Adv.qRO .H_pk) 0 (2 ^ 1) (2 ^ 1) 1 = 0 := by
  simp [unpubDivError, r0Adv_qRO_eq_zero]

private theorem r0Adv_interactiveProb_eq_one (pv : PublicView r0Types 2)
    (tbl : LiveTables r0Types 1) (O : Fin 0 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    interactiveProb (r0Adv.toInteractiveQAlg pv) tbl O = 1 := by
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single Fin.elim0]
  · have hsq := sum_norm_sq_branchStateAux (r0Adv.toInteractiveQAlg pv) tbl O 0 (le_refl 0)
    rw [Finset.sum_eq_single Fin.elim0] at hsq
    · change measProb LinearMap.id (branchStateAux (r0Adv.toInteractiveQAlg pv) tbl O 0
        (le_refl 0) Fin.elim0) = 1
      simpa [measProb] using hsq
    · intro qs _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro qs _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem r0_probHonestGame1NoColl_eq_avg (b : Bool) :
    probHonestGame1NoColl r0Config r0Adv b =
      honestFullAvg r0Config (fun smp _ hPk _ =>
        if pkHashNoColl r0Config smp hPk then (1 : ℝ) else 0) := by
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  refine tsum_congr fun smp => congrArg ((honestSampleDist r0Config smp).toReal * ·) ?_
  refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
    Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
  dsimp only
  by_cases hnc : pkHashNoColl r0Config smp hPk
  · rw [ite_eq_left hnc, ite_eq_left hnc, r0Adv_interactiveProb_eq_one]
  · rw [ite_eq_right hnc, ite_eq_right hnc]

/-- `pkHashNoColl` fails on colliding `r0Config` samples, so the mask is non-vacuous. -/
theorem r0_pkHashNoColl_nonvacuous :
    ∃ (smp : HonestSample r0Types 1) (hPk : r0Types.Pk → BitVec 1),
      ¬ pkHashNoColl r0Config smp hPk := by
  refine ⟨⟨0#1, fun _ => 0#1, 0#1, 0#1, 0#1, 0#1,
      fun _ => 0#1, fun _ => 0#1, fun _ => 0#1, fun _ => 0#1⟩,
    fun _ => 0#1, fun hinj => ?_⟩
  have h01 : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hinj rfl
  exact absurd (congrArg Fin.val h01) (by decide)

/-- `probHonestGame1NoColl r0Config r0Adv b` is strictly below `1` (the `pkHashNoColl` mask drops
collision samples, whereas the unmasked `canonicalKdfProj` previously yielded `1`). -/
theorem r0_probHonestGame1NoColl_lt_one (b : Bool) :
    probHonestGame1NoColl r0Config r0Adv b < 1 := by
  let F (smp : HonestSample r0Types 1) (_ : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  rw [r0_probHonestGame1NoColl_eq_avg, honestFullAvg_eq_tsum r0Config F hF]
  let smp0 : HonestSample r0Types 1 :=
    ⟨0#1, fun _ => 0#1, 0#1, 0#1, 0#1, 0#1,
     fun _ => 0#1, fun _ => 0#1, fun _ => 0#1, fun _ => 0#1⟩
  let hPk0 : r0Types.Pk → BitVec 1 := fun _ => 0#1
  have hbad : ¬ pkHashNoColl r0Config smp0 hPk0 := fun hinj => by
    have h01 : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hinj rfl
    exact absurd (congrArg Fin.val h01) (by decide)
  let p0 : HonestSample r0Types 1 × (r0Types.Ct → BitVec 1) ×
      (r0Types.Pk → BitVec 1) × LiveFoTbl r0Types 1 :=
    (smp0, fun _ => 0#1, hPk0, fun _ => 0#1)
  have hpos : 0 < (honestFullDist r0Config p0).toReal := by
    have hmem_u : ∀ {α : Type} [Fintype α] [Nonempty α] (x : α), x ∈ (uniform α).support :=
      fun x => by
        rw [PMF.mem_support_iff, uniform_apply]
        exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hmem : p0 ∈ (honestFullDist r0Config).support := by
      refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨smp0, ?_, ?_⟩
      · simp only [honestSampleDist, r0Config, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
        exact ⟨0#1, hmem_u _, fun _ => 0#1, hmem_u _, 0#1, hmem_u _, 0#1, hmem_u _,
          0#1, hmem_u _, 0#1, hmem_u _, fun _ => 0#1, hmem_u _, fun _ => 0#1, hmem_u _,
          fun _ => 0#1, hmem_u _, fun _ => 0#1, hmem_u _, rfl⟩
      · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
        exact ⟨fun _ => 0#1, hmem_u _, hPk0, hmem_u _, fun _ => 0#1, hmem_u _, rfl⟩
    have hne0 : honestFullDist r0Config p0 ≠ 0 := (PMF.mem_support_iff _ _).mp hmem
    exact ENNReal.toReal_pos hne0 (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  have hsumμ : Summable (fun p => (honestFullDist r0Config p).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumF : Summable (fun p => (honestFullDist r0Config p).toReal *
      F p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    hsumμ.of_nonneg_of_le
      (fun p => mul_nonneg ENNReal.toReal_nonneg (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2)
  have hlt : (∑' p, (honestFullDist r0Config p).toReal * F p.1 p.2.1 p.2.2.1 p.2.2.2) <
      ∑' p, (honestFullDist r0Config p).toReal :=
    hsumF.tsum_lt_tsum (i := p0)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2)
      (by simp only [F, p0, hbad, ↓reduceIte, mul_zero]; exact hpos) hsumμ
  have hone : (∑' p, (honestFullDist r0Config p).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun p =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p),
      PMF.tsum_coe, ENNReal.toReal_one]
  exact hlt.trans_eq hone

private theorem r0_probHonestGame1NoColl_bounds (b : Bool) :
    0 ≤ probHonestGame1NoColl r0Config r0Adv b ∧
      probHonestGame1NoColl r0Config r0Adv b ≤ 1 := by
  refine ⟨?_, (r0_probHonestGame1NoColl_lt_one b).le⟩
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  exact tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by
        dsimp only
        split_ifs
        · exact interactiveProb_nonneg _ _ _
        · exact le_rfl)
      (by positivity))

private theorem r0_reducedProbNoUnpub_eq_game1NoColl (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    reducedProbNoUnpub r0Config r0Adv b nonChalDecap = probHonestGame1NoColl r0Config r0Adv b := by
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let _ : Nonempty r0Types.SharedSecret := r0Types.nonemptySharedSecret
  let F (smp : HonestSample r0Types 1) (_ : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  rw [r0_probHonestGame1NoColl_eq_avg,
    honestFullAvg_eq_bind_bernoulli r0Config F hF (honestCtxNoSsDist r0Config)
      (fun ctx => (uniform r0Types.SharedSecret).map fun ss =>
        (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoSs_bind r0Config)]
  unfold reducedProbNoUnpub
  refine tsum_congr fun ctx => congrArg ((honestCtxNoSsDist r0Config ctx).toReal * ·) ?_
  rw [show (uniform r0Types.SharedSecret).map (fun ss =>
          (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform r0Types.SharedSecret).bind fun ss =>
          PMF.pure (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss),
            ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
    PMF.bind_bind]
  simp_rw [PMF.pure_bind]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun ss =>
    hF (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO)]
  simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ss _ => ?_)
  dsimp only [F]
  have hnc_eq : pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk ↔
      pkHashNoColl r0Config (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hPk :=
    Iff.rfl
  unfold canonicalKdfProj
  by_cases hnc : pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk
  · rw [ite_eq_left hnc, ite_eq_left (hnc_eq.mp hnc)]
    exact (measProb_projectToSingleOracle_eq_interactiveProb
      (r0Adv.toInteractiveQAlg (honestView r0Config (ctx.withSs 0#1) b)) .H_KDF
      (dropOracle (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk
        ((ctx.withSs 0#1).programHFO r0Config ctx.hPk ctx.hFO) ctx.hKdf) .H_KDF)
      (fun _ => canonicalKdfDecap r0Config b nonChalDecap ctx)
      ((ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)).programHKdf r0Config)).trans
      (r0Adv_interactiveProb_eq_one _ _ _)
  · rw [ite_eq_right hnc, ite_eq_right (mt hnc_eq.mpr hnc)]
    simp [measProb]

private theorem r0_reducedProbKdfGuard_eq_game1NoColl (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    reducedProbKdfGuard r0Config r0Adv b nonChalDecap = probHonestGame1NoColl r0Config r0Adv b := by
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let _ : Nonempty r0Types.SharedSecret := r0Types.nonemptySharedSecret
  let F (smp : HonestSample r0Types 1) (_ : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  rw [r0_probHonestGame1NoColl_eq_avg,
    honestFullAvg_eq_bind_bernoulli r0Config F hF (honestCtxNoSsDist r0Config)
      (fun ctx => (uniform r0Types.SharedSecret).map fun ss =>
        (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoSs_bind r0Config)]
  unfold reducedProbKdfGuard
  refine tsum_congr fun ctx => congrArg ((honestCtxNoSsDist r0Config ctx).toReal * ·) ?_
  rw [show (uniform r0Types.SharedSecret).map (fun ss =>
          (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform r0Types.SharedSecret).bind fun ss =>
          PMF.pure (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss),
            ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
    PMF.bind_bind]
  simp_rw [PMF.pure_bind]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun ss =>
    hF (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO)]
  simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div]
  have hsum : (∑ ss : r0Types.SharedSecret,
        F (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO) /
        (Fintype.card r0Types.SharedSecret : ℝ) =
      if pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk then (1 : ℝ) else 0 := by
    have hconst : ∀ ss : r0Types.SharedSecret,
        F (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO =
          if pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk then (1 : ℝ) else 0 := fun _ => rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card r0Types.SharedSecret := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hpos.ne']
  rw [hsum]
  unfold canonicalKdfProj
  by_cases hnc : pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk
  · rw [ite_eq_left hnc, ite_eq_left hnc]
    exact (measProb_projectToSingleOracle_eq_interactiveProb
      (r0Adv.toInteractiveQAlg (honestView r0Config (ctx.withSs 0#1) b)) .H_KDF
      (dropOracle (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk
        ((ctx.withSs 0#1).programHFO r0Config ctx.hPk ctx.hFO) ctx.hKdf) .H_KDF)
      (fun _ => canonicalKdfDecap r0Config b nonChalDecap ctx) ctx.hKdf).trans
      (r0Adv_interactiveProb_eq_one _ _ _)
  · rw [ite_eq_right hnc, ite_eq_right hnc]
    simp [measProb]

private theorem r0_reducedProbSameStart_eq_game1NoColl (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    reducedProbSameStart r0Config r0Adv b nonChalDecap = probHonestGame1NoColl r0Config r0Adv b := by
  let _ : Fintype r0Types.AeadKey := r0Types.fintypeAeadKey
  let _ : Nonempty r0Types.AeadKey := r0Types.nonemptyAeadKey
  let F (smp : HonestSample r0Types 1) (_ : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  rw [r0_probHonestGame1NoColl_eq_avg,
    honestFullAvg_eq_bind_bernoulli r0Config F hF (honestCtxNoKDist r0Config)
      (fun ctx => (uniform r0Types.AeadKey).map fun kStar =>
        (ctx.withK (r0Config.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoK_bind r0Config)]
  unfold reducedProbSameStart
  refine tsum_congr fun ctx => congrArg ((honestCtxNoKDist r0Config ctx).toReal * ·) ?_
  rw [show (uniform r0Types.AeadKey).map (fun kStar =>
          (ctx.withK (r0Config.codec.toAeadKeyEquiv.symm kStar), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform r0Types.AeadKey).bind fun kStar =>
          PMF.pure (ctx.withK (r0Config.codec.toAeadKeyEquiv.symm kStar),
            ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
    PMF.bind_bind]
  simp_rw [PMF.pure_bind]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun kStar =>
    hF (ctx.withK (r0Config.codec.toAeadKeyEquiv.symm kStar)) ctx.hCt ctx.hPk ctx.hFO)]
  simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div]
  refine congrArg (· / _) (Finset.sum_congr rfl fun kStar _ => ?_)
  dsimp only [F]
  by_cases hnc : pkHashNoColl r0Config (ctx.withK (r0Config.codec.toAeadKeyEquiv.symm kStar)) ctx.hPk
  · rw [ite_eq_left hnc, ite_eq_left hnc, r0Adv_interactiveProb_eq_one]
  · rw [ite_eq_right hnc, ite_eq_right hnc]

private theorem r0_reducedProbGuarded_eq_game1NoColl (b : Bool)
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    reducedProbGuarded r0Config r0Adv b nonChalDecap = probHonestGame1NoColl r0Config r0Adv b := by
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let _ : Nonempty r0Types.SharedSecret := r0Types.nonemptySharedSecret
  let F (smp : HonestSample r0Types 1) (_ : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  rw [r0_probHonestGame1NoColl_eq_avg,
    honestFullAvg_eq_bind_bernoulli r0Config F hF (honestCtxNoSsKdfDist r0Config)
      (fun ctx => (uniform r0Types.SharedSecret).bind fun ss =>
        (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
          (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf,
            ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoSsKdf_bind r0Config)]
  unfold reducedProbGuarded
  refine tsum_congr fun ctx => congrArg ((honestCtxNoSsKdfDist r0Config ctx).toReal * ·) ?_
  rw [show (uniform r0Types.SharedSecret).bind (fun ss =>
        (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
          (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf,
            ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform r0Types.SharedSecret).bind (fun ss =>
          (uniform (LiveKdfTbl r0Types 1)).bind fun hKdf =>
            PMF.pure (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf,
              ctx.hCt, ctx.hPk, ctx.hFO)) from rfl,
    PMF.bind_bind]
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun ss _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ ss))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  have hstep : ∀ ss : r0Types.SharedSecret,
      ((uniform r0Types.SharedSecret) ss *
        (((uniform (LiveKdfTbl r0Types 1)).bind fun hKdf =>
          PMF.pure (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf,
            ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
      (Fintype.card r0Types.SharedSecret : ℝ)⁻¹ *
        ((∑ hKdf : LiveKdfTbl r0Types 1,
          let smp := ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl r0Config smp ctx.hPk then
            interactiveProb (r0Adv.toInteractiveQAlg (honestView r0Config smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardDiffEpkOracle (honestView r0Config smp b).challenge
                (canonicalDiffOtherDecap r0Config nonChalDecap ctx))
          else 0) / (Fintype.card (LiveKdfTbl r0Types 1) : ℝ)) := fun ss => by
    rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      PMF.bind_bind]
    simp_rw [PMF.pure_bind]
    rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf =>
      hF (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf)
        ctx.hCt ctx.hPk ctx.hFO)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    refine congrArg (fun x => x / (Fintype.card (LiveKdfTbl r0Types 1) : ℝ) /
        (Fintype.card r0Types.SharedSecret : ℝ))
      (Finset.sum_congr rfl fun hKdf _ => ?_)
    dsimp only [F]
    by_cases hnc : pkHashNoColl r0Config
        (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf) ctx.hPk
    · rw [ite_eq_left hnc, ite_eq_left hnc, r0Adv_interactiveProb_eq_one]
    · rw [ite_eq_right hnc, ite_eq_right hnc]
  simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_div, inv_mul_eq_div, div_div, mul_comm]

private theorem r0_probHonestGame2NoColl_eq_game1NoColl (b : Bool) :
    probHonestGame2NoColl r0Config r0Adv [0#1, 1#1] b = probHonestGame1NoColl r0Config r0Adv b := by
  rw [r0_probHonestGame1NoColl_eq_avg]
  unfold probHonestGame2NoColl honestFullAvg honestSampleAvg avgCtPkFo
  refine tsum_congr fun smp => congrArg ((honestSampleDist r0Config smp).toReal * ·) ?_
  refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
    Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
  dsimp only
  by_cases hnc : pkHashNoColl r0Config smp hPk
  · rw [ite_eq_left hnc, ite_eq_left hnc, r0Adv_interactiveProb_eq_one]
  · rw [ite_eq_right hnc, ite_eq_right hnc]

/-- Concrete `ReducedLiveHop12Witness` on `r0Config` / `r0Adv` (`M = 2`, `m = 1`, `qD = 0`,
`qRO = 0`), verifying that `hUnpub` holds with `unpubDivError = 0` after masking
`canonicalKdfProj` by `pkHashNoColl`. -/
noncomputable def r0ReducedHop12Witness (b : Bool) :
    ReducedLiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (State_ffp := Bool) (γ := 1) r0Config r0Adv [0#1, 1#1] b where
  nonChalDecap := fun _ _ => .botStage1
  hUnpub := by
    rw [r0_reducedProbNoUnpub_eq_game1NoColl, sub_self, abs_zero, r0_unpubDivError_eq_zero]
  εFresh := 1
  hFresh := fun c => le_of_eq (by
    unfold aeadFreshAcceptProb
    have hp : (0 : ℝ) < @Fintype.card r0Types.AeadKey r0Types.fintypeAeadKey :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ r0Types.fintypeAeadKey r0Types.nonemptyAeadKey)
    have hfilt : ((@Finset.univ r0Types.AeadKey r0Types.fintypeAeadKey).filter
        fun k => (r0Config.alg.aeadDecrypt k c).isSome) =
        @Finset.univ r0Types.AeadKey r0Types.fintypeAeadKey := by
      ext k; simp [r0Config, r0Alg]
    rw [hfilt, Finset.card_univ, div_self hp.ne'])
  extSpecs := Fin.elim0
  extFinalSteps := []
  extProj := LinearMap.id
  extInit := (Real.sqrt (probHonestGame1NoColl r0Config r0Adv b) : ℂ) •
    @QState.basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1)
      (Classical.decEq _) ((), 0#1, ((), fun _ => none), fun _ => none)
  extInit_norm := by
    have hb := r0_probHonestGame1NoColl_bounds b
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      @QState.norm_basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1) _
        (Classical.decEq _), mul_one]
    exact Real.sqrt_le_one.mpr hb.2
  extValid :=
    { hp_nn := by positivity
      hM := ⟨rfl, fun _ _ => rfl⟩
      hM_comm := fun r => Fin.elim0 r
      hpre_u := fun r => Fin.elim0 r
      hreal_u := fun r => Fin.elim0 r
      hdiag_u := fun r => Fin.elim0 r
      hfinal_u := IsUnitary.id
      hval_diff := fun r => Fin.elim0 r
      htwo := fun r => Fin.elim0 r
      hpre_valid := fun k => Fin.elim0 k
      hdiag_comm := fun k => Fin.elim0 k
      hfinal_valid := fun k => Fin.elim0 k }
  extQFO := fun k => Fin.elim0 k
  hExtStart := by
    have hb := r0_probHonestGame1NoColl_bounds b
    rw [r0_reducedProbGuarded_eq_game1NoColl]
    simp only [hybridDiag, runHybrid, runHybridRange, runSuffixSteps,
      LinearMap.id_apply, measProb, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      @QState.norm_basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1) _
        (Classical.decEq _), mul_one, Real.sq_sqrt hb.1]
  ffpChain :=
    { init := (Real.sqrt (probHonestGame1NoColl r0Config r0Adv b) : ℂ) • QState.basis true +
        (Real.sqrt (1 - probHonestGame1NoColl r0Config r0Adv b) : ℂ) • QState.basis false
      init_norm_le := by
        have hb := r0_probHonestGame1NoColl_bounds b
        have hsq : ‖(Real.sqrt (probHonestGame1NoColl r0Config r0Adv b) : ℂ) • QState.basis true +
            (Real.sqrt (1 - probHonestGame1NoColl r0Config r0Adv b) : ℂ) •
              QState.basis false‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp [QState.basis, Real.sq_sqrt hb.1,
            Real.sq_sqrt (by linarith [hb.2] : 0 ≤ 1 - probHonestGame1NoColl r0Config r0Adv b)]
        nlinarith [norm_nonneg ((Real.sqrt (probHonestGame1NoColl r0Config r0Adv b) : ℂ) •
            QState.basis true +
          (Real.sqrt (1 - probHonestGame1NoColl r0Config r0Adv b) : ℂ) • QState.basis false)]
      preStep := Fin.elim0
      R_X := Fin.elim0
      R_S := Fin.elim0
      postFinal := LinearMap.id
      outProj := coordProj {true}
      failPre := Fin.elim0
      failPost := Fin.elim0
      outProj_isProj := coordProj_isProj _
      failPre_isProj := fun i => Fin.elim0 i
      failPost_isProj := fun i => Fin.elim0 i
      preStep_contr := fun i => Fin.elim0 i
      R_X_contr := fun i => Fin.elim0 i
      R_S_contr := fun i => Fin.elim0 i
      postFinal_contr := IsContraction.id
      outProj_comm_failPost := fun i => Fin.elim0 i
      postFinal_comm_failPost := fun i => Fin.elim0 i
      preStep_comm_failPost := fun i => Fin.elim0 i
      R_X_comm_failPost := fun i => Fin.elim0 i
      failPost_R_X := fun i => Fin.elim0 i
      failPost_R_S := fun i => Fin.elim0 i
      round_agree := fun i => Fin.elim0 i }
  ffpInit := fun _ => QState.basis true
  ffpInit_norm := fun _ => le_of_eq (QState.norm_basis _)
  ffpPreStep := fun _ => Fin.elim0
  ffpPreStep_contr := fun _ i => Fin.elim0 i
  ffpRS := fun _ => Fin.elim0
  ffpRS_contr := fun _ i => Fin.elim0 i
  ffpLastState := fun _ => QState.basis true
  ffpLastState_norm := fun _ => le_of_eq (QState.norm_basis _)
  ffpReadCand := fun _ => none
  δStar := 0
  hδStar := le_rfl
  ffpLink :=
    { stop_round_eq := fun i => Fin.elim0 i
      stop_last_eq := by
        unfold mFfpNgStopProbAt FinDist.expect
        refine Finset.sum_eq_zero fun ps _ => ?_
        have hc : mFfpNgCheckProj (canonicalMFfpNgGameOfCfg r0Config).toGame
            (fun _ => none) ps.1 ps.2 (QState.basis true) = 0 := by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        change (canonicalMFfpNgGameOfCfg r0Config).toGame.corrDist.w ps *
          measProb (mFfpNgCheckProj _ (fun _ => none) ps.1 ps.2) (QState.basis true) = 0
        simp [measProb, hc] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    rw [Fin.sum_univ_one]
    have hzero : ∀ ps : (Fin 2 → r0Types.Pk) × (r0Types.SecretVec × (Fin 2 → r0Types.Seed)),
        measProb (mFfpNgCheckProj (canonicalMFfpNgGameOfCfg r0Config).toGame
          (fun _ => none) ps.1 ps.2) (QState.basis true) = 0 := fun ps => by
      unfold mFfpNgCheckProj measProb
      have hc : coordProj {s : Bool | mFfpNgFailOpt
          (canonicalMFfpNgGameOfCfg r0Config).toGame
          ps.1 ps.2 none = true} (QState.basis true) = 0 := by
        ext s; simp [coordProj_apply, mFfpNgFailOpt]
      rw [hc, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    simp [mkSecretFreeMFfpNgAdv, hzero]
  hFfpStart := by
    have hb := r0_probHonestGame1NoColl_bounds b
    simp only [hybridRecord, runHybrid, runHybridRange, runSuffixSteps,
      LinearMap.id_apply, measProb, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      @QState.norm_basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1) _
        (Classical.decEq _), mul_one, Real.sq_sqrt hb.1]
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp only [Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte, LinearMap.id_apply, measProb]
    have hproj : ‖coordProj {true}
        ((Real.sqrt (probHonestGame1NoColl r0Config r0Adv b) : ℂ) • QState.basis true +
          (Real.sqrt (1 - probHonestGame1NoColl r0Config r0Adv b) : ℂ) •
            QState.basis false)‖ ^ 2 = probHonestGame1NoColl r0Config r0Adv b := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp [coordProj_apply, QState.basis, Real.sq_sqrt hb.1]
    exact hproj.symm

/-- **Non-emptiness of `ReducedLiveHop12Witness` for `M = 2, qD = 0`.** Exhibits a witness on
`r0Config` / `r0Adv` with `unpubDivError = 0`, `εTable13 = 0`, `εTable32 = 0`, and strictly
sub-unit acceptance probability `probHonestGame1NoColl < 1` (confirming `pkHashNoColl` masking is
active). -/
theorem reducedLiveHop12_q0_witness_exists (b : Bool) :
    ∃ R : ReducedLiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
        (State_ffp := Bool) (γ := 1) r0Config r0Adv [0#1, 1#1] b,
      unpubDivError 2 (r0Adv.qRO .H_div) (r0Adv.qRO .H_pk) 0 (2 ^ 1) (2 ^ 1) 1 = 0 ∧
      probHonestGame1NoColl r0Config r0Adv b < 1 ∧
      R.εTable13 = 0 ∧
      R.εTable32 = 0 := by
  refine ⟨r0ReducedHop12Witness b, r0_unpubDivError_eq_zero,
    r0_probHonestGame1NoColl_lt_one b, ?_, ?_⟩
  · change |reducedProbKdfGuard r0Config r0Adv b (r0ReducedHop12Witness b).nonChalDecap -
        reducedProbSameStart r0Config r0Adv b (r0ReducedHop12Witness b).nonChalDecap| = 0
    rw [r0_reducedProbKdfGuard_eq_game1NoColl, r0_reducedProbSameStart_eq_game1NoColl,
      sub_self, abs_zero]
  · change |(r0ReducedHop12Witness b).ffpChain.hybridProb (Fin.last 0) -
        probHonestGame2NoColl r0Config r0Adv [0#1, 1#1] b| = 0
    have hlast : (r0ReducedHop12Witness b).ffpChain.hybridProb (Fin.last 0) =
        probHonestGame1NoColl r0Config r0Adv b := by
      have hb := r0_probHonestGame1NoColl_bounds b
      dsimp only [r0ReducedHop12Witness]
      unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
      rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
      simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, LinearMap.id_apply, measProb]
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp [coordProj_apply, QState.basis, Real.sq_sqrt hb.1]
    rw [hlast, r0_probHonestGame2NoColl_eq_game1NoColl, sub_self, abs_zero]

end Q0Inhabitance

/-! ## `qD = 1` exercise, pointwise mismatch, and `q_ss = 1` unsatisfiability -/

section Q1AndHUnpubAnalysis

/-- Involutive basis permutations induce unitary operators on `QState α`. -/
private theorem r0_involUnitary_isUnitary {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) : IsUnitary (involUnitary f) := fun _ _ => by
  simp only [QState.inner_eq_sum]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun _ => rfl

/-- Evaluates the `true` probability of a `bernoulliPMF` bind without requiring `Fintype α`. -/
private theorem pmfBind_bernoulli_true_toReal_tsum {α : Type*} (μ : PMF α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    ((μ.bind fun a => bernoulliPMF (f a) (hf a).1 (hf a).2) true).toReal =
      ∑' a : α, (μ a).toReal * f a := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ a))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
  refine tsum_congr fun a => ?_
  rw [ENNReal.toReal_mul]
  change (μ a).toReal * (ENNReal.ofReal (f a)).toReal = (μ a).toReal * f a
  rw [ENNReal.toReal_ofReal (hf a).1]

/-- Half of all single-bit tables `α → BitVec 1` map a fixed key `a` to `v`. -/
private theorem avg_table_eval_eq_half {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (v : BitVec 1) :
    (∑ f : α → BitVec 1, if f a = v then (1 : ℝ) else 0) /
      (Fintype.card (α → BitVec 1) : ℝ) = 1 / 2 := by
  let flip : (α → BitVec 1) → (α → BitVec 1) := fun f => Function.update f a (f a ^^^ 1#1)
  have hinv : Function.Involutive flip := fun f => by
    funext x
    by_cases hx : x = a
    · subst hx
      simp [flip, BitVec.xor_assoc]
    · simp [flip, hx]
  have hbv : ∀ x y : BitVec 1, x ^^^ 1#1 = y ↔ x ≠ y := by decide
  have hswap : (∑ f : α → BitVec 1, if f a = v then (1 : ℝ) else 0) =
      ∑ f : α → BitVec 1, if f a = v then (0 : ℝ) else 1 := by
    refine Fintype.sum_equiv hinv.toPerm _ _ fun f => ?_
    have hflip_ne : flip f a = v ↔ f a ≠ v := by
      simp only [flip, Function.update_self]
      exact hbv (f a) v
    by_cases h : f a = v
    · have hne : flip f a ≠ v := fun hc => (hflip_ne.mp hc) h
      simp [h, hne]
    · have heq : flip f a = v := hflip_ne.mpr h
      simp [h, heq]
  have hsum : (∑ f : α → BitVec 1, if f a = v then (1 : ℝ) else 0) +
      (∑ f : α → BitVec 1, if f a = v then (0 : ℝ) else 1) =
      (Fintype.card (α → BitVec 1) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ f : α → BitVec 1,
        (if f a = v then (1 : ℝ) else 0) + (if f a = v then (0 : ℝ) else 1) = 1 := fun f => by
      split_ifs <;> norm_num
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < Fintype.card (α → BitVec 1) := Nat.cast_pos.mpr Fintype.card_pos
  have htwo : 2 * (∑ f : α → BitVec 1, if f a = v then (1 : ℝ) else 0) =
      (Fintype.card (α → BitVec 1) : ℝ) := by linarith
  rw [div_eq_iff hpos.ne']
  linarith

/-- **Pointwise `isDiffEpkForgery` mismatch between `canonicalKdfDecap` and `honestDecapOracle`.**
On `r0Config` with `ssStarBits = 0#1`, base `hSs = 1#1`, and `hKdf` separating `(1#1, 1#1, 0#1)`
from `(1#1, 1#1, 1#1)`, `canonicalKdfDecap` reads base `ctx.hSs` and returns `.botStage1` while
`honestDecapOracle` reads `smp.programHSs` and returns `.note 0#1`. -/
theorem canonicalKdfDecap_diffEpk_ne_honestDecapOracle :
    let ctx : HonestCtxNoSs r0Types 1 :=
      ⟨0#1, id, 0#1, 0#1, 0#1,
       fun _ => 0#1, fun _ => 1#1, fun _ => 0#1,
       fun t => t.2.2,
       fun _ => 0#1, fun _ => 0#1, fun _ => 0#1⟩
    let smp : HonestSample r0Types 1 := ctx.withSs 0#1
    let q : DecapQuery r0Types := ⟨1#1, 0#1, smp.challengeCt r0Config⟩
    isDiffEpkForgery (smp.challengeQuery r0Config true) q ∧
      canonicalKdfDecap r0Config true (fun _ _ => .botStage1) ctx q = .botStage1 ∧
      honestDecapOracle r0Config smp true ctx.hCt ctx.hPk ctx.hFO q = .note 0#1 ∧
      canonicalKdfDecap r0Config true (fun _ _ => .botStage1) ctx q ≠
        honestDecapOracle r0Config smp true ctx.hCt ctx.hPk ctx.hFO q := by
  intro ctx smp q
  have hdiff : isDiffEpkForgery (smp.challengeQuery r0Config true) q := by
    refine ⟨rfl, ?_⟩
    change (1#1 : BitVec 1) ≠ 0#1
    decide
  have hcan : canonicalKdfDecap r0Config true (fun _ _ => .botStage1) ctx q = .botStage1 := by
    unfold canonicalKdfDecap canonicalFoCheckWithKey
    dsimp only
    have hnsame : ¬ isSameEpkForgery
        ⟨r0Config.epkStar, r0Config.alg.aeadEncrypt
          (r0Config.codec.toAeadKeyEquiv ctx.kStarBits) (r0Config.challengePt true),
          (ctx.toNoK.withK ctx.kStarBits).challengeCt r0Config⟩ q := fun hs =>
      hdiff.2 hs.2.1
    have hdiff' : isDiffEpkForgery
        ⟨r0Config.epkStar, r0Config.alg.aeadEncrypt
          (r0Config.codec.toAeadKeyEquiv ctx.kStarBits) (r0Config.challengePt true),
          (ctx.toNoK.withK ctx.kStarBits).challengeCt r0Config⟩ q := hdiff
    simp only [hnsame, hdiff', ↓reduceIte]
    dsimp only [ctx, q, smp, r0Config, r0Alg, HonestCtxNoSs.withSs, HonestCtxNoSs.toNoK,
      HonestCtxNoK.withK, HonestSample.programHFO, HonestSample.challengeFoKey,
      HonestSample.challengeCt, HonestSample.challengePk,
      HonestSample.pubKeys, HonestSample.rStar]
    simp only [Equiv.refl_apply, BitVec.xor_zero, id_eq, programAt]
    split_ifs <;> first | rfl | exact absurd ‹_› (by decide)
  have hhon : honestDecapOracle r0Config smp true ctx.hCt ctx.hPk ctx.hFO q = .note 0#1 := by
    unfold honestDecapOracle decapU12Oracle decapU12With
    have hneq : q ≠ smp.challengeQuery r0Config true := fun h =>
      hdiff.2 (congrArg DecapQuery.epk h)
    rw [ite_eq_right hneq]
    dsimp only [ctx, q, smp, r0Config, r0Alg, HonestCtxNoSs.withSs, HonestSample.honestGame1Tables,
      HonestSample.programHSs, HonestSample.programHFO, HonestSample.programHKdf,
      HonestSample.challengeCt, HonestSample.challengePk, HonestSample.pubKeys,
      HonestSample.challengeSsKey, HonestSample.challengeFoKey,
      HonestSample.challengeKdfKey, HonestSample.rStar, HonestSample.kStar, HonestSample.ssStar,
      HonestOracleCodec.toTables]
    simp only [Equiv.refl_apply, BitVec.xor_zero, id_eq]
    rfl
  exact ⟨hdiff, hcan, hhon, by rw [hcan, hhon]; decide⟩

/-- **`canonicalKdfDecap` on `isSameEpkForgery` returns `.note 0#1` under `programHFO`.**
On `r0Config` with `b = true`, `rStarBits = 1#1`, and base `hFO = 0#1`, the same-`epk` forgery
`q = ⟨0#1, 0#1, ct*⟩` returns `.note 0#1`. Dependency on `smp.programHFO` is confirmed by
mutation `RES-M2` (replacing `hFOProg` with `ctx.hFO` yields `.botStage1`). -/
theorem canonicalKdfDecap_sameEpk_uses_programHFO :
    let ctx : HonestCtxNoSs r0Types 1 :=
      ⟨0#1, id, 0#1, 1#1, 0#1,
       fun _ => 0#1, fun _ => 0#1, fun _ => 0#1, fun _ => 0#1,
       fun _ => 0#1, fun _ => 0#1, fun _ => 0#1⟩
    let smp : HonestSample r0Types 1 := ctx.toNoK.withK ctx.kStarBits
    let q : DecapQuery r0Types := ⟨0#1, 0#1, smp.challengeCt r0Config⟩
    isSameEpkForgery (smp.challengeQuery r0Config true) q ∧
      canonicalKdfDecap r0Config true (fun _ _ => .botStage1) ctx q = .note 0#1 := by
  intro ctx smp q
  have hsame : isSameEpkForgery (smp.challengeQuery r0Config true) q := by
    refine ⟨rfl, rfl, ?_⟩
    change (0#1 : BitVec 1) ≠ 0#1 ^^^ 1#1
    decide
  have hcan : canonicalKdfDecap r0Config true (fun _ _ => .botStage1) ctx q = .note 0#1 := by
    unfold canonicalKdfDecap canonicalFoCheckWithKey
    dsimp only
    have hsame' : isSameEpkForgery
        ⟨r0Config.epkStar, r0Config.alg.aeadEncrypt
          (r0Config.codec.toAeadKeyEquiv ctx.kStarBits) (r0Config.challengePt true),
          (ctx.toNoK.withK ctx.kStarBits).challengeCt r0Config⟩ q := hsame
    simp only [hsame', ↓reduceIte]
    dsimp only [ctx, q, smp, r0Config, r0Alg, HonestCtxNoSs.toNoK, HonestCtxNoK.withK,
      HonestSample.programHFO, HonestSample.challengeCt, HonestSample.challengePk,
      HonestSample.pubKeys, HonestSample.challengeFoKey, HonestSample.rStar]
    simp only [Equiv.refl_apply, BitVec.xor_zero, id_eq]
    rfl
  exact ⟨hsame, hcan⟩

/-- One-query (`qD = 1`, `qRO = 0`) adversary submitting the different-`epk` forgery
`⟨1#1, 0#1, ct*⟩` and accepting iff the decryption oracle does not return `.botStage1`. -/
noncomputable def r0DiffAdv : InteractiveXiphosQAdv r0Types 2 1 1 Bool where
  sched _ := []
  initStateOf _ := QState.basis (r0ZeroReg.1, false)
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ r τ _ :=
    if h : r.val = 1 then
      match (τ ⟨0, by omega⟩).2 with
      | .botStage1 => LinearMap.id
      | _ => involUnitary fun s => (s.1, !s.2)
    else LinearMap.id
  blockUnitariesOf_unitary _ r τ _ := by
    by_cases h : r.val = 1
    · simp only [h, ↓reduceDIte]
      cases (τ ⟨0, by omega⟩).2
      · exact IsUnitary.id
      · exact r0_involUnitary_isUnitary fun ⟨_, w⟩ => by cases w <;> rfl
      · exact r0_involUnitary_isUnitary fun ⟨_, w⟩ => by cases w <;> rfl
    · simp only [h, ↓reduceDIte]; exact IsUnitary.id
  queryExtractOf pv _ _ := ⟨1#1, 0#1, pv.challenge.ctX⟩
  outProjOf _ _ := coordProj {s | s.2 = true}
  outProjOf_isProj _ _ := coordProj_isProj _

/-- `r0DiffAdv` makes zero queries to every random oracle. -/
theorem r0DiffAdv_qRO_eq_zero (i : XiphosOracleId) : r0DiffAdv.qRO i = 0 := by
  change totalQueryCount r0DiffAdv.sched i = 0
  cases i <;> decide

/-- Exact acceptance probability of `r0DiffAdv`: `1` iff `O 0 ⟨1#1, 0#1, ct*⟩ ≠ .botStage1`. -/
theorem r0DiffAdv_interactiveProb_eq (pv : PublicView r0Types 2)
    (tbl : LiveTables r0Types 1) (O : Fin 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    interactiveProb (r0DiffAdv.toInteractiveQAlg pv) tbl O =
      if O 0 ⟨1#1, 0#1, pv.challenge.ctX⟩ = .botStage1 then 0 else 1 := by
  let q0 : DecapQuery r0Types := ⟨1#1, 0#1, pv.challenge.ctX⟩
  let qs0 : Fin 1 → DecapQuery r0Types := fun _ => q0
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single qs0]
  · change measProb (coordProj {s | s.2 = true})
      (branchStateAux (r0DiffAdv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs0) = _
    have hb0 : branchStateAux (r0DiffAdv.toInteractiveQAlg pv) tbl O 0 (by decide)
        (fun k => qs0 k.castSucc) = QState.basis (r0ZeroReg.1, false) := by
      simp [branchStateAux, runBlockOp, runBlockOpAux, r0DiffAdv,
        InteractiveXiphosQAdv.toInteractiveQAlg]
    have hproj : coordProj {s | (r0DiffAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
        qs0 (Fin.last 0)} (QState.basis (r0ZeroReg.1, false)) =
        QState.basis (r0ZeroReg.1, false) := by
      ext s
      simp [coordProj_apply, QState.basis, r0DiffAdv, InteractiveXiphosQAdv.toInteractiveQAlg,
        qs0, q0]
    have hbranch : branchStateAux (r0DiffAdv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs0 =
        match O 0 q0 with
        | .botStage1 => QState.basis (r0ZeroReg.1, false)
        | _ => QState.basis (r0ZeroReg.1, true) := by
      change runBlockOp tbl []
        ((r0DiffAdv.toInteractiveQAlg pv).blockUnitaries ⟨1, by decide⟩
          (realizeTranscript (le_refl 1) O qs0))
        (coordProj {s | (r0DiffAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
          qs0 (Fin.last 0)}
          (branchStateAux (r0DiffAdv.toInteractiveQAlg pv) tbl O 0 (by decide)
            (fun k => qs0 k.castSucc))) = _
      rw [hb0, hproj]
      have hOeq : O ⟨0, by decide⟩ q0 = O 0 q0 := rfl
      simp only [runBlockOp, runBlockOpAux, r0DiffAdv, InteractiveXiphosQAdv.toInteractiveQAlg,
        ↓reduceDIte, realizeTranscript, qs0, List.length_nil, hOeq]
      cases O 0 q0 with
      | botStage1 => rfl
      | botStage2 =>
        ext ⟨r, w⟩
        simp only [involUnitary_apply, QState.basis]
        cases w <;> by_cases hr : r = r0ZeroReg.1 <;> simp [hr]
      | note n =>
        ext ⟨r, w⟩
        simp only [involUnitary_apply, QState.basis]
        cases w <;> by_cases hr : r = r0ZeroReg.1 <;> simp [hr]
    rw [hbranch]
    cases O 0 q0 with
    | botStage1 =>
      have hc : coordProj {s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Bool | s.2 = true}
          (QState.basis (r0ZeroReg.1, false)) = 0 := by
        ext s
        by_cases h : s = (r0ZeroReg.1, false)
        · subst h; simp [coordProj_apply, QState.basis]
        · simp [coordProj_apply, QState.basis, h]
      simp [measProb, hc]
    | botStage2 =>
      have hc : coordProj {s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Bool | s.2 = true}
          (QState.basis (r0ZeroReg.1, true)) = QState.basis (r0ZeroReg.1, true) := by
        ext s
        by_cases h : s = (r0ZeroReg.1, true)
        · subst h; simp [coordProj_apply, QState.basis]
        · simp [coordProj_apply, QState.basis, h]
      simp [measProb, hc, QState.norm_basis]
    | note n =>
      have hc : coordProj {s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Bool | s.2 = true}
          (QState.basis (r0ZeroReg.1, true)) = QState.basis (r0ZeroReg.1, true) := by
        ext s
        by_cases h : s = (r0ZeroReg.1, true)
        · subst h; simp [coordProj_apply, QState.basis]
        · simp [coordProj_apply, QState.basis, h]
      simp [measProb, hc, QState.norm_basis]
  · intro qs _ hne
    have hq : qs 0 ≠ q0 := fun heq => hne (funext fun i => by fin_cases i; exact heq)
    have hb0 : branchStateAux (r0DiffAdv.toInteractiveQAlg pv) tbl O 0 (by decide)
        (fun k => qs k.castSucc) = QState.basis (r0ZeroReg.1, false) := by
      simp [branchStateAux, runBlockOp, runBlockOpAux, r0DiffAdv,
        InteractiveXiphosQAdv.toInteractiveQAlg]
    have hproj : coordProj {s | (r0DiffAdv.toInteractiveQAlg pv).queryExtract ⟨0, by decide⟩ s =
        qs (Fin.last 0)} (QState.basis (r0ZeroReg.1, false)) = 0 := by
      ext s
      have hne' : q0 ≠ qs 0 := hq.symm
      simp [coordProj_apply, QState.basis, r0DiffAdv, InteractiveXiphosQAdv.toInteractiveQAlg,
        q0, hne']
    have hzero : branchStateAux (r0DiffAdv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs = 0 := by
      change runBlockOp tbl [] _ (coordProj _ (branchStateAux _ _ _ 0 _ _)) = 0
      rw [hb0, hproj, map_zero]
    simp [measProb, hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Cancels the PKE mask in `r0Alg.pkeDecrypt (r0Alg.pkeEncrypt r pk m)`. -/
private theorem r0_xor_cancel (s rho r m : BitVec 1) :
    s ^^^ rho ^^^ r ^^^ m ^^^ r ^^^ (s ^^^ rho) = m := by decide +revert

/-- Pointwise evaluation of `r0DiffAdv` against `canonicalKdfDecap` (or `honestDecapOracle`)
when `pkHashNoColl` holds reduces to whether the derived `kDiff` bit equals `0#1`. -/
private theorem r0Diff_avg_indicator_eq_eighth (useProgramHSs : Bool) (_b : Bool) :
    honestFullAvg r0Config (fun smp hCt hPk _ =>
      if pkHashNoColl r0Config smp hPk then
        let ssX := if useProgramHSs then
          smp.programHSs r0Config hCt (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))
        else smp.hSs (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))
        if smp.hKdf (1#1, 1#1, ssX) = 0#1 then (1 : ℝ) else 0
      else 0) = 1 / 8 := by
  let _ : Fintype r0Types.Seed := r0Types.fintypeSeed
  let _ : Nonempty r0Types.Seed := r0Types.nonemptySeed
  let _ : Fintype r0Types.Msg := r0Types.fintypeMsg
  let _ : Nonempty r0Types.Msg := r0Types.nonemptyMsg
  let _ : Fintype r0Types.CtHash := r0Types.fintypeCtHash
  let _ : Fintype r0Types.PkHash := r0Types.fintypePkHash
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let _ : Nonempty r0Types.SharedSecret := r0Types.nonemptySharedSecret
  let F (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then
      let ssX := if useProgramHSs then
        smp.programHSs r0Config hCt
          (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))
      else smp.hSs (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))
      if smp.hKdf (1#1, 1#1, ssX) = 0#1 then (1 : ℝ) else 0
    else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  have hstep1 : honestFullAvg r0Config F =
      honestFullAvg r0Config (fun smp _ hPk _ =>
        if pkHashNoColl r0Config smp hPk then (1 / 2 : ℝ) else 0) := by
    rw [honestFullAvg_eq_bind_bernoulli r0Config F hF (honestCtxNoKdfDist r0Config)
      (fun ctx => (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
        (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoKdf_bind r0Config)]
    let Ghalf : HonestSample r0Types 1 → (r0Types.Ct → BitVec 1) →
        (r0Types.Pk → BitVec 1) → LiveFoTbl r0Types 1 → ℝ :=
      fun smp _ hPk _ => if pkHashNoColl r0Config smp hPk then (1 / 2 : ℝ) else 0
    have hGhalf : ∀ smp hCt hPk hFO,
        0 ≤ Ghalf smp hCt hPk hFO ∧ Ghalf smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [Ghalf]; split_ifs <;> norm_num
    rw [honestFullAvg_eq_bind_bernoulli r0Config Ghalf hGhalf (honestCtxNoKdfDist r0Config)
      (fun ctx => (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
        (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoKdf_bind r0Config)]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKdfDist r0Config ctx).toReal * ·) ?_
    have hmap_avg : ∀ (G : HonestSample r0Types 1 → (r0Types.Ct → BitVec 1) →
        (r0Types.Pk → BitVec 1) → LiveFoTbl r0Types 1 → ℝ)
        (hG : ∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1),
        ((((uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
          (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (G p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hG p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hG p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
        (∑ hKdf : LiveKdfTbl r0Types 1,
          G ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO) /
          (Fintype.card (LiveKdfTbl r0Types 1) : ℝ) := fun G hG => by
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf => hG _ _ _ _)]
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
    rw [hmap_avg F hF, hmap_avg Ghalf hGhalf]
    dsimp only [Ghalf]
    by_cases hnc : pkHashNoColl r0Config
        ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, fun _ => 0#1⟩ ctx.hPk
    · have hl : ∀ hKdf : LiveKdfTbl r0Types 1,
          F ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO =
          if hKdf (1#1, 1#1, if useProgramHSs then ctx.ssStarBits
            else ctx.hSs (ctx.mStar, r0Config.codec.toCtHashEquiv
              (ctx.hCt (HonestSample.challengeCt r0Config
                ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits,
                  ctx.kStarBits, ctx.hDiv, ctx.hSs, ctx.hFb, fun _ => 0#1⟩)))) = 0#1
          then (1 : ℝ) else 0 := fun hKdf => by
        dsimp only [F]
        have hnc' : pkHashNoColl r0Config
            ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
              ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hPk := hnc
        rw [ite_eq_left hnc']
        cases useProgramHSs
        · rfl
        · dsimp only [HonestSample.programHSs, HonestSample.challengeSsKey,
            HonestSample.challengeCt, HonestSample.challengeCth, HonestSample.challengePk, HonestSample.pubKeys,
            HonestSample.rStar]
          exact congrArg (fun x => if hKdf (1#1, 1#1, x) = 0#1 then (1 : ℝ) else 0)
            (programAt_self _ _ _)
      simp_rw [hl]
      rw [avg_table_eval_eq_half]
      have hr : ∀ hKdf : LiveKdfTbl r0Types 1,
          (if pkHashNoColl r0Config
              ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
                ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hPk then (1 / 2 : ℝ) else 0) = 1 / 2 :=
        fun _ => ite_eq_left hnc
      simp_rw [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < Fintype.card (LiveKdfTbl r0Types 1) := Nat.cast_pos.mpr Fintype.card_pos
      rw [mul_div_cancel_left₀ _ hpos.ne']
    · have hl : ∀ hKdf : LiveKdfTbl r0Types 1,
          F ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 0 := fun _ => by
        dsimp only [F]; exact ite_eq_right hnc
      have hr : ∀ hKdf : LiveKdfTbl r0Types 1,
          (if pkHashNoColl r0Config
              ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
                ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hPk then (1 / 2 : ℝ) else 0) = 0 :=
        fun _ => ite_eq_right hnc
      simp only [hl, hr, Finset.sum_const_zero, zero_div]
  have hstep2 : honestFullAvg r0Config (fun smp _ hPk _ =>
      if pkHashNoColl r0Config smp hPk then (1 / 2 : ℝ) else 0) = 1 / 8 := by
    have havg : ∀ smp : HonestSample r0Types 1,
        avgCtPkFo (fun _ hPk _ => if pkHashNoColl r0Config smp hPk then (1 / 2 : ℝ) else 0) =
          if smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 then (1 / 4 : ℝ) else 0 := fun smp => by
      unfold avgCtPkFo
      have hpk_sum : (∑ hPk : r0Types.Pk → BitVec 1,
            if pkHashNoColl r0Config smp hPk then (1 / 2 : ℝ) else 0) /
          (Fintype.card (r0Types.Pk → BitVec 1) : ℝ) =
          if smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 then (1 / 4 : ℝ) else 0 := by
        by_cases hrho : smp.rhoOf 0#1 ≠ smp.rhoOf 1#1
        · rw [ite_eq_left hrho]
          let pk0 : r0Types.Pk := (smp.secretVec ^^^ smp.rhoOf 0#1, smp.rhoOf 0#1)
          let pk1 : r0Types.Pk := (smp.secretVec ^^^ smp.rhoOf 1#1, smp.rhoOf 1#1)
          have hne_pk : pk1 ≠ pk0 := fun heq => hrho (congrArg Prod.snd heq).symm
          have hiff : ∀ hPk : r0Types.Pk → BitVec 1,
              pkHashNoColl r0Config smp hPk ↔ hPk pk1 ≠ hPk pk0 := fun hPk => by
            constructor
            · intro hinj heq
              have h01 : (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := hinj heq.symm
              exact absurd (congrArg Fin.val h01) (by decide)
            · intro hne i j hij
              fin_cases i <;> fin_cases j
              · rfl
              · exact absurd hij.symm hne
              · exact absurd hij hne
              · rfl
          have hrew : ∀ hPk : r0Types.Pk → BitVec 1,
              (if pkHashNoColl r0Config smp hPk then (1 / 2 : ℝ) else 0) =
              (1 / 2 : ℝ) * (1 - if hPk pk1 = hPk pk0 then (1 : ℝ) else 0) := fun hPk => by
            by_cases hc : hPk pk1 = hPk pk0
            · rw [ite_eq_right (fun h => ((hiff hPk).mp h) hc), ite_eq_left hc]; ring
            · rw [ite_eq_left ((hiff hPk).mpr hc), ite_eq_right hc]; ring
          simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]
          have hhalf_fixed : ∀ v : BitVec 1,
              (∑ hPk : r0Types.Pk → BitVec 1,
                if hPk pk0 = v ∧ hPk pk1 = v then (1 : ℝ) else 0) =
              ∑ hPk : r0Types.Pk → BitVec 1,
                if hPk pk0 = v ∧ hPk pk1 ≠ v then (1 : ℝ) else 0 := fun v => by
            let flip1 : (r0Types.Pk → BitVec 1) → (r0Types.Pk → BitVec 1) :=
              fun f => Function.update f pk1 (f pk1 ^^^ 1#1)
            have hinv : Function.Involutive flip1 := fun f => by
              funext x; by_cases hx : x = pk1
              · subst hx; simp [flip1, BitVec.xor_assoc]
              · simp [flip1, hx]
            refine Fintype.sum_equiv hinv.toPerm _ _ fun f => ?_
            have h0 : flip1 f pk0 = f pk0 := Function.update_of_ne hne_pk.symm _ _
            have h1 : flip1 f pk1 = v ↔ f pk1 ≠ v := by
              simp only [flip1, Function.update_self]
              have hbv : ∀ x y : BitVec 1, x ^^^ 1#1 = y ↔ x ≠ y := by decide
              exact hbv (f pk1) v
            by_cases hf0 : f pk0 = v
            · by_cases hf1 : f pk1 = v
              · have hne1 : flip1 f pk1 ≠ v := fun hc => (h1.mp hc) hf1
                simp [hf0, hf1, h0, hne1]
              · have heq1 : flip1 f pk1 = v := h1.mpr hf1
                simp [hf0, hf1, h0, heq1]
            · simp [hf0, h0]
          have htot : (∑ hPk : r0Types.Pk → BitVec 1,
              if hPk pk1 = hPk pk0 then (1 : ℝ) else 0) =
              (Fintype.card (r0Types.Pk → BitVec 1) : ℝ) / 2 := by
            have hsplit : ∀ hPk : r0Types.Pk → BitVec 1,
                (if hPk pk1 = hPk pk0 then (1 : ℝ) else 0) =
                (if hPk pk0 = 0#1 ∧ hPk pk1 = 0#1 then (1 : ℝ) else 0) +
                (if hPk pk0 = 1#1 ∧ hPk pk1 = 1#1 then (1 : ℝ) else 0) := fun hPk => by
              have hbv : ∀ x y : BitVec 1,
                  (if y = x then (1 : ℝ) else 0) =
                  (if x = 0#1 ∧ y = 0#1 then (1 : ℝ) else 0) +
                  (if x = 1#1 ∧ y = 1#1 then (1 : ℝ) else 0) := by
                intro x y
                have hcx : x = 0#1 ∨ x = 1#1 := by decide +revert
                have hcy : y = 0#1 ∨ y = 1#1 := by decide +revert
                rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl <;> norm_num
              exact hbv (hPk pk0) (hPk pk1)
            have hsplit_ne : ∀ hPk : r0Types.Pk → BitVec 1,
                (if hPk pk1 ≠ hPk pk0 then (1 : ℝ) else 0) =
                (if hPk pk0 = 0#1 ∧ hPk pk1 ≠ 0#1 then (1 : ℝ) else 0) +
                (if hPk pk0 = 1#1 ∧ hPk pk1 ≠ 1#1 then (1 : ℝ) else 0) := fun hPk => by
              have hbv : ∀ x y : BitVec 1,
                  (if y ≠ x then (1 : ℝ) else 0) =
                  (if x = 0#1 ∧ y ≠ 0#1 then (1 : ℝ) else 0) +
                  (if x = 1#1 ∧ y ≠ 1#1 then (1 : ℝ) else 0) := by
                intro x y
                have hcx : x = 0#1 ∨ x = 1#1 := by decide +revert
                have hcy : y = 0#1 ∨ y = 1#1 := by decide +revert
                rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl <;> norm_num
              exact hbv (hPk pk0) (hPk pk1)
            have heq_sums : (∑ hPk : r0Types.Pk → BitVec 1,
                if hPk pk1 = hPk pk0 then (1 : ℝ) else 0) =
                ∑ hPk : r0Types.Pk → BitVec 1, if hPk pk1 ≠ hPk pk0 then (1 : ℝ) else 0 := by
              rw [Finset.sum_congr rfl fun hPk _ => hsplit hPk,
                Finset.sum_congr rfl fun hPk _ => hsplit_ne hPk,
                Finset.sum_add_distrib, Finset.sum_add_distrib,
                hhalf_fixed 0#1, hhalf_fixed 1#1]
            have hadd : (∑ hPk : r0Types.Pk → BitVec 1,
                if hPk pk1 = hPk pk0 then (1 : ℝ) else 0) +
                (∑ hPk : r0Types.Pk → BitVec 1, if hPk pk1 ≠ hPk pk0 then (1 : ℝ) else 0) =
                (Fintype.card (r0Types.Pk → BitVec 1) : ℝ) := by
              rw [← Finset.sum_add_distrib]
              have h1 : ∀ hPk : r0Types.Pk → BitVec 1,
                  (if hPk pk1 = hPk pk0 then (1 : ℝ) else 0) +
                  (if hPk pk1 ≠ hPk pk0 then (1 : ℝ) else 0) = 1 := fun hPk => by
                by_cases h : hPk pk1 = hPk pk0 <;> simp [h]
              rw [Finset.sum_congr rfl fun hPk _ => h1 hPk,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            linarith
          have hpos : (0 : ℝ) < Fintype.card (r0Types.Pk → BitVec 1) :=
            Nat.cast_pos.mpr Fintype.card_pos
          rw [htot]; field_simp [hpos.ne']; ring
        · push Not at hrho
          rw [ite_eq_right (not_not.mpr hrho)]
          have hbad : ∀ hPk : r0Types.Pk → BitVec 1, ¬ pkHashNoColl r0Config smp hPk :=
            fun hPk hinj => by
              have hpk_eq : (smp.pubKeys r0Config ⟨0, by decide⟩).2 =
                  (smp.pubKeys r0Config ⟨1, by decide⟩).2 := by
                simp [HonestSample.pubKeys, r0Config, r0Alg, hrho]
              have h01 := hinj (congrArg (fun p => r0Config.codec.toPkHashEquiv (hPk p)) hpk_eq)
              exact absurd (congrArg Fin.val h01) (by decide)
          simp [hbad]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc1 : (0 : ℝ) < Fintype.card (r0Types.Ct → BitVec 1) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hc2 : (0 : ℝ) < Fintype.card (r0Types.Msg × r0Types.PkHash → BitVec 1) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [← hpk_sum]
      field_simp [hc1.ne', hc2.ne']
      rw [← Finset.mul_sum]
    unfold honestFullAvg honestSampleAvg
    simp_rw [havg]
    have hrho_dist : (∑' smp : HonestSample r0Types 1,
        (honestSampleDist r0Config smp).toReal *
          if smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 then (1 / 4 : ℝ) else 0) =
      (((uniform (BitVec 1 → BitVec 1)).bind fun rhoOf =>
        bernoulliPMF (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal := by
      have hG : ∀ smp : HonestSample r0Types 1,
          0 ≤ (if smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 then (1 / 4 : ℝ) else 0) ∧
          (if smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 then (1 / 4 : ℝ) else 0) ≤ 1 :=
        fun _ => by split_ifs <;> norm_num
      have hbind : (honestSampleDist r0Config).bind (fun smp =>
            bernoulliPMF (if smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 then (1 / 4 : ℝ) else 0)
              (hG smp).1 (hG smp).2) =
          (uniform (BitVec 1 → BitVec 1)).bind fun rhoOf =>
            bernoulliPMF (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0)
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := by
        unfold honestSampleDist
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
        have hdrop : ∀ rhoOf : BitVec 1 → BitVec 1,
            ((uniform (BitVec 1)).bind fun _ =>
              (uniform (BitVec 1)).bind fun _ =>
              (uniform (BitVec 1)).bind fun _ =>
              (uniform (BitVec 1)).bind fun _ =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun _ =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun _ =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun _ =>
              (uniform (LiveKdfTbl r0Types 1)).bind fun _ =>
                bernoulliPMF (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0)
                  (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
            bernoulliPMF (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0)
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := fun rhoOf => by
          simp only [PMF.bind_const]
        calc (r0Config.secretDist.bind fun _ =>
                (uniform (BitVec 1 → BitVec 1)).bind fun rhoOf =>
                (uniform (BitVec 1)).bind fun _ =>
                (uniform (BitVec 1)).bind fun _ =>
                (uniform (BitVec 1)).bind fun _ =>
                (uniform (BitVec 1)).bind fun _ =>
                (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun _ =>
                (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun _ =>
                (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun _ =>
                (uniform (LiveKdfTbl r0Types 1)).bind fun _ =>
                  bernoulliPMF (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0)
                    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            = r0Config.secretDist.bind fun _ =>
                (uniform (BitVec 1 → BitVec 1)).bind fun rhoOf =>
                  bernoulliPMF (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0)
                    (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := by
              congr 1; funext _; congr 1; funext rhoOf; exact hdrop rhoOf
          _ = _ := PMF.bind_const _ _
      rw [← hbind, pmfBind_bernoulli_true_toReal_tsum _ _ hG]
    rw [hrho_dist, pmfBind_bernoulli_true_toReal _ _ (fun _ => by split_ifs <;> norm_num)]
    have hcard : Fintype.card (BitVec 1 → BitVec 1) = 4 := by decide
    have hsum : (∑ rhoOf : BitVec 1 → BitVec 1,
        if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0) = 1 / 2 := by
      have heq_f : ∀ rhoOf : BitVec 1 → BitVec 1,
          (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 / 4 : ℝ) else 0) =
          (1 / 4 : ℝ) * (if rhoOf 0#1 ≠ rhoOf 1#1 then (1 : ℝ) else 0) :=
        fun _ => by split_ifs <;> ring
      simp_rw [heq_f, ← Finset.mul_sum]
      have hcnt : (∑ rhoOf : BitVec 1 → BitVec 1,
          if rhoOf 0#1 ≠ rhoOf 1#1 then (1 : ℝ) else 0) = 2 := by
        have hc : (Finset.univ.filter fun rhoOf : BitVec 1 → BitVec 1 =>
            rhoOf 0#1 ≠ rhoOf 1#1).card = 2 := by decide
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
        norm_num
      rw [hcnt]; norm_num
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, hcard, hsum]
    norm_num
  exact hstep1.trans hstep2

/-- Exact `reducedProbNoUnpub` value for `r0DiffAdv` (`qD = 1`, `qRO = 0`): equals `1 / 8`.
Depends directly on both `smp.programHFO` (replacing `hFOProg` with `ctx.hFO` drops it to `1 / 16`)
and the `isDiffEpkForgery` branch (dropping that branch drops it to `0`) inside
`canonicalKdfDecap`. -/
theorem r0Diff_reducedProbNoUnpub_eq_eighth (b : Bool) :
    reducedProbNoUnpub r0Config r0DiffAdv b (fun _ _ => .botStage1) = 1 / 8 := by
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let _ : Nonempty r0Types.SharedSecret := r0Types.nonemptySharedSecret
  let F (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
      (hPk : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    if pkHashNoColl r0Config smp hPk then
      if smp.hKdf (1#1, 1#1,
          smp.hSs (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))) = 0#1
      then (1 : ℝ) else 0
    else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  rw [← r0Diff_avg_indicator_eq_eighth false b]
  rw [show (fun smp hCt hPk (_ : LiveFoTbl r0Types 1) =>
      if pkHashNoColl r0Config smp hPk then
        let ssX := if false = true then
          smp.programHSs r0Config hCt
            (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))
        else smp.hSs (smp.mStar, r0Config.codec.toCtHashEquiv (hCt (smp.challengeCt r0Config)))
        if smp.hKdf (1#1, 1#1, ssX) = 0#1 then (1 : ℝ) else 0
      else 0) = F from by funext smp hCt hPk hFO; simp [F]]
  rw [honestFullAvg_eq_bind_bernoulli r0Config F hF (honestCtxNoSsDist r0Config)
    (fun ctx => (uniform r0Types.SharedSecret).map fun ss =>
      (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO))
    (honestFullDist_eq_ctxNoSs_bind r0Config)]
  unfold reducedProbNoUnpub
  refine tsum_congr fun ctx => congrArg ((honestCtxNoSsDist r0Config ctx).toReal * ·) ?_
  rw [show (uniform r0Types.SharedSecret).map (fun ss =>
          (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
        (uniform r0Types.SharedSecret).bind fun ss =>
          PMF.pure (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss),
            ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
    PMF.bind_bind]
  simp_rw [PMF.pure_bind]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun ss =>
    hF (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO)]
  simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ss _ => ?_)
  dsimp only [F]
  have hnc_eq : pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk ↔
      pkHashNoColl r0Config (ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)) ctx.hPk :=
    Iff.rfl
  unfold canonicalKdfProj canonicalKdfAlg
  by_cases hnc : pkHashNoColl r0Config (ctx.withSs 0#1) ctx.hPk
  · rw [ite_eq_left hnc, ite_eq_left (hnc_eq.mp hnc)]
    refine (measProb_projectToSingleOracle_eq_interactiveProb
      (r0DiffAdv.toInteractiveQAlg (honestView r0Config (ctx.withSs 0#1) b)) .H_KDF
      (dropOracle (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk
        ((ctx.withSs 0#1).programHFO r0Config ctx.hPk ctx.hFO) ctx.hKdf) .H_KDF)
      (fun _ => canonicalKdfDecap r0Config b (fun _ _ => .botStage1) ctx)
      ((ctx.withSs (r0Config.codec.toSharedSecretEquiv.symm ss)).programHKdf r0Config)).trans ?_
    rw [r0DiffAdv_interactiveProb_eq]
    have hrho_ne : ctx.rhoOf 0#1 ≠ ctx.rhoOf 1#1 := fun heq => by
      have hpk_eq : ((ctx.withSs 0#1).pubKeys r0Config ⟨0, by decide⟩).2 =
          ((ctx.withSs 0#1).pubKeys r0Config ⟨1, by decide⟩).2 := by
        simp [HonestSample.pubKeys, HonestCtxNoSs.withSs, r0Config, r0Alg, heq]
      have h01 := hnc (congrArg (fun p => r0Config.codec.toPkHashEquiv (ctx.hPk p)) hpk_eq)
      exact absurd (congrArg Fin.val h01) (by decide)
    have hdiff : isDiffEpkForgery
        ⟨r0Config.epkStar, r0Config.alg.aeadEncrypt
          (r0Config.codec.toAeadKeyEquiv ctx.kStarBits) (r0Config.challengePt b),
          (ctx.toNoK.withK ctx.kStarBits).challengeCt r0Config⟩
        ⟨1#1, 0#1, (honestView r0Config (ctx.withSs 0#1) b).challenge.ctX⟩ := by
      refine ⟨rfl, ?_⟩
      change (1#1 : BitVec 1) ≠ 0#1
      decide
    have hnsame : ¬ isSameEpkForgery
        ⟨r0Config.epkStar, r0Config.alg.aeadEncrypt
          (r0Config.codec.toAeadKeyEquiv ctx.kStarBits) (r0Config.challengePt b),
          (ctx.toNoK.withK ctx.kStarBits).challengeCt r0Config⟩
        ⟨1#1, 0#1, (honestView r0Config (ctx.withSs 0#1) b).challenge.ctX⟩ := fun hs =>
      hdiff.2 hs.2.1
    unfold canonicalKdfDecap canonicalFoCheckWithKey
    rw [ite_eq_right hnsame, ite_eq_left hdiff]
    have hbv_cases : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
    rcases hbv_cases (ctx.hKdf (1#1, 1#1,
        ctx.hSs (ctx.mStar, ctx.hCt ((ctx.withSs 0#1).challengeCt r0Config)))) with hk | hk
    · have hfo := programAt_self (ctx.mStar, ctx.hPk (ctx.secretVec ^^^ ctx.rhoOf 0#1, ctx.rhoOf 0#1))
        ctx.rStarBits ctx.hFO
      dsimp only [r0Config, r0Alg, honestView, HonestCtxNoSs.withSs, HonestCtxNoSs.toNoK,
        HonestCtxNoK.withK, HonestSample.challengeQuery, HonestSample.challengeCt,
        HonestSample.challengePk, HonestSample.challengePkh, HonestSample.programHFO,
        HonestSample.challengeFoKey, HonestSample.pubKeys, HonestSample.rStar] at hk ⊢
      simp only [Equiv.refl_apply, BitVec.xor_zero, BitVec.zero_xor, r0_xor_cancel] at hk hfo ⊢
      have hkd : ctx.hKdf (1#1, 1#1,
          ctx.hSs (ctx.mStar, ctx.hCt
            (ctx.rhoOf 0#1, ctx.rStarBits,
              ctx.secretVec ^^^ ctx.rhoOf 0#1 ^^^ ctx.rStarBits ^^^ ctx.mStar))) = 0#1 := hk
      have hfo' : programAt (ctx.mStar, ctx.hPk (ctx.secretVec ^^^ ctx.rhoOf 0#1, ctx.rhoOf 0#1))
          ctx.rStarBits ctx.hFO
          (ctx.mStar, ctx.hPk (ctx.secretVec ^^^ ctx.rhoOf 0#1, ctx.rhoOf 0#1)) =
          ctx.rStarBits := hfo
      simp_rw [hkd, hfo']
      simp
    · dsimp only [r0Config, r0Alg, honestView, HonestCtxNoSs.withSs, HonestCtxNoSs.toNoK,
        HonestCtxNoK.withK, HonestSample.challengeQuery, HonestSample.challengeCt,
        HonestSample.challengePk, HonestSample.challengePkh, HonestSample.programHFO,
        HonestSample.challengeFoKey, HonestSample.pubKeys, HonestSample.rStar] at hk ⊢
      simp only [Equiv.refl_apply, BitVec.xor_zero, BitVec.zero_xor, r0_xor_cancel] at hk ⊢
      have hkd : ctx.hKdf (1#1, 1#1,
          ctx.hSs (ctx.mStar, ctx.hCt
            (ctx.rhoOf 0#1, ctx.rStarBits,
              ctx.secretVec ^^^ ctx.rhoOf 0#1 ^^^ ctx.rStarBits ^^^ ctx.mStar))) = 1#1 := hk
      simp_rw [hkd]
      have hlhs : ∀ r' : BitVec 1,
          (if (ctx.rhoOf 0#1, ctx.rStarBits,
              ctx.secretVec ^^^ ctx.rhoOf 0#1 ^^^ ctx.rStarBits ^^^ ctx.mStar) =
            (ctx.rhoOf 1#1, r', ctx.secretVec ^^^ ctx.rhoOf 1#1 ^^^ r' ^^^ ctx.mStar)
          then U12Outcome.note 1#1 else .botStage1) = .botStage1 := fun r' => by
        split_ifs with h
        · exact absurd (congrArg Prod.fst h) hrho_ne
        · rfl
      rw [hlhs, ite_eq_right (by decide : (1#1 : BitVec 1) ≠ 0#1)]
      rfl
  · rw [ite_eq_right hnc, ite_eq_right (mt hnc_eq.mpr hnc)]
    simp [measProb]

/-- Exact `probHonestGame1NoColl` value for `r0DiffAdv` (`qD = 1`, `qRO = 0`): equals `1 / 8`,
matching `r0Diff_reducedProbNoUnpub_eq_eighth` identically despite the pointwise `ctx.hSs` vs
`programHSs` mismatch. -/
theorem r0Diff_probHonestGame1NoColl_eq_eighth (b : Bool) :
    probHonestGame1NoColl r0Config r0DiffAdv b = 1 / 8 := by
  rw [← r0Diff_avg_indicator_eq_eighth true b]
  unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
  refine tsum_congr fun smp => congrArg ((honestSampleDist r0Config smp).toReal * ·) ?_
  refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
    Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
  dsimp only
  by_cases hnc : pkHashNoColl r0Config smp hPk
  · rw [ite_eq_left hnc, ite_eq_left hnc, r0DiffAdv_interactiveProb_eq]
    have hrho_ne : smp.rhoOf 0#1 ≠ smp.rhoOf 1#1 := fun heq => by
      have hpk_eq : (smp.pubKeys r0Config ⟨0, by decide⟩).2 =
          (smp.pubKeys r0Config ⟨1, by decide⟩).2 := by
        simp [HonestSample.pubKeys, r0Config, r0Alg, heq]
      have h01 := hnc (congrArg (fun p => r0Config.codec.toPkHashEquiv (hPk p)) hpk_eq)
      exact absurd (congrArg Fin.val h01) (by decide)
    unfold honestDecapOracle decapU12Oracle decapU12With
    have hneq : (⟨1#1, 0#1, (honestView r0Config smp b).challenge.ctX⟩ : DecapQuery r0Types) ≠
        smp.challengeQuery r0Config b := fun h => by
      have h1 : (1#1 : BitVec 1) = 0#1 := congrArg DecapQuery.epk h
      exact absurd h1 (by decide)
    rw [ite_eq_right hneq]
    have hne_kdf : ((1#1, 1#1, smp.ssStarBits) : LiveKdfDom r0Types) ≠
        (0#1, 0#1, smp.ssStarBits) := fun h => by
      have h1 : (1#1 : BitVec 1) = 0#1 := congrArg (fun p => p.2.1) h
      exact absurd h1 (by decide)
    have hbv_cases : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
    rcases hbv_cases (smp.hKdf (1#1, 1#1, smp.ssStarBits)) with hk | hk
    · dsimp only [r0Config, r0Alg, honestView, HonestSample.honestGame1Tables,
        HonestSample.programHSs, HonestSample.programHFO, HonestSample.programHKdf,
        HonestSample.challengeQuery, HonestSample.challengeCt, HonestSample.challengePk,
        HonestSample.challengePkh, HonestSample.challengeSsKey, HonestSample.challengeFoKey,
        HonestSample.challengeKdfKey, HonestSample.pubKeys, HonestSample.rStar,
        HonestSample.ssStar, HonestOracleCodec.toTables]
      simp only [XiphosOracleCodec.toTables, HonestOracleCodec.toCodec,
        HonestSample.honestGame1Tables, HonestSample.programHSs, HonestSample.programHFO,
        HonestSample.programHKdf, HonestSample.challengeCt, HonestSample.challengeCth,
        HonestSample.challengePk, HonestSample.challengePkh, HonestSample.challengeSsKey,
        HonestSample.challengeFoKey, HonestSample.challengeKdfKey, HonestSample.pubKeys,
        HonestSample.rStar, HonestSample.ssStar, Equiv.refl_apply, BitVec.xor_zero,
        BitVec.zero_xor, r0_xor_cancel, programAt_self, programAt_ne hne_kdf, hk]
      simp [hk]
    · dsimp only [r0Config, r0Alg, honestView, HonestSample.honestGame1Tables,
        HonestSample.programHSs, HonestSample.programHFO, HonestSample.programHKdf,
        HonestSample.challengeQuery, HonestSample.challengeCt, HonestSample.challengePk,
        HonestSample.challengePkh, HonestSample.challengeSsKey, HonestSample.challengeFoKey,
        HonestSample.challengeKdfKey, HonestSample.pubKeys, HonestSample.rStar,
        HonestSample.ssStar, HonestOracleCodec.toTables]
      simp only [XiphosOracleCodec.toTables, HonestOracleCodec.toCodec,
        HonestSample.honestGame1Tables, HonestSample.programHSs, HonestSample.programHFO,
        HonestSample.programHKdf, HonestSample.challengeCt, HonestSample.challengeCth,
        HonestSample.challengePk, HonestSample.challengePkh, HonestSample.challengeSsKey,
        HonestSample.challengeFoKey, HonestSample.challengeKdfKey, HonestSample.pubKeys,
        HonestSample.rStar, HonestSample.ssStar, Equiv.refl_apply, BitVec.xor_zero,
        BitVec.zero_xor, r0_xor_cancel, programAt_self, programAt_ne hne_kdf, hk]
      have hlhs : ∀ r' : BitVec 1,
          (if (smp.rhoOf 0#1, smp.rStarBits,
              smp.secretVec ^^^ smp.rhoOf 0#1 ^^^ smp.rStarBits ^^^ smp.mStar) =
            (smp.rhoOf 1#1, r', smp.secretVec ^^^ smp.rhoOf 1#1 ^^^ r' ^^^ smp.mStar)
          then U12Outcome.note 1#1 else .botStage1) = .botStage1 := fun r' => by
        split_ifs with h
        · exact absurd (congrArg Prod.fst h) hrho_ne
        · rfl
      rw [hlhs]
      simp [hk]
  · rw [ite_eq_right hnc, ite_eq_right hnc]

/-- `reducedProbGuarded` vanishes for `r0DiffAdv` because `guardDiffEpkOracle` returns
`.botStage1` on the different-`epk` forgery query. -/
theorem r0Diff_reducedProbGuarded_eq_zero (b : Bool) :
    reducedProbGuarded r0Config r0DiffAdv b (fun _ _ => .botStage1) = 0 := by
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  unfold reducedProbGuarded
  have hzero : ∀ ctx : HonestCtxNoSsKdf r0Types 1,
      (honestCtxNoSsKdfDist r0Config ctx).toReal *
        ((∑ ss : r0Types.SharedSecret, ∑ hKdf : LiveKdfTbl r0Types 1,
          let smp := ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl r0Config smp ctx.hPk then
            interactiveProb (r0DiffAdv.toInteractiveQAlg (honestView r0Config smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardDiffEpkOracle (honestView r0Config smp b).challenge
                (canonicalDiffOtherDecap r0Config (fun _ _ => .botStage1) ctx))
          else 0) / ((Fintype.card r0Types.SharedSecret : ℝ) *
            (Fintype.card (LiveKdfTbl r0Types 1) : ℝ))) = 0 := fun ctx => by
    refine mul_eq_zero_of_right _ (div_eq_zero_iff.mpr (Or.inl ?_))
    refine Finset.sum_eq_zero fun ss _ => Finset.sum_eq_zero fun hKdf _ => ?_
    dsimp only
    split_ifs
    · rw [r0DiffAdv_interactiveProb_eq]
      have hdiff : isDiffEpkForgery
          (honestView r0Config (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf) b).challenge
          ⟨1#1, 0#1,
            (honestView r0Config (ctx.withSsKdf (r0Config.codec.toSharedSecretEquiv.symm ss) hKdf) b).challenge.ctX⟩ :=
        ⟨rfl, by change (1#1 : BitVec 1) ≠ 0#1; decide⟩
      simp [guardDiffEpkOracle, hdiff]
    · rfl
  simp_rw [hzero, tsum_zero]

/-- Concrete `qD = 1` `ReducedLiveHop12Witness` on `r0Config` / `r0DiffAdv` (`M = 2`, `m = 1`,
`qRO = 0`), with zero `hUnpub` gap and an active `isDiffEpkForgery` query. -/
noncomputable def r0ReducedHop12Witness_q1 (b : Bool) :
    ReducedLiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (State_ffp := Bool) (γ := 1) r0Config r0DiffAdv [0#1, 1#1] b where
  nonChalDecap := fun _ _ => .botStage1
  hUnpub := by
    rw [r0Diff_probHonestGame1NoColl_eq_eighth, r0Diff_reducedProbNoUnpub_eq_eighth,
      sub_self, abs_zero]
    exact unpubDivError_nonneg _ _ _ _ _ _ _
  εFresh := 1
  hFresh := fun c => le_of_eq (by
    unfold aeadFreshAcceptProb
    have hp : (0 : ℝ) < @Fintype.card r0Types.AeadKey r0Types.fintypeAeadKey :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ r0Types.fintypeAeadKey r0Types.nonemptyAeadKey)
    have hfilt : ((@Finset.univ r0Types.AeadKey r0Types.fintypeAeadKey).filter
        fun k => (r0Config.alg.aeadDecrypt k c).isSome) =
        @Finset.univ r0Types.AeadKey r0Types.fintypeAeadKey := by
      ext k; simp [r0Config, r0Alg]
    rw [hfilt, Finset.card_univ, div_self hp.ne'])
  extSpecs := fun _ =>
    { preSteps := []
      valReal := LinearMap.id
      valDiag := LinearMap.id
      candFn := fun _ => none }
  extFinalSteps := []
  extProj := LinearMap.id
  extInit := 0
  extInit_norm := by simp
  extValid :=
    { hp_nn := by positivity
      hM := ⟨rfl, fun _ _ => rfl⟩
      hM_comm := fun _ _ => rfl
      hpre_u := fun _ => IsUnitary.id
      hreal_u := fun _ => IsUnitary.id
      hdiag_u := fun _ => IsUnitary.id
      hfinal_u := IsUnitary.id
      hval_diff := fun _ _ => by simp
      htwo := fun _ _ _ => Or.inl (fun _ _ => rfl)
      hpre_valid := fun _ _ _ => trivial
      hdiag_comm := fun _ _ _ _ => rfl
      hfinal_valid := fun _ => trivial }
  extQFO := fun _ => by simp [suffixFOSince, suffixStepsFOQueryCount]
  hExtStart := by
    rw [r0Diff_reducedProbGuarded_eq_zero]
    simp [hybridDiag, runHybrid, runHybridRange, runSuffixSteps, measProb]
  ffpChain :=
    { init := 0
      init_norm_le := by simp
      preStep := fun _ => LinearMap.id
      R_X := fun _ => LinearMap.id
      R_S := fun _ => LinearMap.id
      postFinal := LinearMap.id
      outProj := coordProj {true}
      failPre := fun _ => 0
      failPost := fun _ => 0
      outProj_isProj := coordProj_isProj _
      failPre_isProj := fun _ => ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      failPost_isProj := fun _ => ⟨by ext ψ x; simp, fun _ _ => by simp⟩
      preStep_contr := fun _ => IsContraction.id
      R_X_contr := fun _ => IsContraction.id
      R_S_contr := fun _ => IsContraction.id
      postFinal_contr := IsContraction.id
      outProj_comm_failPost := fun _ _ => by simp
      postFinal_comm_failPost := fun _ _ => by simp
      preStep_comm_failPost := fun _ _ _ _ => by simp
      R_X_comm_failPost := fun _ _ _ _ => by simp
      failPost_R_X := fun _ _ => by simp
      failPost_R_S := fun _ _ => by simp
      round_agree := fun _ _ => by simp }
  ffpInit := fun _ => 0
  ffpInit_norm := fun _ => by simp
  ffpPreStep := fun _ _ => LinearMap.id
  ffpPreStep_contr := fun _ _ => IsContraction.id
  ffpRS := fun _ _ => LinearMap.id
  ffpRS_contr := fun _ _ => IsContraction.id
  ffpLastState := fun _ => 0
  ffpLastState_norm := fun _ => by simp
  ffpReadCand := fun _ => none
  δStar := 0
  hδStar := le_rfl
  ffpLink :=
    { stop_round_eq := fun i => by
        fin_cases i
        change mFfpNgStopProbAt (canonicalMFfpNgGameOfCfg r0Config).toGame _ _ ⟨0, by decide⟩ =
          measProb _ _
        unfold mFfpNgStopProbAt FinDist.expect
        have hzero : ∀ ps : (Fin 2 → r0Types.Pk) × (r0Types.SecretVec × (Fin 2 → r0Types.Seed)),
            ∀ ψ : QState Bool,
            mFfpNgCheckProj (canonicalMFfpNgGameOfCfg r0Config).toGame
              (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        simp [mkSecretFreeMFfpNgAdv, hzero, measProb,
          norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Finset.sum_const_zero]
      stop_last_eq := by
        unfold mFfpNgStopProbAt FinDist.expect
        have hzero : ∀ ps : (Fin 2 → r0Types.Pk) × (r0Types.SecretVec × (Fin 2 → r0Types.Seed)),
            ∀ ψ : QState Bool,
            mFfpNgCheckProj (canonicalMFfpNgGameOfCfg r0Config).toGame
              (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          mul_zero, Finset.sum_const_zero] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    have hzero : ∀ ps : (Fin 2 → r0Types.Pk) × (r0Types.SecretVec × (Fin 2 → r0Types.Seed)),
        ∀ ψ : QState Bool,
        mFfpNgCheckProj (canonicalMFfpNgGameOfCfg r0Config).toGame
          (fun _ => none) ps.1 ps.2 ψ = 0 := fun ps ψ => by
      ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
    rw [Fin.sum_univ_two]
    simp [mkSecretFreeMFfpNgAdv, hzero, measProb, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, Finset.sum_const_zero]
  hFfpStart := by
    have hzero : (hybridRecord
        (fun _ : Fin 1 => (⟨[], LinearMap.id, LinearMap.id, fun _ => none⟩ :
          RoundSpec Unit Unit Unit 1 1)) [] 1 (0 : CandState Unit Unit Unit 1 1)) = 0 := by
      simp [hybridRecord, runHybrid, runHybridRange, runSuffixSteps, candRecordOp]
    rw [hzero]
    unfold RecordedHybridChain.hybridProb RecordedHybridChain.hybridStateAt
    rw [RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux.eq_def]
    simp [measProb]

/-- **Non-emptiness of `ReducedLiveHop12Witness` at `M = 2, qD = 1, qRO = 0`.** Exhibits
`r0ReducedHop12Witness_q1` on `r0Config` / `r0DiffAdv` with active `isDiffEpkForgery`,
`programHFO`, and `reducedProbNoUnpub = probHonestGame1NoColl = 1 / 8`. -/
theorem reducedLiveHop12_q1_witness_exists (b : Bool) :
    ∃ _R : ReducedLiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
        (State_ffp := Bool) (γ := 1) r0Config r0DiffAdv [0#1, 1#1] b,
      probHonestGame1NoColl r0Config r0DiffAdv b = 1 / 8 ∧
      reducedProbNoUnpub r0Config r0DiffAdv b (fun _ _ => .botStage1) = 1 / 8 :=
  ⟨r0ReducedHop12Witness_q1 b, r0Diff_probHonestGame1NoColl_eq_eighth b,
    r0Diff_reducedProbNoUnpub_eq_eighth b⟩

/-- Single-key (`M = 1`, `m = 1`) honest QROM configuration on `r0Types` where `pkHashNoColl`
holds identically and `unpubDivError 1 0 0 0 2 2 1 = 0`. -/
noncomputable def r0M1Config : HonestQromConfig r0Types 1 1 where
  alg := r0Alg
  codec := r0Config.codec
  secretDist := uniform (BitVec 1)
  diversifiers _ := 0#1
  diversifiers_injective := fun i j _ => Subsingleton.elim i j
  challengeIdx := ⟨0, by decide⟩
  ivkC := 0#1
  epkStar := 0#1
  pt0 := 0#1
  pt1 := 1#1

/-- Zero-decryption-query (`qD = 0`) adversary querying `H_ct(ct*) → cth`, `H_ss(0#1, cth) → ss`,
and `H_KDF(0#1, 0#1, ss) → k`, accepting iff `k = pv.challenge.aeadCt` (which is `k*` when
`b = false`). Exposes the `programHSs` vs unprogrammed `ctx.hSs` gap in `canonicalKdfAlg`. -/
noncomputable def r0SsKdfAdv : InteractiveXiphosQAdv r0Types 1 1 0 Unit where
  sched _ := [.H_ct, .H_ss, .H_KDF]
  initStateOf pv :=
    QState.basis (fun j => match j with
      | .H_div => ((0#1, 0#1), 0#1)
      | .H_ct => (pv.challenge.ctX, 0#1)
      | .H_ss => ((0#1, 0#1), 0#1)
      | .H_fb => ((0#1, 0#1), 0#1)
      | .H_pk => ((0#1, 0#1), 0#1)
      | .H_FO => ((0#1, 0#1), 0#1)
      | .H_KDF => ((0#1, 0#1, 0#1), 0#1), ())
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ k :=
    if k.val = 1 then
      involUnitary fun s =>
        (Function.update s.1 .H_ss (((s.1 .H_ss).1.1, (s.1 .H_ss).1.2 ^^^ (s.1 .H_ct).2),
          (s.1 .H_ss).2), s.2)
    else if k.val = 2 then
      involUnitary fun s =>
        (Function.update s.1 .H_KDF
          (((s.1 .H_KDF).1.1, (s.1 .H_KDF).1.2.1, (s.1 .H_KDF).1.2.2 ^^^ (s.1 .H_ss).2),
            (s.1 .H_KDF).2), s.2)
    else LinearMap.id
  blockUnitariesOf_unitary _ _ _ k := by
    by_cases h1 : k.val = 1
    · simp only [h1, ↓reduceIte]
      refine r0_involUnitary_isUnitary fun ⟨reg, w⟩ => ?_
      simp [Function.update_self, Function.update_of_ne, BitVec.xor_assoc]
    · by_cases h2 : k.val = 2
      · simp only [h2, ↓reduceIte]
        refine r0_involUnitary_isUnitary fun ⟨reg, w⟩ => ?_
        simp [Function.update_self, Function.update_of_ne, BitVec.xor_assoc]
      · simp only [h1, h2, ↓reduceIte]; exact IsUnitary.id
  queryExtractOf pv _ _ := pv.challenge
  outProjOf pv _ := coordProj {s | (s.1 .H_KDF).2 = pv.challenge.aeadCt}
  outProjOf_isProj _ _ := coordProj_isProj _

/-- `r0SsKdfAdv` makes zero `H_div` queries. -/
theorem r0SsKdfAdv_qRO_div : r0SsKdfAdv.qRO .H_div = 0 := by
  change totalQueryCount r0SsKdfAdv.sched .H_div = 0; decide

/-- `r0SsKdfAdv` makes zero `H_pk` queries. -/
theorem r0SsKdfAdv_qRO_pk : r0SsKdfAdv.qRO .H_pk = 0 := by
  change totalQueryCount r0SsKdfAdv.sched .H_pk = 0; decide

/-- `r0SsKdfAdv` makes exactly one `H_ss` query. -/
theorem r0SsKdfAdv_qRO_ss : r0SsKdfAdv.qRO .H_ss = 1 := by
  change totalQueryCount r0SsKdfAdv.sched .H_ss = 1; decide

/-- Exact acceptance probability of `r0SsKdfAdv` on any live table family `tbl`. -/
theorem r0SsKdfAdv_interactiveProb_eq (pv : PublicView r0Types 1)
    (tbl : LiveTables r0Types 1) (O : Fin 0 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    interactiveProb (r0SsKdfAdv.toInteractiveQAlg pv) tbl O =
      if tbl .H_KDF (0#1, 0#1, tbl .H_ss (0#1, tbl .H_ct pv.challenge.ctX)) =
          pv.challenge.aeadCt
      then 1 else 0 := by
  let reg0 : (j : XiphosOracleId) → xiphosQDom r0Types j × BitVec 1 := fun j =>
    match j with
    | .H_div => ((0#1, 0#1), 0#1)
    | .H_ct => (pv.challenge.ctX, 0#1)
    | .H_ss => ((0#1, 0#1), 0#1)
    | .H_fb => ((0#1, 0#1), 0#1)
    | .H_pk => ((0#1, 0#1), 0#1)
    | .H_FO => ((0#1, 0#1), 0#1)
    | .H_KDF => ((0#1, 0#1, 0#1), 0#1)
  let cth := tbl .H_ct pv.challenge.ctX
  let ss := tbl .H_ss (0#1, cth)
  let k := tbl .H_KDF (0#1, 0#1, ss)
  let reg1 := Function.update reg0 .H_ct (pv.challenge.ctX, cth)
  let reg2 := Function.update reg1 .H_ss ((0#1, cth), 0#1)
  let reg3 := Function.update reg2 .H_ss ((0#1, cth), ss)
  let reg4 := Function.update reg3 .H_KDF ((0#1, 0#1, ss), 0#1)
  let reg5 := Function.update reg4 .H_KDF ((0#1, 0#1, ss), k)
  have hrun : runBlockOp tbl [.H_ct, .H_ss, .H_KDF]
      ((r0SsKdfAdv.toInteractiveQAlg pv).blockUnitaries ⟨0, by decide⟩ Fin.elim0)
      (QState.basis (reg0, ())) = QState.basis (reg5, ()) := by
    have hstep1 : multiXorOracle .H_ct (tbl .H_ct) (QState.basis (reg0, ())) =
        QState.basis (reg1, ()) := by
      ext ⟨r, u⟩
      simp only [multiXorOracle_apply, QState.basis]
      have hiff : (Function.update r .H_ct ((r .H_ct).1, (r .H_ct).2 ^^^ tbl .H_ct (r .H_ct).1) =
          reg0) ↔ (r = reg1) := by
        constructor
        · intro heq
          funext j
          have hj := congrFun heq j
          by_cases h : j = .H_ct
          · subst h
            simp only [Function.update_self, reg0, reg1] at hj ⊢
            have h1 : (r .H_ct).1 = pv.challenge.ctX := congrArg Prod.fst hj
            have h2 : (r .H_ct).2 ^^^ tbl .H_ct (r .H_ct).1 = 0#1 := congrArg Prod.snd hj
            rw [h1] at h2
            refine Prod.ext h1 ?_
            have := congrArg (· ^^^ tbl .H_ct pv.challenge.ctX) h2
            simpa [BitVec.xor_assoc] using this
          · simpa [Function.update_of_ne h, reg1] using hj
        · intro heq; subst heq
          funext j; by_cases h : j = .H_ct
          · subst h; simp [reg1, reg0, cth]
          · simp [Function.update_of_ne h, reg1]
      simp [hiff]
    have hstep2 : (involUnitary fun s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit =>
        (Function.update s.1 .H_ss (((s.1 .H_ss).1.1, (s.1 .H_ss).1.2 ^^^ (s.1 .H_ct).2),
          (s.1 .H_ss).2), s.2)) (QState.basis (reg1, ())) = QState.basis (reg2, ()) := by
      ext ⟨r, u⟩
      simp only [involUnitary_apply, QState.basis]
      have hiff : (Function.update r .H_ss (((r .H_ss).1.1, (r .H_ss).1.2 ^^^ (r .H_ct).2),
          (r .H_ss).2) = reg1) ↔ (r = reg2) := by
        constructor
        · intro heq
          funext j
          have hj := congrFun heq j
          by_cases h : j = .H_ss
          · subst h
            have hct : r .H_ct = reg1 .H_ct := by
              simpa [Function.update_of_ne] using congrFun heq .H_ct
            simp only [Function.update_self, reg2, reg1, reg0] at hj hct ⊢
            rw [hct] at hj
            have h1 := congrArg (fun p => p.1.1) hj
            have h2 := congrArg (fun p => p.1.2) hj
            have h3 := congrArg Prod.snd hj
            refine Prod.ext (Prod.ext h1 ?_) h3
            have := congrArg (· ^^^ cth) h2
            simpa [BitVec.xor_assoc] using this
          · simpa [Function.update_of_ne h, reg2] using hj
        · intro heq; subst heq
          funext j; by_cases h : j = .H_ss
          · subst h; simp [reg2, reg1, reg0, cth]
          · simp [Function.update_of_ne h, reg2]
      simp [hiff]
    have hstep3 : multiXorOracle .H_ss (tbl .H_ss) (QState.basis (reg2, ())) =
        QState.basis (reg3, ()) := by
      ext ⟨r, u⟩
      simp only [multiXorOracle_apply, QState.basis]
      have hiff : (Function.update r .H_ss ((r .H_ss).1, (r .H_ss).2 ^^^ tbl .H_ss (r .H_ss).1) =
          reg2) ↔ (r = reg3) := by
        constructor
        · intro heq
          funext j
          have hj := congrFun heq j
          by_cases h : j = .H_ss
          · subst h
            simp only [Function.update_self, reg3, reg2, reg1, reg0] at hj ⊢
            have h1 : (r .H_ss).1 = (0#1, cth) := congrArg Prod.fst hj
            have h2 : (r .H_ss).2 ^^^ tbl .H_ss (r .H_ss).1 = 0#1 := congrArg Prod.snd hj
            rw [h1] at h2
            refine Prod.ext h1 ?_
            have := congrArg (· ^^^ ss) h2
            simpa [BitVec.xor_assoc, ss] using this
          · simpa [Function.update_of_ne h, reg3] using hj
        · intro heq; subst heq
          funext j; by_cases h : j = .H_ss
          · subst h; simp [reg3, reg2, reg1, reg0, ss]
          · simp [Function.update_of_ne h, reg3]
      simp [hiff]
    have hstep4 : (involUnitary fun s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit =>
        (Function.update s.1 .H_KDF
          (((s.1 .H_KDF).1.1, (s.1 .H_KDF).1.2.1, (s.1 .H_KDF).1.2.2 ^^^ (s.1 .H_ss).2),
            (s.1 .H_KDF).2), s.2)) (QState.basis (reg3, ())) = QState.basis (reg4, ()) := by
      ext ⟨r, u⟩
      simp only [involUnitary_apply, QState.basis]
      have hiff : (Function.update r .H_KDF
          (((r .H_KDF).1.1, (r .H_KDF).1.2.1, (r .H_KDF).1.2.2 ^^^ (r .H_ss).2),
            (r .H_KDF).2) = reg3) ↔ (r = reg4) := by
        constructor
        · intro heq
          funext j
          have hj := congrFun heq j
          by_cases h : j = .H_KDF
          · subst h
            have hss : r .H_ss = reg3 .H_ss := by
              simpa [Function.update_of_ne] using congrFun heq .H_ss
            simp only [Function.update_self, reg4, reg3, reg2, reg1, reg0] at hj hss ⊢
            rw [hss] at hj
            have h1 := congrArg (fun p => p.1.1) hj
            have h2 := congrArg (fun p => p.1.2.1) hj
            have h3 := congrArg (fun p => p.1.2.2) hj
            have h4 := congrArg Prod.snd hj
            refine Prod.ext (Prod.ext h1 (Prod.ext h2 ?_)) h4
            have := congrArg (· ^^^ ss) h3
            simpa [BitVec.xor_assoc] using this
          · simpa [Function.update_of_ne h, reg4] using hj
        · intro heq; subst heq
          funext j; by_cases h : j = .H_KDF
          · subst h; simp [reg4, reg3, reg2, reg1, reg0, ss]
          · simp [Function.update_of_ne h, reg4]
      simp [hiff]
    have hstep5 : multiXorOracle .H_KDF (tbl .H_KDF) (QState.basis (reg4, ())) =
        QState.basis (reg5, ()) := by
      ext ⟨r, u⟩
      simp only [multiXorOracle_apply, QState.basis]
      have hiff : (Function.update r .H_KDF
          ((r .H_KDF).1, (r .H_KDF).2 ^^^ tbl .H_KDF (r .H_KDF).1) = reg4) ↔ (r = reg5) := by
        constructor
        · intro heq
          funext j
          have hj := congrFun heq j
          by_cases h : j = .H_KDF
          · subst h
            simp only [Function.update_self, reg5, reg4, reg3, reg2, reg1, reg0] at hj ⊢
            have h1 : (r .H_KDF).1 = (0#1, 0#1, ss) := congrArg Prod.fst hj
            have h2 : (r .H_KDF).2 ^^^ tbl .H_KDF (r .H_KDF).1 = 0#1 := congrArg Prod.snd hj
            rw [h1] at h2
            refine Prod.ext h1 ?_
            have := congrArg (· ^^^ k) h2
            simpa [BitVec.xor_assoc, k] using this
          · simpa [Function.update_of_ne h, reg5] using hj
        · intro heq; subst heq
          funext j; by_cases h : j = .H_KDF
          · subst h; simp [reg5, reg4, reg3, reg2, reg1, reg0, k]
          · simp [Function.update_of_ne h, reg5]
      simp [hiff]
    simp only [runBlockOp, runBlockOpAux, r0SsKdfAdv, InteractiveXiphosQAdv.toInteractiveQAlg,
      LinearMap.comp_apply, List.length_cons, List.length_nil]
    let u1 : QState (MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit) :=
      involUnitary fun s =>
        (Function.update s.1 .H_ss (((s.1 .H_ss).1.1, (s.1 .H_ss).1.2 ^^^ (s.1 .H_ct).2),
          (s.1 .H_ss).2), s.2)
    let u2 : QState (MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit) :=
      involUnitary fun s =>
        (Function.update s.1 .H_KDF
          (((s.1 .H_KDF).1.1, (s.1 .H_KDF).1.2.1, (s.1 .H_KDF).1.2.2 ^^^ (s.1 .H_ss).2),
            (s.1 .H_KDF).2), s.2)
    change LinearMap.id (multiXorOracle .H_KDF (tbl .H_KDF)
      (u2 (multiXorOracle .H_ss (tbl .H_ss)
        (u1 (multiXorOracle .H_ct (tbl .H_ct)
          (LinearMap.id (QState.basis (reg0, ())))))))) = QState.basis (reg5, ())
    rw [LinearMap.id_apply, LinearMap.id_apply]
    have h1' : multiXorOracle .H_ct (tbl .H_ct) (QState.basis (reg0, ())) =
        QState.basis (reg1, ()) := hstep1
    have h2' : u1 (QState.basis (reg1, ())) = QState.basis (reg2, ()) := hstep2
    have h3' : multiXorOracle .H_ss (tbl .H_ss) (QState.basis (reg2, ())) =
        QState.basis (reg3, ()) := hstep3
    have h4' : u2 (QState.basis (reg3, ())) = QState.basis (reg4, ()) := hstep4
    have h5' : multiXorOracle .H_KDF (tbl .H_KDF) (QState.basis (reg4, ())) =
        QState.basis (reg5, ()) := hstep5
    rw [h1', h2', h3', h4', h5']
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single Fin.elim0]
  · change measProb (coordProj {s | (s.1 .H_KDF).2 = pv.challenge.aeadCt})
      (runBlockOp tbl [.H_ct, .H_ss, .H_KDF]
        ((r0SsKdfAdv.toInteractiveQAlg pv).blockUnitaries ⟨0, by decide⟩ Fin.elim0)
        (QState.basis (reg0, ()))) = _
    rw [hrun]
    have hreg5 : (reg5 .H_KDF).2 = k := by simp [reg5]
    by_cases hk : k = pv.challenge.aeadCt
    · rw [ite_eq_left hk]
      have hc : coordProj {s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit |
          (s.1 .H_KDF).2 = pv.challenge.aeadCt} (QState.basis (reg5, ())) =
          QState.basis (reg5, ()) := by
        ext s
        by_cases h : s = (reg5, ())
        · subst h; simp [coordProj_apply, QState.basis, hreg5, hk]
        · simp [coordProj_apply, QState.basis, h]
      simp [measProb, hc, QState.norm_basis]
    · rw [ite_eq_right hk]
      have hc : coordProj {s : MultiReg (xiphosQDom r0Types) (fun _ => 1) Unit |
          (s.1 .H_KDF).2 = pv.challenge.aeadCt} (QState.basis (reg5, ())) = 0 := by
        ext s
        by_cases h : s = (reg5, ())
        · subst h; simp [coordProj_apply, QState.basis, hreg5, hk]
        · simp [coordProj_apply, QState.basis, h]
      simp [measProb, hc]
  · intro qs _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `probHonestGame1NoColl r0M1Config r0SsKdfAdv false = 7 / 8`. -/
theorem r0SsKdf_probHonestGame1NoColl_eq :
    probHonestGame1NoColl r0M1Config r0SsKdfAdv false = 7 / 8 := by
  let _ : Fintype r0Types.Seed := r0Types.fintypeSeed
  let _ : Nonempty r0Types.Seed := r0Types.nonemptySeed
  let _ : Fintype r0Types.Msg := r0Types.fintypeMsg
  let _ : Nonempty r0Types.Msg := r0Types.nonemptyMsg
  let _ : Fintype r0Types.CtHash := r0Types.fintypeCtHash
  let _ : Fintype r0Types.PkHash := r0Types.fintypePkHash
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let F (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
      (_ : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    let ssX := if smp.mStar = 0#1 then smp.ssStarBits
      else smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))
    if ssX = smp.ssStarBits then 1
    else if smp.hKdf (0#1, 0#1, ssX) = smp.kStarBits then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  have hgame : probHonestGame1NoColl r0M1Config r0SsKdfAdv false =
      honestFullAvg r0M1Config F := by
    unfold probHonestGame1NoColl honestFullAvg honestSampleAvg avgCtPkFo
    refine tsum_congr fun smp => congrArg ((honestSampleDist r0M1Config smp).toReal * ·) ?_
    refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
      Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
    have hnc : pkHashNoColl r0M1Config smp hPk := fun i j _ => Subsingleton.elim i j
    dsimp only
    rw [ite_eq_left hnc, r0SsKdfAdv_interactiveProb_eq]
    simp only [F, honestView, HonestSample.challengeQuery, HonestSample.challengeAeadCt,
      HonestSample.honestGame1Tables, HonestSample.programHSs, HonestSample.programHKdf,
      HonestSample.challengeSsKey, HonestSample.challengeKdfKey, HonestSample.kStar,
      HonestSample.ssStar, HonestQromConfig.challengePt]
    change (if smp.programHKdf r0M1Config
        (0#1, 0#1, smp.programHSs r0M1Config hCt (0#1, hCt (smp.challengeCt r0M1Config))) =
        smp.kStarBits ^^^ 0#1 then (1 : ℝ) else 0) = _
    rw [BitVec.xor_zero]
    unfold HonestSample.programHSs HonestSample.programHKdf
      HonestSample.challengeSsKey HonestSample.challengeKdfKey
    have hkey_kdf : (r0M1Config.alg.kaAgree r0M1Config.ivkC r0M1Config.epkStar,
        r0M1Config.epkStar, r0M1Config.codec.toSharedSecretEquiv smp.ssStarBits) =
        (0#1, 0#1, smp.ssStarBits) := rfl
    by_cases hm : smp.mStar = 0#1
    · have hss := programAt_self (smp.mStar, hCt (smp.challengeCt r0M1Config)) smp.ssStarBits smp.hSs
      have hkdf := programAt_self (0#1, 0#1, smp.ssStarBits) smp.kStarBits smp.hKdf
      change (if programAt (0#1, 0#1, smp.ssStarBits) smp.kStarBits smp.hKdf
          (0#1, 0#1, programAt (smp.mStar, hCt (smp.challengeCt r0M1Config))
            smp.ssStarBits smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))) =
          smp.kStarBits then (1 : ℝ) else 0) = _
      rw [hm] at hss ⊢
      rw [hss, hkdf]
      simp only [↓reduceIte]
    · have hne : (0#1, hCt (smp.challengeCt r0M1Config)) ≠
          (smp.mStar, hCt (smp.challengeCt r0M1Config)) :=
        fun h => hm (congrArg Prod.fst h).symm
      have hss := programAt_ne hne smp.ssStarBits smp.hSs
      change (if programAt (0#1, 0#1, smp.ssStarBits) smp.kStarBits smp.hKdf
          (0#1, 0#1, programAt (smp.mStar, hCt (smp.challengeCt r0M1Config))
            smp.ssStarBits smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))) =
          smp.kStarBits then (1 : ℝ) else 0) = _
      rw [hss]
      simp only [hm, ↓reduceIte]
      by_cases hs : smp.hSs (0#1, hCt (smp.challengeCt r0M1Config)) = smp.ssStarBits
      · have hkdf := programAt_self (0#1, 0#1, smp.ssStarBits) smp.kStarBits smp.hKdf
        rw [hs, hkdf, ite_eq_left rfl, ite_eq_left rfl]
      · have hne2 : (0#1, 0#1, smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))) ≠
            (0#1, 0#1, smp.ssStarBits) := fun h => hs (congrArg (fun p => p.2.2) h)
        have hkdf := programAt_ne hne2 smp.kStarBits smp.hKdf
        rw [hkdf, ite_eq_right hs]
  rw [hgame]
  let G (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
      (_ : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    let ssX := if smp.mStar = 0#1 then smp.ssStarBits
      else smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))
    if ssX = smp.ssStarBits then 1 else 1 / 2
  have hG : ∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [G]; split_ifs <;> norm_num
  have hstep1 : honestFullAvg r0M1Config F = honestFullAvg r0M1Config G := by
    rw [honestFullAvg_eq_bind_bernoulli r0M1Config F hF (honestCtxNoKdfDist r0M1Config)
      (fun ctx => (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
        (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoKdf_bind r0M1Config)]
    rw [honestFullAvg_eq_bind_bernoulli r0M1Config G hG (honestCtxNoKdfDist r0M1Config)
      (fun ctx => (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
        (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoKdf_bind r0M1Config)]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKdfDist r0M1Config ctx).toReal * ·) ?_
    have hmap_avg : ∀ (H : HonestSample r0Types 1 → (r0Types.Ct → BitVec 1) →
        (r0Types.Pk → BitVec 1) → LiveFoTbl r0Types 1 → ℝ)
        (hH : ∀ smp hCt hPk hFO, 0 ≤ H smp hCt hPk hFO ∧ H smp hCt hPk hFO ≤ 1),
        ((((uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
          (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (H p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hH p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hH p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
        (∑ hKdf : LiveKdfTbl r0Types 1,
          H ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO) /
          (Fintype.card (LiveKdfTbl r0Types 1) : ℝ) := fun H hH => by
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf => hH _ _ _ _)]
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
    rw [hmap_avg F hF, hmap_avg G hG]
    dsimp only [F, G]
    have hpos : (0 : ℝ) < Fintype.card (LiveKdfTbl r0Types 1) := Nat.cast_pos.mpr Fintype.card_pos
    let cth0 := ctx.hCt (HonestSample.challengeCt r0M1Config
      ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
        ctx.hDiv, ctx.hSs, ctx.hFb, fun _ => 0#1⟩)
    let ssX0 := if ctx.mStar = 0#1 then ctx.ssStarBits else ctx.hSs (0#1, cth0)
    by_cases hs : ssX0 = ctx.ssStarBits
    · have hl : ∀ hKdf : LiveKdfTbl r0Types 1,
          F ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 1 :=
        fun _ => by dsimp only [F]; exact ite_eq_left hs
      have hr : ∀ hKdf : LiveKdfTbl r0Types 1,
          G ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 1 :=
        fun _ => by dsimp only [G]; exact ite_eq_left hs
      rw [Finset.sum_congr rfl fun hKdf _ => hl hKdf,
        Finset.sum_congr rfl fun hKdf _ => hr hKdf]
    · have hl : ∀ hKdf : LiveKdfTbl r0Types 1,
          F ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO =
          if hKdf (0#1, 0#1, ssX0) = ctx.kStarBits then 1 else 0 :=
        fun _ => by dsimp only [F]; exact ite_eq_right hs
      have hr : ∀ hKdf : LiveKdfTbl r0Types 1,
          G ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 1 / 2 :=
        fun _ => by dsimp only [G]; exact ite_eq_right hs
      rw [Finset.sum_congr rfl fun hKdf _ => hl hKdf,
        Finset.sum_congr rfl fun hKdf _ => hr hKdf, avg_table_eval_eq_half,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  rw [hstep1]
  have havg_s : (honestFullAvg r0M1Config G) =
      (((uniform (BitVec 1)).bind fun mStar =>
        (uniform (r0Types.Msg × r0Types.CtHash → BitVec 1)).bind fun hSs =>
          (uniform (BitVec 1)).bind fun ssStar =>
            bernoulliPMF (if mStar = 0#1 then (1 : ℝ)
              else if hSs (0#1, 0#1) = ssStar then 1 else 1 / 2)
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal := by
    let G' (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
        (_ : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
      if smp.mStar = 0#1 then 1
      else if smp.hSs (0#1, hCt (smp.challengeCt r0M1Config)) = smp.ssStarBits then 1 else 1 / 2
    have hGG' : G = G' := by
      funext smp hCt hPk hFO
      dsimp only [G, G']
      by_cases hm : smp.mStar = 0#1 <;> simp [hm]
    rw [hGG', honestFullAvg_eq_tsum r0M1Config G' (hGG' ▸ hG)]
    rw [← pmfBind_bernoulli_true_toReal_tsum (honestFullDist r0M1Config) _
      (fun p => (hGG' ▸ hG) p.1 p.2.1 p.2.2.1 p.2.2.2)]
    unfold honestFullDist honestSampleDist
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    have hinner_eq : ∀ (s : BitVec 1) (rhoOf : BitVec 1 → BitVec 1),
        ((uniform (BitVec 1)).bind fun mStar =>
          (uniform (BitVec 1)).bind fun rBits =>
          (uniform (BitVec 1)).bind fun ssBits =>
          (uniform (BitVec 1)).bind fun kBits =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hDiv =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hFb =>
          (uniform (LiveKdfTbl r0Types 1)).bind fun hKdf =>
          (uniform (r0Types.Ct → BitVec 1)).bind fun hCt =>
          (uniform (r0Types.Pk → BitVec 1)).bind fun _ =>
          (uniform (LiveFoTbl r0Types 1)).bind fun _ =>
            bernoulliPMF (if mStar = 0#1 then (1 : ℝ)
              else if hSs (0#1, hCt (HonestSample.challengeCt r0M1Config
                ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩)) = ssBits
                then 1 else 1 / 2)
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
        ((uniform (BitVec 1)).bind fun mStar =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
          (uniform (BitVec 1)).bind fun ssStar =>
            bernoulliPMF (if mStar = 0#1 then (1 : ℝ)
              else if hSs (0#1, 0#1) = ssStar then 1 else 1 / 2)
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) := fun s rhoOf => by
      refine congrArg _ (funext fun mStar => ?_)
      by_cases hm : mStar = 0#1
      · simp only [hm, ↓reduceIte]
        have hb1 : ∀ (h1 : (0 : ℝ) ≤ 1) (h2 : (1 : ℝ) ≤ 1),
            bernoulliPMF (1 : ℝ) h1 h2 = bernoulliPMF (1 : ℝ) zero_le_one le_rfl :=
          fun _ _ => rfl
        simp_rw [hb1, PMF.bind_const]
      · simp only [hm, ↓reduceIte]
        have hss_eq : ∀ (rBits ssBits kBits : BitVec 1)
            (hDiv : BitVec 1 × BitVec 1 → BitVec 1)
            (hFb : BitVec 1 × BitVec 1 → BitVec 1)
            (hKdf : LiveKdfTbl r0Types 1)
            (hCt : r0Types.Ct → BitVec 1),
            ((uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
              bernoulliPMF (if hSs (0#1, hCt (HonestSample.challengeCt r0M1Config
                ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩)) = ssBits
                then (1 : ℝ) else 1 / 2)
                (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
            ((uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
              bernoulliPMF (if hSs (0#1, 0#1) = ssBits then (1 : ℝ) else 1 / 2)
                (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) :=
          fun rBits ssBits kBits hDiv hFb hKdf hCt => by
            let cth := hCt (HonestSample.challengeCt r0M1Config
              ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, fun _ => 0#1, hFb, hKdf⟩)
            ext bv
            rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
            let e : (BitVec 1 × BitVec 1 → BitVec 1) ≃ (BitVec 1 × BitVec 1 → BitVec 1) :=
              Equiv.arrowCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.swap cth 0#1)) (Equiv.refl _)
            refine Fintype.sum_equiv e _ _ fun hSs => ?_
            have hct_ind : HonestSample.challengeCt r0M1Config
                ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩ =
                HonestSample.challengeCt r0M1Config
                ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, fun _ => 0#1, hFb, hKdf⟩ := rfl
            rw [hct_ind]
            have happ : e hSs (0#1, cth) = hSs (0#1, 0#1) := by
              change hSs ((Equiv.refl _) 0#1, (Equiv.swap cth 0#1).symm cth) = hSs (0#1, 0#1)
              simp
            have hunif : (uniform (BitVec 1 × BitVec 1 → BitVec 1)) (e hSs) =
                (uniform (BitVec 1 × BitVec 1 → BitVec 1)) hSs := by
              simp only [uniform_apply]
            change (uniform (BitVec 1 × BitVec 1 → BitVec 1)) hSs *
                bernoulliPMF (if hSs (0#1, cth) = ssBits then (1 : ℝ) else 1 / 2) _ _ bv =
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)) (e hSs) *
                bernoulliPMF (if e hSs (0#1, 0#1) = ssBits then (1 : ℝ) else 1 / 2) _ _ bv
            have happ' : e hSs (0#1, 0#1) = hSs (0#1, cth) := by
              change hSs ((Equiv.refl _) 0#1, (Equiv.swap cth 0#1).symm 0#1) = hSs (0#1, cth)
              simp
            rw [hunif, happ']
        calc ((uniform (BitVec 1)).bind fun rBits =>
              (uniform (BitVec 1)).bind fun ssBits =>
              (uniform (BitVec 1)).bind fun kBits =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hDiv =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hFb =>
              (uniform (LiveKdfTbl r0Types 1)).bind fun hKdf =>
              (uniform (r0Types.Ct → BitVec 1)).bind fun hCt =>
              (uniform (r0Types.Pk → BitVec 1)).bind fun _ =>
              (uniform (LiveFoTbl r0Types 1)).bind fun _ =>
                bernoulliPMF (if hSs (0#1, hCt (HonestSample.challengeCt r0M1Config
                  ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩)) = ssBits
                  then (1 : ℝ) else 1 / 2)
                  (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            = (uniform (BitVec 1)).bind fun rBits =>
              (uniform (BitVec 1)).bind fun ssBits =>
              (uniform (BitVec 1)).bind fun kBits =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hDiv =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hFb =>
              (uniform (LiveKdfTbl r0Types 1)).bind fun hKdf =>
              (uniform (r0Types.Ct → BitVec 1)).bind fun hCt =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
                bernoulliPMF (if hSs (0#1, hCt (HonestSample.challengeCt r0M1Config
                  ⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩)) = ssBits
                  then (1 : ℝ) else 1 / 2)
                  (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := by
              simp only [PMF.bind_const]
              refine congrArg _ (funext fun rBits => congrArg _ (funext fun ssBits =>
                congrArg _ (funext fun kBits => congrArg _ (funext fun hDiv => ?_))))
              rw [PMF.bind_comm]
              refine congrArg _ (funext fun hFb => ?_)
              rw [PMF.bind_comm]
              refine congrArg _ (funext fun hKdf => PMF.bind_comm _ _ _)
          _ = (uniform (BitVec 1)).bind fun ssBits =>
              (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun hSs =>
                bernoulliPMF (if hSs (0#1, 0#1) = ssBits then (1 : ℝ) else 1 / 2)
                  (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := by
              simp_rw [hss_eq, PMF.bind_const]
          _ = _ := PMF.bind_comm _ _ _
    have hstep_s := congrArg (r0M1Config.secretDist.bind ·) (funext fun s =>
      (congrArg ((uniform (BitVec 1 → BitVec 1)).bind ·) (funext fun rhoOf =>
        hinner_eq s rhoOf)).trans (PMF.bind_const _ _))
    exact congrArg (fun p : PMF Bool => (p true).toReal) (by
      have hL : (r0M1Config.secretDist.bind fun a =>
          (uniform (BitVec 1 → BitVec 1)).bind fun a_1 =>
          (uniform (BitVec 1)).bind fun a_2 =>
          (uniform (BitVec 1)).bind fun a_3 =>
          (uniform (BitVec 1)).bind fun a_4 =>
          (uniform (BitVec 1)).bind fun a_5 =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun a_6 =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun a_7 =>
          (uniform (BitVec 1 × BitVec 1 → BitVec 1)).bind fun a_8 =>
          (uniform (LiveKdfTbl r0Types 1)).bind fun a_9 =>
          (uniform (r0Types.Ct → BitVec 1)).bind fun a_10 =>
          (uniform (r0Types.Pk → BitVec 1)).bind fun a_11 =>
          (uniform (LiveFoTbl r0Types 1)).bind fun a_12 =>
            bernoulliPMF (if a_2 = 0#1 then (1 : ℝ)
              else if a_7 (0#1, a_10 (HonestSample.challengeCt r0M1Config
                ⟨a, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9⟩)) = a_4 then 1 else 1 / 2)
              (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) = _ :=
        hstep_s.trans (PMF.bind_const _ _)
      exact hL)
  rw [havg_s]
  have hinner_ss : ∀ hSs : r0Types.Msg × r0Types.CtHash → BitVec 1,
      (((uniform (BitVec 1)).bind fun ssStar =>
        bernoulliPMF (if hSs (0#1, 0#1) = ssStar then (1 : ℝ) else 1 / 2)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal = 3 / 4 :=
    fun hSs => by
      rw [pmfBind_bernoulli_true_toReal _ _ (fun _ => by split_ifs <;> norm_num)]
      have hcard : Fintype.card (BitVec 1) = 2 := by decide
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, hcard]
      have hsum : (∑ ssStar : BitVec 1,
          if hSs (0#1, 0#1) = ssStar then (1 : ℝ) else 1 / 2) = 3 / 2 := by
        have hrew : ∀ ssStar : BitVec 1,
            (if hSs (0#1, 0#1) = ssStar then (1 : ℝ) else 1 / 2) =
            1 / 2 + (1 / 2 : ℝ) * (if ssStar = hSs (0#1, 0#1) then 1 else 0) := fun ssStar => by
          by_cases h : hSs (0#1, 0#1) = ssStar
          · rw [ite_eq_left h, ite_eq_left h.symm]; norm_num
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; norm_num
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ]
        norm_num [hcard]
      rw [hsum]; norm_num
  have houter : (((uniform (BitVec 1)).bind fun mStar =>
      (uniform (r0Types.Msg × r0Types.CtHash → BitVec 1)).bind fun hSs =>
        (uniform (BitVec 1)).bind fun ssStar =>
          bernoulliPMF (if mStar = 0#1 then (1 : ℝ)
            else if hSs (0#1, 0#1) = ssStar then 1 else 1 / 2)
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal = 7 / 8 := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
    have hcard : Fintype.card (BitVec 1) = 2 := by decide
    have hterm : ∀ mStar : BitVec 1,
        ((uniform (BitVec 1)) mStar *
          ((uniform (r0Types.Msg × r0Types.CtHash → BitVec 1)).bind fun hSs =>
            (uniform (BitVec 1)).bind fun ssStar =>
              bernoulliPMF (if mStar = 0#1 then (1 : ℝ)
                else if hSs (0#1, 0#1) = ssStar then 1 else 1 / 2)
                (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
        (1 / 2 : ℝ) * (if mStar = 0#1 then 1 else 3 / 4) := fun mStar => by
      rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
      have hhalf : ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 := by norm_num
      rw [hhalf]
      refine congrArg ((1 / 2 : ℝ) * ·) ?_
      by_cases hm : mStar = 0#1
      · simp only [hm, ↓reduceIte]
        have hb1 : ∀ (h1 : (0 : ℝ) ≤ 1) (h2 : (1 : ℝ) ≤ 1),
            bernoulliPMF (1 : ℝ) h1 h2 = bernoulliPMF (1 : ℝ) zero_le_one le_rfl :=
          fun _ _ => rfl
        simp_rw [hb1, PMF.bind_const]
        change (ENNReal.ofReal 1).toReal = 1
        simp
      · simp only [hm, ↓reduceIte]
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
        simp_rw [ENNReal.toReal_mul, hinner_ss, uniform_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hpos : (0 : ℝ) < Fintype.card (BitVec 1 × BitVec 1 → BitVec 1) :=
          Nat.cast_pos.mpr Fintype.card_pos
        exact inv_mul_cancel_left₀ hpos.ne' (3 / 4)
    simp_rw [hterm]
    rw [show (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} by decide,
      Finset.sum_pair (by decide : (0#1 : BitVec 1) ≠ 1#1)]
    norm_num
  exact houter

/-- `reducedProbNoUnpub r0M1Config r0SsKdfAdv false nonChalDecap = 3 / 4` for every `nonChalDecap`,
because `canonicalKdfAlg` leaves `ctx.hSs` unprogrammed and `qD = 0`. -/
theorem r0SsKdf_reducedProbNoUnpub_eq
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    reducedProbNoUnpub r0M1Config r0SsKdfAdv false nonChalDecap = 3 / 4 := by
  let _ : Fintype r0Types.SharedSecret := r0Types.fintypeSharedSecret
  let _ : Nonempty r0Types.SharedSecret := r0Types.nonemptySharedSecret
  let F (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
      (_ : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    let ssX := smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))
    if ssX = smp.ssStarBits then 1
    else if smp.hKdf (0#1, 0#1, ssX) = smp.kStarBits then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  have hred : reducedProbNoUnpub r0M1Config r0SsKdfAdv false nonChalDecap =
      honestFullAvg r0M1Config F := by
    rw [honestFullAvg_eq_bind_bernoulli r0M1Config F hF (honestCtxNoSsDist r0M1Config)
      (fun ctx => (uniform r0Types.SharedSecret).map fun ss =>
        (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoSs_bind r0M1Config)]
    unfold reducedProbNoUnpub
    refine tsum_congr fun ctx => congrArg ((honestCtxNoSsDist r0M1Config ctx).toReal * ·) ?_
    rw [show (uniform r0Types.SharedSecret).map (fun ss =>
            (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)) =
          (uniform r0Types.SharedSecret).bind fun ss =>
            PMF.pure (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss),
              ctx.hCt, ctx.hPk, ctx.hFO) from rfl,
      PMF.bind_bind]
    simp_rw [PMF.pure_bind]
    rw [pmfBind_bernoulli_true_toReal _ _ (fun ss =>
      hF (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    refine congrArg (· / _) (Finset.sum_congr rfl fun ss _ => ?_)
    have hnc : pkHashNoColl r0M1Config (ctx.withSs 0#1) ctx.hPk := fun i j _ => Subsingleton.elim i j
    unfold canonicalKdfProj canonicalKdfAlg
    rw [ite_eq_left hnc]
    refine (measProb_projectToSingleOracle_eq_interactiveProb
      (r0SsKdfAdv.toInteractiveQAlg (honestView r0M1Config (ctx.withSs 0#1) false)) .H_KDF
      (dropOracle (mkLiveTables ctx.hDiv ctx.hCt ctx.hSs ctx.hFb ctx.hPk
        ((ctx.withSs 0#1).programHFO r0M1Config ctx.hPk ctx.hFO) ctx.hKdf) .H_KDF)
      (fun _ => canonicalKdfDecap r0M1Config false nonChalDecap ctx)
      ((ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss)).programHKdf r0M1Config)).trans ?_
    rw [r0SsKdfAdv_interactiveProb_eq]
    simp only [F, honestView, HonestSample.challengeQuery, HonestSample.challengeAeadCt,
      mergeTables_self, mergeTables_ne, dropOracle, mkLiveTables, HonestCtxNoSs.withSs,
      HonestSample.programHKdf, HonestSample.challengeKdfKey, HonestSample.kStar,
      HonestSample.ssStar, r0M1Config, r0Config, r0Alg, HonestQromConfig.challengePt,
      Equiv.refl_symm, Equiv.refl_apply, ne_eq, reduceCtorEq, not_false_eq_true, BitVec.xor_zero]
    by_cases hs : ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config)) = ss
    · have hkdf := programAt_self (0#1, 0#1, ss) ctx.kStarBits ctx.hKdf
      have hlhs : (if (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss)).programHKdf
          r0M1Config (0#1, 0#1, ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))) =
          ctx.kStarBits ^^^ 0#1 then (1 : ℝ) else 0) = 1 := by
        rw [BitVec.xor_zero]
        unfold HonestSample.programHKdf HonestSample.challengeKdfKey
        change (if programAt (0#1, 0#1, ss) ctx.kStarBits ctx.hKdf
            (0#1, 0#1, ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))) =
            ctx.kStarBits then (1 : ℝ) else 0) = 1
        rw [hs, hkdf, ite_eq_left rfl]
      exact hlhs.trans (ite_eq_left hs).symm
    · have hne2 : (0#1, 0#1, ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))) ≠
          (0#1, 0#1, ss) := fun h => hs (congrArg (fun p => p.2.2) h)
      have hkdf := programAt_ne hne2 ctx.kStarBits ctx.hKdf
      have hlhs : (if (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss)).programHKdf
          r0M1Config (0#1, 0#1, ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))) =
          ctx.kStarBits ^^^ 0#1 then (1 : ℝ) else 0) =
          if ctx.hKdf (0#1, 0#1, ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))) =
          ctx.kStarBits then 1 else 0 := by
        rw [BitVec.xor_zero]
        unfold HonestSample.programHKdf HonestSample.challengeKdfKey
        change (if programAt (0#1, 0#1, ss) ctx.kStarBits ctx.hKdf
            (0#1, 0#1, ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))) =
            ctx.kStarBits then (1 : ℝ) else 0) = _
        rw [hkdf]
      exact hlhs.trans (ite_eq_right hs).symm
  rw [hred]
  let G (smp : HonestSample r0Types 1) (hCt : r0Types.Ct → BitVec 1)
      (_ : r0Types.Pk → BitVec 1) (_ : LiveFoTbl r0Types 1) : ℝ :=
    let ssX := smp.hSs (0#1, hCt (smp.challengeCt r0M1Config))
    if ssX = smp.ssStarBits then 1 else 1 / 2
  have hG : ∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [G]; split_ifs <;> norm_num
  have hstep1 : honestFullAvg r0M1Config F = honestFullAvg r0M1Config G := by
    rw [honestFullAvg_eq_bind_bernoulli r0M1Config F hF (honestCtxNoKdfDist r0M1Config)
      (fun ctx => (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
        (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoKdf_bind r0M1Config)]
    rw [honestFullAvg_eq_bind_bernoulli r0M1Config G hG (honestCtxNoKdfDist r0M1Config)
      (fun ctx => (uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
        (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
          ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO))
      (honestFullDist_eq_ctxNoKdf_bind r0M1Config)]
    refine tsum_congr fun ctx => congrArg ((honestCtxNoKdfDist r0M1Config ctx).toReal * ·) ?_
    have hmap_avg : ∀ (H : HonestSample r0Types 1 → (r0Types.Ct → BitVec 1) →
        (r0Types.Pk → BitVec 1) → LiveFoTbl r0Types 1 → ℝ)
        (hH : ∀ smp hCt hPk hFO, 0 ≤ H smp hCt hPk hFO ∧ H smp hCt hPk hFO ≤ 1),
        ((((uniform (LiveKdfTbl r0Types 1)).map fun hKdf =>
          (⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩, ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (H p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hH p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hH p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
        (∑ hKdf : LiveKdfTbl r0Types 1,
          H ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO) /
          (Fintype.card (LiveKdfTbl r0Types 1) : ℝ) := fun H hH => by
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      rw [pmfBind_bernoulli_true_toReal _ _ (fun hKdf => hH _ _ _ _)]
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
    rw [hmap_avg F hF, hmap_avg G hG]
    dsimp only [F, G]
    have hpos : (0 : ℝ) < Fintype.card (LiveKdfTbl r0Types 1) := Nat.cast_pos.mpr Fintype.card_pos
    let cth0 := ctx.hCt (HonestSample.challengeCt r0M1Config
      ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
        ctx.hDiv, ctx.hSs, ctx.hFb, fun _ => 0#1⟩)
    let ssX0 := ctx.hSs (0#1, cth0)
    by_cases hs : ssX0 = ctx.ssStarBits
    · have hl : ∀ hKdf : LiveKdfTbl r0Types 1,
          F ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 1 :=
        fun _ => by dsimp only [F]; exact ite_eq_left hs
      have hr : ∀ hKdf : LiveKdfTbl r0Types 1,
          G ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 1 :=
        fun _ => by dsimp only [G]; exact ite_eq_left hs
      rw [Finset.sum_congr rfl fun hKdf _ => hl hKdf,
        Finset.sum_congr rfl fun hKdf _ => hr hKdf]
    · have hl : ∀ hKdf : LiveKdfTbl r0Types 1,
          F ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO =
          if hKdf (0#1, 0#1, ssX0) = ctx.kStarBits then 1 else 0 :=
        fun _ => by dsimp only [F]; exact ite_eq_right hs
      have hr : ∀ hKdf : LiveKdfTbl r0Types 1,
          G ⟨ctx.secretVec, ctx.rhoOf, ctx.mStar, ctx.rStarBits, ctx.ssStarBits, ctx.kStarBits,
            ctx.hDiv, ctx.hSs, ctx.hFb, hKdf⟩ ctx.hCt ctx.hPk ctx.hFO = 1 / 2 :=
        fun _ => by dsimp only [G]; exact ite_eq_right hs
      rw [Finset.sum_congr rfl fun hKdf _ => hl hKdf,
        Finset.sum_congr rfl fun hKdf _ => hr hKdf, avg_table_eval_eq_half,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']
  rw [hstep1, honestFullAvg_eq_bind_bernoulli r0M1Config G hG (honestCtxNoSsDist r0M1Config)
    (fun ctx => (uniform r0Types.SharedSecret).map fun ss =>
      (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO))
    (honestFullDist_eq_ctxNoSs_bind r0M1Config)]
  have hinner : ∀ ctx : HonestCtxNoSs r0Types 1,
      ((((uniform r0Types.SharedSecret).map fun ss =>
        (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss), ctx.hCt, ctx.hPk, ctx.hFO)).bind
        fun p => bernoulliPMF (G p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hG p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hG p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
      3 / 4 := fun ctx => by
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    rw [pmfBind_bernoulli_true_toReal _ _ (fun ss =>
      hG (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO)]
    have hcard : Fintype.card r0Types.SharedSecret = 2 := by decide
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, hcard]
    let t := ctx.hSs (0#1, ctx.hCt ((ctx.withSs 0#1).challengeCt r0M1Config))
    have hrew : ∀ ss : r0Types.SharedSecret,
        G (ctx.withSs (r0M1Config.codec.toSharedSecretEquiv.symm ss)) ctx.hCt ctx.hPk ctx.hFO =
        1 / 2 + (1 / 2 : ℝ) * (if ss = t then 1 else 0) := fun ss => by
      change (if t = ss then (1 : ℝ) else 1 / 2) =
        1 / 2 + (1 / 2 : ℝ) * (if ss = t then 1 else 0)
      by_cases h : t = ss
      · rw [ite_eq_left h, ite_eq_left h.symm]; norm_num
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; norm_num
    rw [Finset.sum_congr rfl fun ss _ => hrew ss]
    rw [show (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} by decide,
      Finset.sum_pair (by decide : (0#1 : BitVec 1) ≠ 1#1)]
    have htv : ∀ x : BitVec 1, x = 0#1 ∨ x = 1#1 := by decide
    have h10 : (1#1 : BitVec 1) ≠ 0#1 := by decide
    rcases htv t with ht | ht <;> rw [ht] <;> simp [h10, h10.symm] <;> norm_num
  simp_rw [hinner, tsum_mul_right]
  rw [← ENNReal.tsum_toReal_eq fun ctx =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ ctx),
    PMF.tsum_coe, ENNReal.toReal_one, one_mul]

/-- **Unsatisfiability of `hUnpub` for `qRO .H_ss = 1` (even at `qD = 0`).** On `r0M1Config` /
`r0SsKdfAdv`, `unpubDivError` vanishes while `|probHonestGame1NoColl - reducedProbNoUnpub|` equals
`1 / 8` for every `nonChalDecap`. -/
theorem reducedProbNoUnpub_q0_qss1_hUnpub_false
    (nonChalDecap : HonestCtxNoKSsKdf r0Types 1 → DecapQuery r0Types → U12Outcome r0Types.Note) :
    ¬ (|probHonestGame1NoColl r0M1Config r0SsKdfAdv false -
          reducedProbNoUnpub r0M1Config r0SsKdfAdv false nonChalDecap| ≤
        unpubDivError 1 (r0SsKdfAdv.qRO .H_div) (r0SsKdfAdv.qRO .H_pk) 0 (2 ^ 1) (2 ^ 1) 1) := by
  rw [r0SsKdf_probHonestGame1NoColl_eq, r0SsKdf_reducedProbNoUnpub_eq,
    r0SsKdfAdv_qRO_div, r0SsKdfAdv_qRO_pk]
  unfold unpubDivError
  norm_num

/-- **`ReducedLiveHop12Witness` is empty on `r0M1Config` / `r0SsKdfAdv` (`qD = 0, q_ss = 1`,
`b = false`, `γ = 1`).** Refutes universal discharge of `hUnpub` across all `nonChalDecap` and
auxiliary types on this specific instance (does not claim every `qRO .H_ss ≥ 1` adversary is
empty; e.g., zeroing the output projector yields gap `0`). -/
theorem reducedLiveHop12_q0_qss1_isEmpty
    {X_ext Z_ext α_ext State_ffp : Type}
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp] (msgEnum : List r0Types.Msg) :
    IsEmpty (ReducedLiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (γ := 1) r0M1Config r0SsKdfAdv msgEnum false) :=
  ⟨fun R => reducedProbNoUnpub_q0_qss1_hUnpub_false R.nonChalDecap R.hUnpub⟩

end Q1AndHUnpubAnalysis

/-! ## Spec-fidelity bridges for the external assumptions ledger -/

section SpecBridges

/-- **64-byte `DOMSEP_FO` split preserves uniformity.** Projecting a uniform pair
`(kopisSharedSecret, pkeRand)` onto its second half `FoOutput.pkeRand` yields `uniform PkeRand`
exactly (modeling `TurboSHAKE256` itself as a random oracle remains an external assumption). -/
theorem uniform_foOutput_pkeRand_eq {FoHead PkeRand : Type}
    [Fintype FoHead] [Nonempty FoHead] [Fintype PkeRand] [Nonempty PkeRand] :
    (uniform (FoHead × PkeRand)).map (fun p => (FoOutput.mk p.1 p.2).pkeRand) =
      uniform PkeRand := by
  classical
  rw [← uniform_prod_eq, PMF.map_bind]
  ext r
  rw [PMF.bind_apply]
  have hinner : ∀ a : FoHead,
      (((uniform PkeRand).map (Prod.mk a)).map (fun p => (FoOutput.mk p.1 p.2).pkeRand)) r =
        (uniform PkeRand) r := fun a => by
    rw [PMF.map_comp]
    change ((uniform PkeRand).map id) r = (uniform PkeRand) r
    rw [PMF.map_id]
  simp_rw [hinner, ENNReal.tsum_mul_right, (uniform FoHead).tsum_coe, one_mul]

/-- Table-level `DOMSEP_FO` split: discarding `kopisSharedSecret` pointwise from a uniform table
`D → FoHead × PkeRand` yields an exact uniform table `D → PkeRand`. -/
theorem uniform_foTable_pkeRand_eq {D FoHead PkeRand : Type}
    [Fintype D] [DecidableEq D]
    [Fintype FoHead] [Nonempty FoHead] [Fintype PkeRand] [Nonempty PkeRand] :
    (uniform (D → FoHead × PkeRand)).map (fun H x => (FoOutput.mk (H x).1 (H x).2).pkeRand) =
      uniform (D → PkeRand) := by
  classical
  have hreg : IsRegularMap (fun (H : D → FoHead × PkeRand) (x : D) => (H x).2)
      (Fintype.card (D → FoHead)) := by
    refine ⟨Fintype.card_pos, fun f => ?_⟩
    have heq : {H : D → FoHead × PkeRand // (fun x => (H x).2) = f} ≃ (D → FoHead) :=
      { toFun := fun H x => (H.1 x).1
        invFun := fun g => ⟨fun x => (g x, f x), rfl⟩
        left_inv := fun ⟨H, hH⟩ => Subtype.ext (funext fun x => Prod.ext rfl (congrFun hH x).symm)
        right_inv := fun _ => rfl }
    have hcard := Fintype.card_congr heq
    rw [Fintype.card_subtype] at hcard
    exact hcard
  ext f
  rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ H : D → FoHead × PkeRand,
        if f = (fun x => (H x).2) then (uniform (D → FoHead × PkeRand)) H else 0) =
      (Fintype.card (D → FoHead) : ℝ≥0∞) * (Fintype.card (D → FoHead × PkeRand) : ℝ≥0∞)⁻¹ := by
    simp_rw [uniform_apply]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun H : D → FoHead × PkeRand => f = fun x => (H x).2) =
        Finset.univ.filter fun H : D → FoHead × PkeRand => (fun x => (H x).2) = f := by
      ext H; simp [eq_comm]
    rw [hfilt, Finset.sum_const, hreg.2 f, nsmul_eq_mul]
  have hcard : (Fintype.card (D → FoHead × PkeRand) : ℝ≥0∞) =
      (Fintype.card (D → FoHead) : ℝ≥0∞) * (Fintype.card (D → PkeRand) : ℝ≥0∞) := by
    exact_mod_cast hreg.card_eq_mul
  have hne0 : (Fintype.card (D → FoHead) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnetop : (Fintype.card (D → FoHead) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (∑ H : D → FoHead × PkeRand,
          @ite ℝ≥0∞ (f = fun x => (FoOutput.mk (H x).1 (H x).2).pkeRand) (Classical.propDecidable _)
            ((uniform (D → FoHead × PkeRand)) H) 0)
      = ∑ H : D → FoHead × PkeRand,
          if f = (fun x => (H x).2) then (uniform (D → FoHead × PkeRand)) H else 0 :=
          Finset.sum_congr rfl fun H _ => by
            by_cases e : f = fun x => (H x).2
            · rw [ite_eq_left e, ite_eq_left e]
            · rw [ite_eq_right e, ite_eq_right e]
    _ = (Fintype.card (D → FoHead) : ℝ≥0∞) * (Fintype.card (D → FoHead × PkeRand) : ℝ≥0∞)⁻¹ := hsum
    _ = (uniform (D → PkeRand)) f := by
          rw [hcard, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop), ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 hnetop, one_mul, uniform_apply]

/-- Kopis-768 and Kopis-1024 wire public-key serialization is bijective (every 992-byte or
1312-byte string decodes canonically; Zcash note-layer `pk_d` validation and `checkNote` remain
external). -/
theorem kopis_serializePk_bijective :
    Function.Bijective serializePk768 ∧ Function.Bijective serializePk1024 :=
  ⟨kopis768_every_992_byte_pk_valid.1, kopis1024_every_1312_byte_pk_valid.1⟩

end SpecBridges

end Xiphos.QROM
