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
   `M = 2, qD = 0, qRO = 0` adversary with `unpubDivError = 0` and active `pkHashNoColl` masking. Note that removing the
   `εTable13`/`εTable32` slack binders does **not** bound the underlying Game-1 ↔ Game-3 gap, that
   for `qD ≥ 1` or `qRO .H_ss ≥ 1` non-`unpubDivError` gaps remain in `hUnpub` (challenge DFR,
   `programHSs` vs `ctx.hSs`, and `nonChalDecap` omitting `ctx.hKdf`), and that `nonChalDecap`,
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
  Matches `pkHashNoColl`, `programHFO`, and `isDiffEpkForgery` when `qD = 0` and `A.qRO .H_ss = 0`
  (see `reducedLiveHop12_q0_witness_exists`). Because `LiveHop12Witness.hUnpubEq` fixes the bound
  to `unpubDivError`, non-`unpubDivError` gaps remain for `qD ≥ 1` or `A.qRO .H_ss ≥ 1` (challenge
  DFR, `programHSs` vs `ctx.hSs`, and `nonChalDecap` omitting `ctx.hKdf`). -/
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
