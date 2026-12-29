module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Xiphos.Kopis.DFRBridge
public import Xiphos.Kopis.SpreadBridge
public import Xiphos.QROM.ImplicitHqTight

@[expose] public section

/-!
# Composed Kopis-768 and Kopis-1024 Tight QROM Capstones

Composes `Xiphos.Kopis.SpreadBridge` (restricted to generated admissible matrices),
`Xiphos.Kopis.DFRBridge` (weakened `KopisCoeffTailBound` at `2⁻¹⁴⁴` / `2⁻¹⁷³`), and
`Xiphos.QROM.ImplicitHqTight` (`honest_implicit_hq_tight_ind_cca2_u12_prob_le`).

## Scope & honest assumptions

* Discharges `SeedAvgUnpubSpreadBound`, `PublishedKeySpreadBound`, `badPublishedKeyProb`,
  `PublishedKeyDfrBound` (`2⁻¹¹⁶` for Kopis-768, `2⁻¹⁴⁵` for Kopis-1024 at `M = 10⁶`), and
  `pkeChallengeDfr cfg` (`2⁻¹³⁶` / `2⁻¹⁶⁵` with no `M`-key union loss).
* Remains conditional on: (1) `hSam` restricted to generated admissible matrices
  `∀ rho, admissibleKopisMat P τ (br.genMat rho) → ∀ c, …` (parametric in `εSam`, with concrete
  `γ = 242, εSam ≤ 2⁻²⁴³` corollaries), (2) statistical (non-PPT) `genMatDistAdvantage` inside
  `εSpreadUnpub` and `εBadKey`, (3) per-key `KopisCoeffTailBound` at `m = 0` (`2⁻¹⁴⁴` / `2⁻¹⁷³`,
  one-sided marginal tail domination with zero additive XOF slack), (4) explicit `hfail`
  identifying `cfg.alg` decryption failure with algebraic Kopis failure, and (5) `hfresh`, OW,
  AEAD, `samplerDistAdvantage`, and MLWR computational terms.
-/

namespace Xiphos.QROM

open Xiphos Xiphos.Kopis Xiphos.Kopis.SpreadBridge Xiphos.Oracle Xiphos.Security
open scoped ENNReal

/-- `implicitHqTightPerBitBound` is monotone in `εSpreadUnpub`, `εSpread`, `εBadKey`, and `εDfr`
(and in an upper bound replacing `3 * pkeChallengeDfr cfg`). -/
private theorem implicitHqTightPerBitBound_add_chal_le
    {T : XiphosTypes} {M m qD : ℕ} {W Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    {εSpreadUnpub εSpread εBadKey εDfr εFresh εChal : ℝ}
    (hchal : pkeChallengeDfr cfg ≤ εChal) :
    implicitHqTightPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh ≤
      implicitHqTightPerBitBound cfg br A b εSpreadUnpub εSpread εBadKey εDfr εFresh +
        3 * (εChal - pkeChallengeDfr cfg) := by
  linarith

private theorem inv_two_pow_ne_top (k : ℕ) : (((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.two_pow_pos k).ne')

private theorem million_mul_inv_pow_le_real {a b : ℕ} (hab : 20 + b = a) :
    ((10 ^ 6 : ℕ) : ℝ) * ((2 ^ a : ℕ) : ℝ)⁻¹ ≤ ((2 ^ b : ℕ) : ℝ)⁻¹ := by
  have h10 : ((10 ^ 6 : ℕ) : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast (by norm_num : (10 ^ 6 : ℕ) ≤ 2 ^ 20)
  have h20ne : ((2 ^ 20 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ((10 ^ 6 : ℕ) : ℝ) * ((2 ^ a : ℕ) : ℝ)⁻¹
      ≤ ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ a : ℕ) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = ((2 ^ b : ℕ) : ℝ)⁻¹ := by
        rw [show (2 ^ a : ℕ) = 2 ^ 20 * 2 ^ b by rw [← Nat.pow_add, hab],
          Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ h20ne, one_mul]

/-- **Composed Kopis-768 tight QROM IND-CCA2 + U-12 capstone (`M = 10⁶`, `τ = 2⁻⁵¹²`).**
Combines `SpreadBridge` (restricted `hSam` on generated admissible matrices), `DFRBridge`
(`KopisCoeffTailBound` at `2⁻¹⁴⁴`), and `honest_implicit_hq_tight_ind_cca2_u12_prob_le`. Proves
`pkeChallengeDfr cfg ≤ 2⁻¹³⁶` alongside the two-bit tight bound using `εDfr = 2⁻¹¹⁶`,
`εSpread = 2⁻²⁵⁶ + εSam`, and `εBadKey = 2⁻⁹⁰³ + genMatDistAdvantage (10⁶)`. -/
theorem kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le
    {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Matrix := MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring xiphos768Params cfg br)
    (eSec : T.SecretVec → VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos768Params)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ (rho : T.Seed),
        admissibleKopisMat xiphos768Params ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ (br.genMat rho) →
        ∀ c,
          letI : Fintype T.FoRand := T.fintypeFoRand
          letI : Nonempty T.FoRand := T.nonemptyFoRand
          samplerDistAdvantage br.genSecret (cbdSecretPMF xiphos768Params)
            (kopisSpreadVecDist xiphos768Params (br.genMat rho) c) ≤ ENNReal.ofReal εSam)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params (eSec s)
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (br.genMat matSeed) (eSec s))
          (eMsg msg) (br.genSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisCoeffTailBound xiphos768Params
          (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
          (fun ω => br.genMat (ω.2.1 (cfg.diversifiers j)))
          (fun ω => eSec ω.1)
          (fun ω => br.genSecret ω.2.2)
          0 (2 ^ 144 : ℝ)⁻¹)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos768Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal
    pkeChallengeDfr cfg ≤ (2 ^ 136 : ℝ)⁻¹ ∧
      |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
        implicitHqTightPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey (2 ^ 116 : ℝ)⁻¹ εFresh +
        implicitHqTightPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey (2 ^ 116 : ℝ)⁻¹ εFresh +
        (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
          (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
  have hbad512 : (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤ ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [τ]; rw [show (2 * 256 : ℕ) = 512 from rfl]; exact kopis768_badMat_prob_le_tau512
  have hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk xiphos768Params τ cfg br)
      (((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) :=
    kopis_publishedKeySpreadBound_of_sampler xiphos768Params cfg br w (γ := 256) hεSam_nn hSam
  have hbad1 : (uniform (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos768Params τ A} ≤ ENNReal.ofReal (((2 ^ 923 : ℕ) : ℝ)⁻¹) := by
    refine hbad512.trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 923 : ℕ)),
      ENNReal.ofReal_natCast]
  have hunpub := kopis_seedAvgUnpubSpreadBound_of_published xiphos768Params τ cfg br
    (by positivity) hpub hbad1
  have hbadKey : badPublishedKeyProb cfg (qromAdmissiblePk xiphos768Params τ cfg br) ≤
      ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage (10 ^ 6) br.genMat
          (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal := by
    refine (kopis_badPublishedKeyProb_le xiphos768Params τ cfg br hbad512
      (inv_two_pow_ne_top 923)).trans ?_
    gcongr
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact million_mul_inv_pow_le_real (a := 923) (b := 903) rfl
  have hdfr := kopis768_publishedKeyDfrBound_of_tail_le cfg br.genMat br.genSecret eSec eMsg hfail hTail0
  have hchal := kopis768_pkeChallengeDfr_le_of_tail_le cfg br.genMat br.genSecret eSec eMsg hfail
    (hTail0 cfg.challengeIdx)
  exact ⟨hchal, honest_implicit_hq_tight_ind_cca2_u12_prob_le cfg br A hunpub hpub hbadKey hdfr hfresh⟩

/-- **Composed Kopis-1024 tight QROM IND-CCA2 + U-12 capstone (`M = 10⁶`, `τ = 2⁻⁵¹²`).**
Combines `SpreadBridge` (restricted `hSam` on generated admissible matrices), `DFRBridge`
(`KopisCoeffTailBound` at `2⁻¹⁷³`), and `honest_implicit_hq_tight_ind_cca2_u12_prob_le`. Proves
`pkeChallengeDfr cfg ≤ 2⁻¹⁶⁵` alongside the two-bit tight bound using `εDfr = 2⁻¹⁴⁵`,
`εSpread = 2⁻²⁵⁶ + εSam`, and `εBadKey = 2⁻¹¹⁸⁵ + genMatDistAdvantage (10⁶)`. -/
theorem kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le
    {T : XiphosTypes} {m qD : ℕ} {W Secret Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.SecretVec]
    [Fintype T.ClassicalSS] [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype W] [DecidableEq W]
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T (10 ^ 6) m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Matrix := MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (w : KopisQromWiring xiphos1024Params cfg br)
    (eSec : T.SecretVec → VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (eMsg : T.Msg ≃ Poly2 xiphos1024Params)
    (A : InteractiveXiphosQAdv T (10 ^ 6) m qD W)
    {εSam εFresh : ℝ} (hεSam_nn : 0 ≤ εSam)
    (hSam : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ (rho : T.Seed),
        admissibleKopisMat xiphos1024Params ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ (br.genMat rho) →
        ∀ c,
          letI : Fintype T.FoRand := T.fintypeFoRand
          letI : Nonempty T.FoRand := T.nonemptyFoRand
          samplerDistAdvantage br.genSecret (cbdSecretPMF xiphos1024Params)
            (kopisSpreadVecDist xiphos1024Params (br.genMat rho) c) ≤ ENNReal.ofReal εSam)
    (hfail : ∀ s matSeed msg r,
      cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params (eSec s)
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (br.genMat matSeed) (eSec s))
          (eMsg msg) (br.genSecret r)) ≠ eMsg msg)
    (hTail0 : letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
      ∀ j : Fin (10 ^ 6),
        KopisCoeffTailBound xiphos1024Params
          (prodPMF cfg.secretDist (prodPMF (uniform (T.Div → T.Seed)) (uniform T.FoRand)))
          (fun ω => br.genMat (ω.2.1 (cfg.diversifiers j)))
          (fun ω => eSec ω.1)
          (fun ω => br.genSecret ω.2.2)
          0 (2 ^ 173 : ℝ)⁻¹)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let _ : Fintype T.Seed := T.fintypeSeed
    let _ : Nonempty T.Seed := T.nonemptySeed
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos1024Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal
    pkeChallengeDfr cfg ≤ (2 ^ 165 : ℝ)⁻¹ ∧
      |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
        implicitHqTightPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey (2 ^ 145 : ℝ)⁻¹ εFresh +
        implicitHqTightPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey (2 ^ 145 : ℝ)⁻¹ εFresh +
        (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
          (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
  have hbad512 : (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤ ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ := by
    dsimp only [τ]; rw [show (2 * 256 : ℕ) = 512 from rfl]; exact kopis1024_badMat_prob_le_tau512
  have hpub : PublishedKeySpreadBound cfg (qromAdmissiblePk xiphos1024Params τ cfg br)
      (((2 ^ 256 : ℕ) : ℝ)⁻¹ + εSam) :=
    kopis_publishedKeySpreadBound_of_sampler xiphos1024Params cfg br w (γ := 256) hεSam_nn hSam
  have hbad1 : (uniform (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)).toOuterMeasure
      {A | ¬ admissibleKopisMat xiphos1024Params τ A} ≤ ENNReal.ofReal (((2 ^ 1205 : ℕ) : ℝ)⁻¹) := by
    refine hbad512.trans_eq ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 1205 : ℕ)),
      ENNReal.ofReal_natCast]
  have hunpub := kopis_seedAvgUnpubSpreadBound_of_published xiphos1024Params τ cfg br
    (by positivity) hpub hbad1
  have hbadKey : badPublishedKeyProb cfg (qromAdmissiblePk xiphos1024Params τ cfg br) ≤
      ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
        (genMatDistAdvantage (10 ^ 6) br.genMat
          (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal := by
    refine (kopis_badPublishedKeyProb_le xiphos1024Params τ cfg br hbad512
      (inv_two_pow_ne_top 1205)).trans ?_
    gcongr
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact million_mul_inv_pow_le_real (a := 1205) (b := 1185) rfl
  have hdfr := kopis1024_publishedKeyDfrBound_of_tail_le cfg br.genMat br.genSecret eSec eMsg hfail hTail0
  have hchal := kopis1024_pkeChallengeDfr_le_of_tail_le cfg br.genMat br.genSecret eSec eMsg hfail
    (hTail0 cfg.challengeIdx)
  exact ⟨hchal, honest_implicit_hq_tight_ind_cca2_u12_prob_le cfg br A hunpub hpub hbadKey hdfr hfresh⟩

end Xiphos.QROM
