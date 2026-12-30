module

public import Xiphos.Review.Assumptions
public import Xiphos.Review.Confidentiality

@[expose] public section

/-!
# Classical confidentiality under restricted sampler tests

For a million labelled keys, a point mass of 2⁻²⁴² enters the classical bound. Here the
sampler comparisons apply to specified outputs, and we pay separately for matrices that
miss the collision threshold. The failure exponent remains a hypothesis.

## Reading the premises

The first group fixes byte widths. The second fixes the secret laws, encryption and
encodings. The vector test only ranges over generated admissible matrices. The embedding
test has no matrix restriction. Both comparisons are uniform over target vectors c.
-/

namespace Xiphos.TrustedDefs

open Xiphos.Kopis Xiphos.Kopis.SpreadBridge Xiphos.Oracle Xiphos.Security Xiphos.Spec
open Xiphos.Review
open scoped ENNReal

/-- **Kopis-768 at 242 bits of spread.** The gap pays the one-key cost ε₁ and the
whole-list cost εM with different query multipliers. Both include matrix expansion. -/
theorem kopis768_unified_rom_spread_discharged_242
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod P768.q) P768.n P768.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes P768.pkSize)
    (hCtT : T.Ct = Bytes P768.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s = cbdSecretPMF P768 (cast hSecVec s))
    (hEncDist : ucfg.cfg.pke.encSecretDist = cbdSecretPMF P768)
    (hEncU : ∀ A s', ucfg.cfg.pke.encU A s' = compressToR10 P768 (matVecMul A s'))
    (hEncMask : ∀ b s', ucfg.cfg.pke.encMask b s' =
      compressToRT P768 (vecDot b (vecMap (castQP P768) s')))
    (hMaskMsg : ∀ mask (m : T.Msg),
      ucfg.cfg.pke.maskMsg mask m =
        kopisMaskMsg P768 mask (kopis768Codec.deserializeMsg (cast hMsgT m)))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk P768 kopis768Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P768 kopis768Codec ct))
    (hPkSeed_encodePk : ∀ (rho : T.Seed) b,
      ucfg.cfg.alg.pkSeed (ucfg.cfg.encodePk rho b) = rho)
    (hEnc_ct : ∀ r pk m,
      (kopis768Codec.deserializeCt (cast hCtT (ucfg.cfg.alg.pkeEncrypt r pk m))).vecBPrime =
        compressToR10 P768
          (matVecMul (ucfg.cfg.genMat (ucfg.cfg.alg.pkSeed pk)) (ucfg.cfg.genSecret r)))
    (hSamVec : ∀ (rho : T.Seed),
      admissible P768 ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ (ucfg.cfg.genMat rho) →
      ∀ c, sampleGap ucfg.cfg.genSecret (cbdSecretPMF P768)
        (vectorTest P768 (ucfg.cfg.genMat rho) c) ≤ ((2 ^ 243 : ℕ) : ℝ≥0∞)⁻¹)
    (hSamEmb : ∀ c,
      sampleGap ucfg.cfg.genSecret (cbdSecretPMF P768)
        (embeddingTest P768 c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    {dfrExp : ℕ} {ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg (fun s => cbdSecretPMF P768 (cast hSecVec s)) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hAead : ∀ c : T.AeadCt,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let τ : ℝ≥0∞ := ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
    let ε₁ := ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ +
      matrixGap 1 ucfg.cfg.genMat (badOne P768 τ)
    let εM := ((2 ^ 903 : ℕ) : ℝ≥0∞)⁻¹ +
      matrixGap (10 ^ 6) ucfg.cfg.genMat (badAny P768 (10 ^ 6) τ)
    ROM.gap ucfg A ≤
      ROM.bound ucfg A qH qD dfrExp ((2 ^ 242 : ℕ) : ℝ≥0∞)⁻¹ ε_aead +
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εM +
      ((102 * 10 ^ 6 + 4 * qH + 4 * qD : ℕ) : ℝ≥0∞) * ε₁ :=
  SpreadBridge.kopis768_unified_rom_spread_discharged_242 T hSecVec hSeedT hMsgT hDivT hPkT hCtT
    hSST hPkhT hCthT hFoT ucfg hKeyDist hEncDist hEncU hEncMask hMaskMsg hEncPk hEncCt
    hPkSeed_encodePk hEnc_ct hSamVec hSamEmb hDFR hAead A hqRO hqD

example : @Xiphos.TrustedDefs.kopis768_unified_rom_spread_discharged_242 =
    @SpreadBridge.kopis768_unified_rom_spread_discharged_242 := rfl

/-- **Kopis-1024 at 242 bits of spread.** The gap pays the one-key cost ε₁ and the
whole-list cost εM with different query multipliers. Both include matrix expansion. -/
theorem kopis1024_unified_rom_spread_discharged_242
    (T : XiphosTypes)
    (hSecVec : T.SecretVec = VecR (ZMod P1024.q) P1024.n P1024.ℓ)
    (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
    (hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes P1024.pkSize)
    (hCtT : T.Ct = Bytes P1024.ctSize)
    (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
    (hCthT : T.CtHash = Bytes 32) (hFoT : T.FoRand = Bytes 32)
    (ucfg : UnifiedConfig T
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6))
    (hKeyDist : ∀ s : T.SecretVec,
      ucfg.cfg.pke.keyCfg.secretDist s = cbdSecretPMF P1024 (cast hSecVec s))
    (hEncDist : ucfg.cfg.pke.encSecretDist = cbdSecretPMF P1024)
    (hEncU : ∀ A s', ucfg.cfg.pke.encU A s' = compressToR10 P1024 (matVecMul A s'))
    (hEncMask : ∀ b s', ucfg.cfg.pke.encMask b s' =
      compressToRT P1024 (vecDot b (vecMap (castQP P1024) s')))
    (hMaskMsg : ∀ mask (m : T.Msg),
      ucfg.cfg.pke.maskMsg mask m =
        kopisMaskMsg P1024 mask (kopis1024Codec.deserializeMsg (cast hMsgT m)))
    (hEncPk : ∀ (rho : T.Seed) b,
      ucfg.cfg.encodePk rho b =
        cast hPkT.symm (kopisEncodePk P1024 kopis1024Codec (cast hSeedT rho) b))
    (hEncCt : ∀ ct,
      ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P1024 kopis1024Codec ct))
    (hPkSeed_encodePk : ∀ (rho : T.Seed) b,
      ucfg.cfg.alg.pkSeed (ucfg.cfg.encodePk rho b) = rho)
    (hEnc_ct : ∀ r pk m,
      (kopis1024Codec.deserializeCt (cast hCtT (ucfg.cfg.alg.pkeEncrypt r pk m))).vecBPrime =
        compressToR10 P1024
          (matVecMul (ucfg.cfg.genMat (ucfg.cfg.alg.pkSeed pk)) (ucfg.cfg.genSecret r)))
    (hSamVec : ∀ (rho : T.Seed),
      admissible P1024 ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ (ucfg.cfg.genMat rho) →
      ∀ c, sampleGap ucfg.cfg.genSecret (cbdSecretPMF P1024)
        (vectorTest P1024 (ucfg.cfg.genMat rho) c) ≤ ((2 ^ 243 : ℕ) : ℝ≥0∞)⁻¹)
    (hSamEmb : ∀ c,
      sampleGap ucfg.cfg.genSecret (cbdSecretPMF P1024)
        (embeddingTest P1024 c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹)
    {dfrExp : ℕ} {ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg (fun s => cbdSecretPMF P1024 (cast hSecVec s)) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hAead : ∀ c : T.AeadCt,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let τ : ℝ≥0∞ := ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
    let ε₁ := ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ +
      matrixGap 1 ucfg.cfg.genMat (badOne P1024 τ)
    let εM := ((2 ^ 1185 : ℕ) : ℝ≥0∞)⁻¹ +
      matrixGap (10 ^ 6) ucfg.cfg.genMat (badAny P1024 (10 ^ 6) τ)
    ROM.gap ucfg A ≤
      ROM.bound ucfg A qH qD dfrExp ((2 ^ 242 : ℕ) : ℝ≥0∞)⁻¹ ε_aead +
      2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * εM +
      ((102 * 10 ^ 6 + 4 * qH + 4 * qD : ℕ) : ℝ≥0∞) * ε₁ :=
  SpreadBridge.kopis1024_unified_rom_spread_discharged_242 T hSecVec hSeedT hMsgT hDivT hPkT hCtT
    hSST hPkhT hCthT hFoT ucfg hKeyDist hEncDist hEncU hEncMask hMaskMsg hEncPk hEncCt
    hPkSeed_encodePk hEnc_ct hSamVec hSamEmb hDFR hAead A hqRO hqD

example : @Xiphos.TrustedDefs.kopis1024_unified_rom_spread_discharged_242 =
    @SpreadBridge.kopis1024_unified_rom_spread_discharged_242 := rfl

end Xiphos.TrustedDefs
