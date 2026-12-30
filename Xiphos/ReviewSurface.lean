module

public import Xiphos.Review.Spread
public import Xiphos.Review.Unlinkability
public import Xiphos.Review.Quantum

@[expose] public section

/-!
# Which security claim do you want to review?

Start with `docs/review.md`. The configuration in `ROM.configuration` and the records below
fix the challenge before the first query. Each theorem in this review retains its
`Xiphos.TrustedDefs` name. A proof applies the original result, and an equality checks that
the full types agree.

## Classical confidentiality

In `Review/Confidentiality.lean`, read `ROM.challenge`, `ROM.decap` and `ROM.game` for Gᵦ.
Compare `ROM.gap` with `ROM.bound`. The two parameter sets each have a variable and a fixed
failure target. `Review/Spread.lean` prices exceptions to the 242-bit spread estimate.

## Published-key unlinkability

In `Review/Unlinkability.lean`, compare `Unlink.romGame` and `Unlink.qromWin`.
The classical game uses a shared log. The quantum score excludes wins on equal master seeds.

## Conditional quantum confidentiality

In `Review/Quantum.lean`, read `Quantum.game0` and `Quantum.perBit`. The oracle schedule
precedes the public view. The two Kopis results assume failure equivalence, coefficient
tails, restricted sampling and a bound on fresh-key acceptance.

## Shared definitions

`Review/Primitives.lean` gives the two parameter records, seven hashes and advantage games.
`Review/Assumptions.lean` spells out the matrix tests and marginal noise premise.
-/

namespace Xiphos.Review

open Xiphos.Security Xiphos.QROM Xiphos.Kopis Xiphos.Kopis.SpreadBridge

variable {T : XiphosTypes} {M m : ℕ} {S U Matrix B X Y Z : Type}

/-! ## What the quantum experiment and reduction share -/

/-- All oracle outputs decode bijectively from m bits. Diversification and fallback
use the same seed codec. -/
def codecs (seed : BitVec m ≃ T.Seed) (ct : BitVec m ≃ T.CtHash)
    (ss : BitVec m ≃ T.SharedSecret) (pk : BitVec m ≃ T.PkHash)
    (coins : BitVec m ≃ T.FoRand) (key : BitVec m ≃ T.AeadKey) : HonestOracleCodec T m :=
  ⟨seed, ct, ss, pk, coins, key⟩

example (c : HonestOracleCodec T m) :
    codecs c.toSeedEquiv c.toCtHashEquiv c.toSharedSecretEquiv c.toPkHashEquiv
      c.toFoRandEquiv c.toAeadKeyEquiv = c := rfl

/-- C fixes the same challenge choices and gives the wallet secret an explicit law μ. -/
def quantum (alg : XiphosAlg T) (codec : HonestOracleCodec T m) (μ : PMF T.SecretVec)
    (d : Fin M → T.Div) (distinct : Function.Injective d) (j : Fin M)
    (ivk : T.ClassicalIvk) (epk : T.Epk) (pt₀ pt₁ : T.Plaintext) : HonestQromConfig T M m :=
  ⟨alg, codec, μ, d, distinct, j, ivk, epk, pt₀, pt₁⟩

variable (C : HonestQromConfig T M m)

example : quantum C.alg C.codec C.secretDist C.diversifiers C.diversifiers_injective
    C.challengeIdx C.ivkC C.epkStar C.pt0 C.pt1 = C := rfl

/-- The reduction must preserve the secret law, key derivation and encryption.
Decryption failure is a separate hypothesis in the two Kopis statements. -/
def bridge (pke : MKeyPkeScheme S U Matrix B X Y Z T.Msg) (G : T.Seed → Matrix)
    (F : T.FoRand → U) (key : T.Seed → B → T.Pk) (ct : X × Z → T.Ct) (e : T.SecretVec ≃ S)
    (law : pke.keyCfg.secretDist = C.secretDist.map e)
    (keys : ∀ s ρ, C.alg.derivePk s ρ = key ρ (pke.keyCfg.roundProd (G ρ) (e s)))
    (enc : ∀ s ρ r msg, C.alg.pkeEncrypt r (C.alg.derivePk s ρ) msg =
      ct (pke.encrypt (G ρ) (pke.keyCfg.roundProd (G ρ) (e s)) (F r) msg)) :
    HonestMlwrBridge (Secret := S) (EncSecret := U) (Matrix := Matrix)
      (Sample := B) (CtU := X) (CtMask := Y) (CtTag := Z) C :=
  ⟨pke, G, F, key, ct, e, law, keys, enc⟩

example (b : HonestMlwrBridge (Secret := S) (EncSecret := U) (Matrix := Matrix)
    (Sample := B) (CtU := X) (CtMask := Y) (CtTag := Z) C) :
    bridge C b.pke b.genMat b.genSecret b.encodePk b.encodeCt b.secretEquiv
      b.secretDist_eq b.derivePk_eq_encodePk b.encrypt_eq_pkeEncrypt = b := rfl

variable (P : XiphosParams)
  (b : HonestMlwrBridge (Secret := S) (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
    (Matrix := MatR (ZMod P.q) P.n P.ℓ) (Sample := B) (CtU := X) (CtMask := Y) (CtTag := Z) C)

/-- Kopis spread uses only the compressed vector of each honestly generated ciphertext. -/
def vectorLaw (first : T.Ct → VecR (ZMod P.p) P.n P.ℓ)
    (law : ∀ s ρ r msg, first (C.alg.pkeEncrypt r (C.alg.derivePk s ρ) msg) =
      compressToR10 P (matVecMul (b.genMat ρ) (b.genSecret r))) : KopisQromWiring P C b :=
  ⟨first, law⟩

example (w : KopisQromWiring P C b) :
    vectorLaw C P b w.ctVecBPrime w.ctVecBPrime_encrypt = w := rfl

end Xiphos.Review
