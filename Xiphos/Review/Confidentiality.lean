module

public import Xiphos.Capstones
public import Xiphos.Review.Primitives

@[expose] public section

/-!
# Selective hybrid confidentiality in the classical random oracle model

The challenger fixes both plaintexts, the recipient index and the ephemeral public key.
The adversary receives the challenge and the classical incoming viewing key. It can then
query seven random oracles and the experimental U-12 decryption oracle adaptively.

## Reading the bounds

`gap` compares output bits. `success` scores a guess of a uniform bit. The general inequality
uses each oracle's own budget. The concrete results use a common upper bound per oracle.
Both charge the same computational terms, collected in `advantages`.

Each parameter set has two results. The first accepts any assumed failure exponent.
The second assumes a particular target and evaluates the oracle and failure terms alone.
-/

namespace Xiphos.Review.ROM

open Xiphos.Oracle Xiphos.Security
open scoped ENNReal

section Experiment

variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}

/-- The configuration C fixes both candidate plaintexts, the target i and `epk*`.
The labels dⱼ must be distinct. The two equations identify the encoded public key
and ciphertext with the algorithms used for decryption. -/
def configuration (alg : XiphosAlg T)
    (pke : MKeyPkeScheme T.SecretVec EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (G : T.Seed → Matrix) (S : T.FoRand → EncSecret)
    (pk : T.Seed → Sample → T.Pk) (ct : CtU × CtTag → T.Ct)
    (d : Fin M → T.Div) (i : Fin M) (ivk : T.ClassicalIvk)
    (epk : T.Epk) (pt₀ pt₁ : T.Plaintext)
    (keys : ∀ s ρ, pk ρ (pke.keyCfg.roundProd (G ρ) s) = alg.derivePk s ρ)
    (ciphertexts : ∀ s ρ r m,
      ct (pke.encrypt (G ρ) (pke.keyCfg.roundProd (G ρ) s) (S r) m) =
        alg.pkeEncrypt r (alg.derivePk s ρ) m)
    (distinct : Function.Injective d) :
    UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M :=
  ⟨⟨alg, pke, G, S, pk, ct, d, i, ivk, epk, pt₀, pt₁⟩, keys, ciphertexts, distinct⟩

example (C : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M) :
    let c := C.cfg
    configuration c.alg c.pke c.genMat c.genSecret c.encodePk c.encodeCt c.diversifiers
      c.challengeIdx c.ivkC c.epkStar c.pt0 c.pt1 C.encodePk_roundProd C.encodeCt_encrypt
      C.diversifiers_injective = C := rfl

/-- The adversary A is a decision tree for each public view. Its direct query limits
qᵢ and decryption limit qᴰ must hold along every branch of every tree. -/
def adversary (run : PublicView T M → CcaAdversary T Bool)
    (q : XiphosOracleId → ℕ) (qD : ℕ) (budget : ∀ v, CcaQueryBound (run v) q qD) :
    UnifiedCcaAdversary T M :=
  ⟨run, q, qD, budget⟩

example (A : UnifiedCcaAdversary T M) : adversary A.run A.qRO A.qD A.queryBound = A := rfl

/-- U-12 decryption Oᴰ uses a fallback seed on AEAD failure. Re-encryption precedes the
note check. The caller excludes the exact challenge triple. -/
def decap (alg : XiphosAlg T) (s : T.SecretVec)
    (matSeed z : T.Seed) (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    MultiOracleComp (hashes T) (U12Outcome T.Note) :=
  let m := alg.pkeDecrypt s q.ctX
  .query .H_ct q.ctX fun cth =>
  .query .H_ss (m, cth) fun ssX =>
  .query .H_fb (z, cth) fun dummyMatSeed =>
  .query .H_KDF (alg.kaAgree ivkC q.epk, q.epk, ssX) fun k =>
  let pt? := alg.aeadDecrypt k q.aeadCt
  let (seed, d) := match pt? with
    | some pt => (matSeed, alg.extractDiv pt)
    | none => (dummyMatSeed, alg.zeroDiv)
  .query .H_div (seed, d) fun ρ =>
  let pk := alg.derivePk s ρ
  .query .H_pk pk fun pkh =>
  .query .H_FO (m, pkh) fun r =>
  match pt? with
  | none => .pure .botStage1
  | some pt =>
    if q.ctX = alg.pkeEncrypt r pk m then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure .botStage2
      | some n => .pure (.note n)
    else .pure .botStage1

example : @decap = @decapU12Game0Comp := rfl

/-! ### Adaptive queries

A replay of `(epk*, C*, ct*)` returns ⊥₁. Changing even one component sends the query to
`decap`. The continuation `next` may depend on the reply, including the rejection stage.
-/

section Interaction

variable (alg : XiphosAlg T) (s : T.SecretVec) (matSeed z : T.Seed)
  (ivkC : T.ClassicalIvk) (star : DecapQuery T)

example (b : Bool) :
    compileCcaGame0 alg s matSeed z ivkC star (.pure b) = .pure b := by
  simp only [compileCcaGame0]

example (q : DecapQuery T) (next : U12Outcome T.Note → CcaAdversary T Bool) :
    let respond := compileCcaGame0 alg s matSeed z ivkC star (α := Bool)
    respond (.decQuery q next) =
      if q = star then respond (next .botStage1)
      else decap alg s matSeed z ivkC q >>= fun y => respond (next y) := by
  simp only [compileCcaGame0]
  rfl

example (i : XiphosOracleId) (x : (xiphosOracleSpec T).domain i)
    (next : (xiphosOracleSpec T).range i → CcaAdversary T Bool) :
    let respond := compileCcaGame0 alg s matSeed z ivkC star (α := Bool)
    respond (.roQuery i x next) = .query i x fun y => respond (next y) := by
  simp only [compileCcaGame0]

end Interaction

variable (C : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)

/-- All M keys share s. The challenger obtains each ρⱼ from `H_div(matSeed, dⱼ)`.
The view includes the chosen plaintext's encryption and every encoded public key. -/
def challenge (s : T.SecretVec) (matSeed z : T.Seed) (m : T.Msg) (b : Bool)
    (A : UnifiedCcaAdversary T M) : MultiOracleComp (xiphosOracleSpec T) Bool :=
  let c := C.cfg
  queryDivSeedsFin matSeed M c.diversifiers >>= fun ρ =>
  let B := fun j => c.pke.keyCfg.roundProd (c.genMat (ρ j)) s
  let i := c.challengeIdx
  .query .H_pk (c.alg.derivePk s (ρ i)) fun pkh =>
  .query .H_FO (m, pkh) fun r =>
  let ct := c.encodeCt (c.pke.encrypt (c.genMat (ρ i)) (B i) (c.genSecret r) m)
  .query .H_ct ct fun cth =>
  .query .H_ss (m, cth) fun ss =>
  .query .H_KDF (c.alg.kaAgree c.ivkC c.epkStar, c.epkStar, ss) fun k =>
  let enc := c.alg.aeadEncrypt k (if b then c.pt1 else c.pt0)
  let view : PublicView T M :=
    view c.diversifiers (fun j => c.encodePk (ρ j) (B j)) c.ivkC c.epkStar enc ct
  compileCcaGame0 c.alg s matSeed z c.ivkC view.challenge (A.run view)

example : challenge C = toGame0Comp C := rfl

variable (A : UnifiedCcaAdversary T M)

-- Keep the original challenge call after checking its body for arbitrary M.
-- Comparing the two bodies at M = 10⁶ makes type checking unfold the million queries.
/-- Game Gᵦ samples the secret, master seed, fallback seed and message independently.
The oracle log starts empty. The game returns only the output bit of A. -/
noncomputable def game (b : Bool) : PMF Bool :=
  C.cfg.pke.keyCfg.secretDist.bind fun s =>
  (uniform T.Seed).bind fun matSeed =>
  (uniform T.Seed).bind fun z =>
  (uniform T.Msg).bind fun m =>
  ((toGame0Comp C s matSeed z m b A).runRandom []).map Prod.fst

example : game C A = unifiedGame0Dist C A := rfl

/-- The distinguishing gap Δ is |Pr[G₀ = 1] − Pr[G₁ = 1]|. Subtraction truncates at zero. -/
noncomputable def gap : ℝ≥0∞ :=
  bitGap (game C A false) (game C A true)

example : gap C A = pmfDist (unifiedGame0Dist C A false) (unifiedGame0Dist C A true) := rfl

/-- Guessing success is Pr[Gᵦ = b] for a uniform bit b. -/
noncomputable def success : ℝ≥0∞ :=
  ((uniform Bool).bind fun b => (game C A b).map fun guess => decide (guess = b)) true

example : success C A = guessBitGame (unifiedGame0Dist C A) true := rfl

/-- The failure rate δ averages over s and independent public seeds ρ. The worst recipient
and message are selected inside that average. The inner probability uses fresh coins r. -/
noncomputable def failure (weight : T.SecretVec → ℝ≥0∞) : ℝ≥0∞ :=
  let alg := C.cfg.alg
  ∑' s, weight s * ∑' ρ : Fin M → T.Seed, (uniform (Fin M → T.Seed)) ρ *
    ⨆ j : Fin M, ⨆ m : T.Msg, (uniform T.FoRand).toOuterMeasure
      {r | alg.pkeDecrypt s (alg.pkeEncrypt r (alg.derivePk s (ρ j)) m) ≠ m}

example (weight : T.SecretVec → ℝ≥0∞) :
    failure C weight = ∑' s, weight s * ∑' ρ : Fin M → T.Seed, (uniform (Fin M → T.Seed)) ρ *
      pkeMaxKeyDfr C.cfg.alg s (fun j => (C.cfg.diversifiers j, C.cfg.alg.derivePk s (ρ j))) := rfl

variable [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
  [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]

/-- For each bit the reduction charges decision and sampler advantages twice,
with different tests. It also charges AEAD privacy and integrity.
The M public keys expose their seeds. -/
noncomputable def advantages : ℝ≥0∞ :=
  let c := C.cfg
  let key := seededGap c.pke.keyCfg c.genMat M
  let ct := decisionGap c.seededPke.encMlwrConfig 1
  let sample := sampleGap c.genSecret c.pke.encSecretDist
  let guard := unifiedGuardOwCpaAdversary C A
  let B := toGame2Adversary c.alg A
  7 * (key (mKeyKeysDistinguisher c.seededPke (guard false)) +
       ct (mKeyCtDistinguisher c.seededPke (guard false)) +
       sample (unifiedGuardGenSecretDist C A false) +
       key (mKeyKeysDistinguisher c.seededPke (guard true)) +
       ct (mKeyCtDistinguisher c.seededPke (guard true)) +
       sample (unifiedGuardGenSecretDist C A true)) +
  (sample (game34GenSecretDist c B false) +
   key (game34KeysDist c B false) + ct (game34CtDist c B false) +
   sample (game34GenSecretDist c B true) +
   key (game34KeysDist c B true) + ct (game34CtDist c B true)) +
  privacy c.aeadScheme (game4AeadAdversary c B) +
  (forgery c.alg c.pt0 (unifiedIntCtxtAdversary C A) +
   forgery c.alg c.pt1 (unifiedIntCtxtAdversary C A))

/-- The cost ε₀₁ of replacing one master seed by independent public seeds also accounts
for the fallback queries in `decap`. -/
noncomputable def seedError : ℝ≥0∞ :=
  let q := A.qRO
  let d := A.qD
  let div := q .H_div + d
  let pk := 1 + q .H_pk + d
  let fo := 1 + q .H_FO + d
  ((q .H_div + q .H_fb + d * (1 + 3 * div + 3 * pk) : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
  ((d * (3 * fo) : ℕ) : ℝ≥0∞) / Fintype.card T.PkHash

example : seedError A = game01FullErr (T := T) A.qRO A.qD := rfl

end Experiment

/-- N is the numerator of the oracle cost when each random oracle gets qH queries. -/
def tail (qH qD M : ℕ) : ℕ :=
  76 * qH + 56 * qD + 16 * qD * (3 * qH + qD + M) + 18 * qD * (qH + qD) +
    20 * (1 + qH + qD).choose 2 + 44 * M.choose 2

example : tail = unifiedRomTailNum := rfl

/-- The total bound for a million keys adds failure, oracle, fresh-key acceptance and
spread costs to `advantages`. Only the first two costs enter the numerical checks below. -/
noncomputable def bound {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (C : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag (10 ^ 6))
    (A : UnifiedCcaAdversary T (10 ^ 6)) (qH qD dfrExp : ℕ) (γ ε : ℝ≥0∞) : ℝ≥0∞ :=
  advantages C A +
    (2 * ((1 + 8 * qH : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ dfrExp)⁻¹ +
     (tail qH qD (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) +
     18 * (qD : ℝ≥0∞) * ε + (32 * (qD : ℝ≥0∞) + 2 * (qH : ℝ≥0∞)) * γ)

example : @bound = @unifiedCapTotal := rfl

end Xiphos.Review.ROM

namespace Xiphos.TrustedDefs

open Xiphos.Oracle Xiphos.Security Xiphos.Kopis Xiphos.Capstones
open Xiphos.Spec Xiphos.Review Xiphos.Review.ROM
open scoped ENNReal

/-- **Classical selective confidentiality.** The bound on Δ charges statistical costs
for both bits. Assume average failure ≤ δ_DFR, ciphertext point mass ≤ γ for every key and
message, and fresh-key acceptance ≤ ε_aead for every AEAD ciphertext. -/
theorem xiphos_unified_rom_ind_cca2_u12_prob_le
    {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag]
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg ucfg.cfg.pke.keyCfg.secretDist ≤ δ_DFR)
    (hSpread : ∀ pk m ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m = ct} ≤ γ)
    (hAead : ∀ c,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T M) :
    let q := A.qRO
    let d := A.qD
    let u12 : ℝ≥0∞ :=
      (q .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (q .H_FO : ℝ≥0∞) * δ_DFR +
      (d : ℝ≥0∞) * (ε_aead +
        ((q .H_KDF + d : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + q .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (q .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    gap ucfg A ≤ advantages ucfg A +
      2 * (seedError A + δ_DFR + (d : ℝ≥0∞) * ε_aead + 8 * u12 +
        7 * (((q .H_FO + q .H_ss + d : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
        7 * (((q .H_KDF + d : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        7 * (((1 + q .H_pk + d).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((q .H_div + d : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        3 * (((1 + q .H_ct + d).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((d : ℝ≥0∞) * γ) + (q .H_FO : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) :=
  Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hDFR hSpread hAead A

example : @Xiphos.TrustedDefs.xiphos_unified_rom_ind_cca2_u12_prob_le =
    @Xiphos.Security.xiphos_unified_rom_ind_cca2_u12_prob_le := rfl

-- Keep the parameter names in the type of ucfg so the kernel can compare the game
-- arguments directly. The two parameter equalities are in Xiphos.Review.Primitives.
/-! ## Xiphos-768 with a million public keys

Both statements assume the type equalities and the five equations below.
-/

section Kopis768

variable (T : XiphosTypes)
  (hSecVec : T.SecretVec = VecR (ZMod P768.q) P768.n P768.ℓ)
  (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
  (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes P768.pkSize)
  (hCtT : T.Ct = Bytes P768.ctSize)
  (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
  (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
  (ucfg : UnifiedConfig T
    (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
    (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6))
  (hKeyCfg : ∀ A s,
    ucfg.cfg.pke.keyCfg.roundProd A s = kopis768MKeyPkeScheme.keyCfg.roundProd A (cast hSecVec s))
  (hKeyDist : ∀ s, ucfg.cfg.pke.keyCfg.secretDist s = cbdSecretPMF P768 (cast hSecVec s))
  (hEnc : ∀ A b u m,
    ucfg.cfg.pke.encrypt A b u m = kopis768ByteMKeyPkeScheme.encrypt A b u (cast hMsgT m))
  (hEncPk : ∀ ρ b, ucfg.cfg.encodePk ρ b =
    cast hPkT.symm (kopisEncodePk P768 kopis768Codec (cast hSeedT ρ) b))
  (hEncCt : ∀ ct, ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P768 kopis768Codec ct))

include _hDivT hSST hPkhT hCthT _hFoT hKeyCfg hKeyDist hEnc hEncPk hEncCt

/-- **Xiphos-768 with a variable failure target.** The limits on failure, spread and
fresh-key acceptance bound Δ and guessing success. The last two equations identify
the encoded public keys and encryptions used by this model. -/
theorem xiphos768_unified_rom_capstone_of_dfr
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg (fun s => cbdSecretPMF P768 (cast hSecVec s)) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread : ∀ pk m ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m = ct} ≤ γ)
    (hAead : ∀ c,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let B := bound ucfg A qH qD dfrExp γ ε_aead
    let matrix := ucfg.cfg.genMat
    let rounded := fun s ρ => kopis768MKeyPkeScheme.keyCfg.roundProd (matrix ρ) (cast hSecVec s)
    mlwrScalarSamples P768.ℓ P768.n (10 ^ 6) = 768000000 ∧
      gap ucfg A ≤ B ∧ success ucfg A ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * B ∧
      (∀ s ρ, ucfg.cfg.alg.derivePk s ρ =
        cast hPkT.symm (kopisEncodePk P768 kopis768Codec (cast hSeedT ρ) (rounded s ρ))) ∧
      (∀ s ρ r m, ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s ρ) m =
        cast hCtT.symm (kopisEncodeCt P768 kopis768Codec
          (kopis768ByteMKeyPkeScheme.encrypt (matrix ρ) (rounded s ρ)
            (ucfg.cfg.genSecret r) (cast hMsgT m)))) :=
  Capstones.xiphos768_unified_rom_capstone_of_dfr T hSecVec hSeedT hMsgT _hDivT hPkT hCtT
    hSST hPkhT hCthT _hFoT ucfg hKeyCfg hKeyDist hEnc hEncPk hEncCt hDFR hSpread hAead A hqRO hqD

/-- **Xiphos-768 with a fixed target.** Assume average failure ≤ 2⁻¹³⁶, spread γ and
fresh-key acceptance ≤ ε_aead. The last two inequalities evaluate only the oracle and failure
terms, excluding the other costs in `bound`. -/
theorem xiphos768_unified_rom_capstone
    {γ ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg (fun s => cbdSecretPMF P768 (cast hSecVec s)) ≤
      ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : ∀ pk m ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m = ct} ≤ γ)
    (hAead : ∀ c,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let B := bound ucfg A qH qD 136 γ ε_aead
    let matrix := ucfg.cfg.genMat
    let rounded := fun s ρ => kopis768MKeyPkeScheme.keyCfg.roundProd (matrix ρ) (cast hSecVec s)
    mlwrScalarSamples P768.ℓ P768.n (10 ^ 6) = 768000000 ∧
      gap ucfg A ≤ B ∧ success ucfg A ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * B ∧
      (∀ s ρ, ucfg.cfg.alg.derivePk s ρ =
        cast hPkT.symm (kopisEncodePk P768 kopis768Codec (cast hSeedT ρ) (rounded s ρ))) ∧
      (∀ s ρ r m, ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s ρ) m =
        cast hCtT.symm (kopisEncodeCt P768 kopis768Codec
          (kopis768ByteMKeyPkeScheme.encrypt (matrix ρ) (rounded s ρ)
            (ucfg.cfg.genSecret r) (cast hMsgT m)))) ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          (tail (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 82)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 136)⁻¹ +
          (tail (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 66)⁻¹) :=
  Capstones.xiphos768_unified_rom_capstone T hSecVec hSeedT hMsgT _hDivT hPkT hCtT
    hSST hPkhT hCthT _hFoT ucfg hKeyCfg hKeyDist hEnc hEncPk hEncCt hDFR hSpread hAead A hqRO hqD

end Kopis768

example : @TrustedDefs.xiphos768_unified_rom_capstone_of_dfr =
    @Capstones.xiphos768_unified_rom_capstone_of_dfr := rfl

example : @TrustedDefs.xiphos768_unified_rom_capstone =
    @Capstones.xiphos768_unified_rom_capstone := rfl

/-! ## Xiphos-1024 with a million public keys

Both statements assume the type equalities and the five equations below.
-/

section Kopis1024

variable (T : XiphosTypes)
  (hSecVec : T.SecretVec = VecR (ZMod P1024.q) P1024.n P1024.ℓ)
  (hSeedT : T.Seed = Bytes 32) (hMsgT : T.Msg = Bytes 32)
  (_hDivT : T.Div = Bytes 11) (hPkT : T.Pk = Bytes P1024.pkSize)
  (hCtT : T.Ct = Bytes P1024.ctSize)
  (hSST : T.SharedSecret = Bytes 32) (hPkhT : T.PkHash = Bytes 32)
  (hCthT : T.CtHash = Bytes 32) (_hFoT : T.FoRand = Bytes 32)
  (ucfg : UnifiedConfig T
    (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
    (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6))
  (hKeyCfg : ∀ A s,
    ucfg.cfg.pke.keyCfg.roundProd A s = kopis1024MKeyPkeScheme.keyCfg.roundProd A (cast hSecVec s))
  (hKeyDist : ∀ s, ucfg.cfg.pke.keyCfg.secretDist s = cbdSecretPMF P1024 (cast hSecVec s))
  (hEnc : ∀ A b u m,
    ucfg.cfg.pke.encrypt A b u m = kopis1024ByteMKeyPkeScheme.encrypt A b u (cast hMsgT m))
  (hEncPk : ∀ ρ b, ucfg.cfg.encodePk ρ b =
    cast hPkT.symm (kopisEncodePk P1024 kopis1024Codec (cast hSeedT ρ) b))
  (hEncCt : ∀ ct, ucfg.cfg.encodeCt ct = cast hCtT.symm (kopisEncodeCt P1024 kopis1024Codec ct))

include _hDivT hSST hPkhT hCthT _hFoT hKeyCfg hKeyDist hEnc hEncPk hEncCt

/-- **Xiphos-1024 with a variable failure target.** The limits on failure, spread and
fresh-key acceptance bound Δ and guessing success. The last two equations identify
the encoded public keys and encryptions used by this model. -/
theorem xiphos1024_unified_rom_capstone_of_dfr
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg (fun s => cbdSecretPMF P1024 (cast hSecVec s)) ≤
      ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread : ∀ pk m ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m = ct} ≤ γ)
    (hAead : ∀ c,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let B := bound ucfg A qH qD dfrExp γ ε_aead
    let matrix := ucfg.cfg.genMat
    let rounded := fun s ρ => kopis1024MKeyPkeScheme.keyCfg.roundProd (matrix ρ) (cast hSecVec s)
    mlwrScalarSamples P1024.ℓ P1024.n (10 ^ 6) = 1024000000 ∧
      gap ucfg A ≤ B ∧ success ucfg A ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * B ∧
      (∀ s ρ, ucfg.cfg.alg.derivePk s ρ =
        cast hPkT.symm (kopisEncodePk P1024 kopis1024Codec (cast hSeedT ρ) (rounded s ρ))) ∧
      (∀ s ρ r m, ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s ρ) m =
        cast hCtT.symm (kopisEncodeCt P1024 kopis1024Codec
          (kopis1024ByteMKeyPkeScheme.encrypt (matrix ρ) (rounded s ρ)
            (ucfg.cfg.genSecret r) (cast hMsgT m)))) :=
  Capstones.xiphos1024_unified_rom_capstone_of_dfr T hSecVec hSeedT hMsgT _hDivT hPkT hCtT
    hSST hPkhT hCthT _hFoT ucfg hKeyCfg hKeyDist hEnc hEncPk hEncCt hDFR hSpread hAead A hqRO hqD

/-- **Xiphos-1024 with a fixed target.** Assume average failure ≤ 2⁻¹⁶⁵, spread γ and
fresh-key acceptance ≤ ε_aead. The last two inequalities evaluate only the oracle and failure
terms, excluding the other costs in `bound`. -/
theorem xiphos1024_unified_rom_capstone
    {γ ε_aead : ℝ≥0∞}
    (hDFR : ROM.failure ucfg (fun s => cbdSecretPMF P1024 (cast hSecVec s)) ≤
      ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : ∀ pk m ct,
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m = ct} ≤ γ)
    (hAead : ∀ c,
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary T (10 ^ 6)) {qH qD : ℕ}
    (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let B := bound ucfg A qH qD 165 γ ε_aead
    let matrix := ucfg.cfg.genMat
    let rounded := fun s ρ => kopis1024MKeyPkeScheme.keyCfg.roundProd (matrix ρ) (cast hSecVec s)
    mlwrScalarSamples P1024.ℓ P1024.n (10 ^ 6) = 1024000000 ∧
      gap ucfg A ≤ B ∧ success ucfg A ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * B ∧
      (∀ s ρ, ucfg.cfg.alg.derivePk s ρ =
        cast hPkT.symm (kopisEncodePk P1024 kopis1024Codec (cast hSeedT ρ) (rounded s ρ))) ∧
      (∀ s ρ r m, ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s ρ) m =
        cast hCtT.symm (kopisEncodeCt P1024 kopis1024Codec
          (kopis1024ByteMKeyPkeScheme.encrypt (matrix ρ) (rounded s ρ)
            (ucfg.cfg.genSecret r) (cast hMsgT m)))) ∧
      (2 * ((1 + 8 * 2 ^ 48 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          (tail (2 ^ 48) (2 ^ 32) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 111)⁻¹) ∧
      (2 * ((1 + 8 * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 165)⁻¹ +
          (tail (2 ^ 64) (2 ^ 40) (10 ^ 6) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 256) ≤
        ((2 : ℝ≥0∞) ^ 95)⁻¹) :=
  Capstones.xiphos1024_unified_rom_capstone T hSecVec hSeedT hMsgT _hDivT hPkT hCtT
    hSST hPkhT hCthT _hFoT ucfg hKeyCfg hKeyDist hEnc hEncPk hEncCt hDFR hSpread hAead A hqRO hqD

end Kopis1024

example : @TrustedDefs.xiphos1024_unified_rom_capstone_of_dfr =
    @Capstones.xiphos1024_unified_rom_capstone_of_dfr := rfl

example : @TrustedDefs.xiphos1024_unified_rom_capstone =
    @Capstones.xiphos1024_unified_rom_capstone := rfl

end Xiphos.TrustedDefs
