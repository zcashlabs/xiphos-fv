module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Capstones
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.DFR
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Spread
public import Xiphos.Leakage.ConstantTime
public import Xiphos.Leakage.SideChannelBridge
public import Xiphos.Leakage.Stage1CT
public import Xiphos.Params
public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.LiveCapstone
public import Xiphos.Security.Game12
public import Xiphos.Security.Game234
public import Xiphos.Security.MLWR
public import Xiphos.Security.Model
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Machine-Checked Inhabitance & Counterexample-Defeating Regression Suite

Kernel-checked witnesses proving that the Wave 8 Xiphos formalization theorems are
**non-vacuous** and defeat the converged frontier-audit counterexamples:

1. **Concrete Kopis-768 and Kopis-1024 configurations** (`kopis768UnifiedConfig`,
   `kopis1024UnifiedConfig`, `kopis768HonestQromConfig`, `kopis1024HonestQromConfig`,
   `kopis768HonestMlwrBridge`, `kopis1024HonestMlwrBridge`) and direct instantiations of
   `xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone`, and
   `honest_live_qrom_ind_cca2_u12_prob_le`.
2. **C-1 counterexample defeat**: `M = 1, qD = 0`, `Seed = BitVec 1` partitioned equally into
   `{0#1}` and `{1#1}`, adversary accepting iff `pkSeed (pk_0) = 1#1`. Proves
   `probHonestGame0 = 1 / 2` and instantiates `LiveHop12Witness`,
   `live_hop12_zero_residual_prob_le`, and `honest_live_qrom_ind_cca2_u12_prob_le` with zero
   fixed-view expectation collapse.
3. **C-2 counterexample defeat**: `M = 1, m = 1, q_KDF = 0, q_D = 1` where `liveSimOracleFull`
   internally queries `H_ss` and `H_KDF` on a non-challenge decryption query. Instantiates
   `live_game25_to_game275_prob_le`, `live_game275_to_game3_prob_le`, and
   `probHonestGame3_eq_game3Gen` with `matchCap = 1` and explicit `+ qD * matchCap / 2^m`
   accounting (and proves the adversary distinguishes Game 2.5 from Game 2.75 despite `q_KDF = 0`).
4. **Classical ROM single-`matSeed` Game 0 + key-averaged DFR**: instantiates
   `xiphos_unified_rom_ind_cca2_u12_prob_le` on a concrete weak-key family where worst-case-over-
   keys `∀ s rho m, Pr_r[fail] ≤ 1 / 2` is **false** while HHK17 key-averaged
   `E_{s,rho}[pkeMaxKeyDfr] ≤ 1 / 2` is **true**.
5. **Stage-1 CT**: non-trivial value equivalence checks on real returned loop accumulators
   (`polyMapCT`, `polyMulCT`, `compressToR10CT`) on non-zero inputs, plus concrete
   `Stage1LeafCTContracts` witnesses wired directly to `(stage1U12CT (kopisStage1CTOps ...) ...).2`
   and instantiated into `leakage_augmented_rom_ind_cca2_prob_le` with zero uncoupled callback.
-/

namespace Xiphos.Meta.InhabitanceTests

open Xiphos Xiphos.Kopis Xiphos.Leakage Xiphos.Oracle Xiphos.QROM Xiphos.Security Xiphos.Spec
open scoped ENNReal

local instance instFintypeDecapQueryIT (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T
local instance instFintypeU12OutcomeIT (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Common finite instances and small helper lemmas -/

/-- Equivalence between `BitVec n` and `Fin (2 ^ n)`. -/
def bitVecEquivFin (n : ℕ) : BitVec n ≃ Fin (2 ^ n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := BitVec.ofFin_toFin
  right_inv := BitVec.toFin_ofFin

/-- Exact cardinality of `BitVec n`. -/
theorem card_bitVec_eq (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (bitVecEquivFin n), Fintype.card_fin]

/-- Exact equivalence between `Bytes n` (`Vector UInt8 n`) and `Fin n → Fin 256`. -/
def bytesEquivFun (n : ℕ) : Bytes n ≃ (Fin n → Fin 256) where
  toFun v i := (v[i.val]).toBitVec.toFin
  invFun f := Vector.ofFn fun i => UInt8.ofBitVec (BitVec.ofFin (f i))
  left_inv v := Vector.ext fun i hi => by simp
  right_inv f := funext fun i => by simp

/-- Finite-type instance on `Bytes n`. -/
instance instFintypeBytes (n : ℕ) : Fintype (Bytes n) :=
  Fintype.ofEquiv (Fin n → Fin 256) (bytesEquivFun n).symm

/-- Nonempty instance on `Bytes n`. -/
instance instNonemptyBytes (n : ℕ) : Nonempty (Bytes n) :=
  ⟨(bytesEquivFun n).symm fun _ => 0⟩

/-- Bijective equivalence between `BitVec 256` and `Bytes 32`. -/
noncomputable def bitVec256EquivBytes32 : BitVec 256 ≃ Bytes 32 :=
  Fintype.equivOfCardEq (by
    rw [card_bitVec_eq 256, Fintype.card_congr (bytesEquivFun 32), Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    norm_num)

/-- `Fintype` instance on Kopis matrices `MatR R n ℓ`. -/
instance instFintypeMatR {R : Type*} {n ℓ : ℕ} [Fintype R] : Fintype (MatR R n ℓ) :=
  letI : Fintype (Poly R n) := Poly.instFintype
  letI : Fintype (VecR R n ℓ) := Pi.instFintype
  Pi.instFintype

/-- `Nonempty` instance on Kopis matrices `MatR R n ℓ`. -/
instance instNonemptyMatR {R : Type*} {n ℓ : ℕ} [Zero R] : Nonempty (MatR R n ℓ) :=
  ⟨fun _ _ => 0⟩

private theorem pmf_bind_drop {α β : Type*} (μ : PMF α) (ν : PMF β) :
    μ.bind (fun _ => ν) = ν := by
  ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem avg_const_eq {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    (∑ _ : α, c) / (Fintype.card α : ℝ) = c := by
  have hp : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  simp [Finset.sum_const, hp.ne']

private theorem avgCtPkFo_const_eq {T : XiphosTypes} {m : ℕ}
    [Fintype T.Ct] [Fintype T.Pk] (c : ℝ) :
    avgCtPkFo (T := T) (m := m) (fun _ _ _ => c) = c := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  unfold avgCtPkFo
  have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by positivity
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hpos.ne']

/-! ## Section 1: Concrete Kopis-768 and Kopis-1024 configurations & instantiations -/

/-- Concrete `XiphosTypes` bundle for Kopis with deployed byte widths and `Bytes 32` oracle
ranges, parameterized only by the external hybrid note-encryption carrier types. -/
abbrev kopisXiphosTypes (params : XiphosParams)
    (Ivk Css Epk AeadCt Plaintext Note : Type)
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note] :
    XiphosTypes where
  Seed := Bytes 32
  Div := Bytes params.divLen
  Msg := Bytes 32
  CtHash := Bytes 32
  PkHash := Bytes 32
  SharedSecret := Bytes 32
  FoRand := Bytes 32
  Pk := Bytes params.pkSize
  Ct := Bytes params.ctSize
  ClassicalIvk := Ivk
  ClassicalSS := Css
  Epk := Epk
  AeadKey := Bytes 32
  AeadCt := AeadCt
  Plaintext := Plaintext
  Note := Note
  SecretVec := VecR (ZMod params.q) params.n params.ℓ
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
  fintypeSeed := instFintypeBytes 32
  fintypeMsg := instFintypeBytes 32
  fintypeCtHash := instFintypeBytes 32
  fintypePkHash := instFintypeBytes 32
  fintypeSharedSecret := instFintypeBytes 32
  fintypeFoRand := instFintypeBytes 32
  fintypeAeadKey := instFintypeBytes 32
  nonemptySeed := instNonemptyBytes 32
  nonemptyMsg := instNonemptyBytes 32
  nonemptyCtHash := instNonemptyBytes 32
  nonemptyPkHash := instNonemptyBytes 32
  nonemptySharedSecret := instNonemptyBytes 32
  nonemptyFoRand := instNonemptyBytes 32
  nonemptyAeadKey := instNonemptyBytes 32

/-- External hybrid note-encryption operations paired with a concrete Kopis parameter set. -/
structure KopisHybridOps (params : XiphosParams)
    (Ivk Css Epk AeadCt Plaintext Note : Type) where
  /-- Classical key agreement `KA.Agree(ivk_c, epk)`. -/
  kaAgree : Ivk → Epk → Css
  /-- Enclosing AEAD encryption. -/
  aeadEncrypt : Bytes 32 → Plaintext → AeadCt
  /-- Enclosing AEAD decryption. -/
  aeadDecrypt : Bytes 32 → AeadCt → Option Plaintext
  /-- Extract diversifier from decrypted note plaintext. -/
  extractDiv : Plaintext → Bytes params.divLen
  /-- Stage-2 note check depending only on classical `ivk_c`, `epk`, and plaintext. -/
  checkNote : Ivk → Epk → Plaintext → Option Note

/-- Concrete `XiphosAlg` wired from `kopisXiphosPrimitives` via `XiphosAlg.ofPrimitives`. -/
def kopisXiphosAlg (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps params Ivk Css Epk AeadCt Plaintext Note) :
    XiphosAlg (kopisXiphosTypes params Ivk Css Epk AeadCt Plaintext Note) :=
  XiphosAlg.ofPrimitives (T := kopisXiphosTypes params Ivk Css Epk AeadCt Plaintext Note)
    (kopisXiphosPrimitives params codec H)
    rfl rfl rfl rfl rfl rfl rfl
    (fun pk => (codec.deserializePk pk).2)
    (fun s rho => by
      dsimp only [kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives]
      exact congrArg Prod.snd (codec.deserializePk_serializePk _))
    hyb.kaAgree hyb.aeadEncrypt hyb.aeadDecrypt hyb.extractDiv hyb.checkNote

/-- Concrete bijective `HonestOracleCodec` at `m = 256` for any `kopisXiphosTypes`. -/
noncomputable def kopisOracleCodec256 (params : XiphosParams)
    (Ivk Css Epk AeadCt Plaintext Note : Type)
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note] :
    HonestOracleCodec (kopisXiphosTypes params Ivk Css Epk AeadCt Plaintext Note) 256 where
  toSeedEquiv := bitVec256EquivBytes32
  toCtHashEquiv := bitVec256EquivBytes32
  toSharedSecretEquiv := bitVec256EquivBytes32
  toPkHashEquiv := bitVec256EquivBytes32
  toFoRandEquiv := bitVec256EquivBytes32
  toAeadKeyEquiv := bitVec256EquivBytes32

/-- Re-index a Kopis `MKeyPkeScheme` from `Poly2 params` messages to `Bytes 32` messages via a
bijective `KopisCodec`. -/
def kopisByteMsgPkeScheme (params : XiphosParams) (codec : KopisCodec params)
    (keyDist encDist : PMF (VecR (ZMod params.q) params.n params.ℓ)) :
    MKeyPkeScheme (VecR (ZMod params.q) params.n params.ℓ)
      (VecR (ZMod params.q) params.n params.ℓ)
      (MatR (ZMod params.q) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ)
      (PolyT params) (PolyT params) (Bytes 32) where
  keyCfg := kopisKeyMlwrConfig params keyDist
  encSecretDist := encDist
  encU A s' := compressToR10 params (matVecMul A s')
  encMask b s' := compressToRT params (vecDot b (vecMap (castQP params) s'))
  maskMsg mask m := kopisMaskMsg params mask (codec.deserializeMsg m)
  maskMsg_bijective m := kopis_maskMsg_bijective params (codec.deserializeMsg m)

/-- Concrete `UnifiedConfig` for any Kopis parameter set and `MKeyPkeScheme`, parameterized only
by external primitives, distinct diversifiers, and selective challenge inputs. -/
def kopisUnifiedConfig (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params)
    (pke : MKeyPkeScheme (VecR (ZMod params.q) params.n params.ℓ)
      (VecR (ZMod params.q) params.n params.ℓ)
      (MatR (ZMod params.q) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ)
      (PolyT params) (PolyT params) (Bytes 32))
    (hRound : ∀ A s, pke.keyCfg.roundProd A s = compressToR10 params (matVecMul (matTranspose A) s))
    (hEnc : ∀ A b s' m, pke.encrypt A b s' m =
      let ct := pkeEncryptFromNonce params ⟨A, b⟩ (codec.deserializeMsg m) s'
      (ct.vecBPrime, ct.cm))
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps params Ivk Css Epk AeadCt Plaintext Note)
    {M : ℕ} (divs : Fin M → Bytes params.divLen) (hdivs : Function.Injective divs)
    (jStar : Fin M) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    UnifiedConfig (kopisXiphosTypes params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod params.q) params.n params.ℓ)
      (MatR (ZMod params.q) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ)
      (VecR (ZMod params.p) params.n params.ℓ)
      (PolyT params) (PolyT params) M where
  cfg :=
    { alg := kopisXiphosAlg params codec H hyb
      pke := pke
      genMat := H.samplers.genMat
      genSecret := H.samplers.genSecret
      encodePk := kopisEncodePk params codec
      encodeCt := kopisEncodeCt params codec
      diversifiers := divs
      challengeIdx := jStar
      ivkC := ivkC
      epkStar := epkStar
      pt0 := pt0
      pt1 := pt1 }
  encodePk_roundProd := fun s rho => by
    change kopisEncodePk params codec rho (pke.keyCfg.roundProd (H.samplers.genMat rho) s) =
      codec.serializePk (compressToR10 params (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho)
    rw [hRound]; rfl
  encodeCt_encrypt := fun s rho r m => by
    change kopisEncodeCt params codec
        (pke.encrypt (H.samplers.genMat rho) (pke.keyCfg.roundProd (H.samplers.genMat rho) s)
          (H.samplers.genSecret r) m) =
      codec.serializeCt (pkeEncryptFromNonce params
        ⟨H.samplers.genMat (codec.deserializePk
          (codec.serializePk (compressToR10 params (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho))).2,
         (codec.deserializePk
          (codec.serializePk (compressToR10 params (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho))).1⟩
        (codec.deserializeMsg m) (H.samplers.genSecret r))
    rw [hEnc, hRound, codec.deserializePk_serializePk]; rfl
  diversifiers_injective := hdivs

/-- Concrete **Kopis-768 `UnifiedConfig`** at `M = 10 ^ 6` (using `cbdSecretPMF xiphos768Params`,
`kopis768Codec`, `kopisEncodePk`, and `kopisEncodeCt`). -/
noncomputable def kopis768UnifiedConfig (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    UnifiedConfig (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6) :=
  kopisUnifiedConfig xiphos768Params kopis768Codec H
    (kopisByteMsgPkeScheme xiphos768Params kopis768Codec
      (cbdSecretPMF xiphos768Params) (cbdSecretPMF xiphos768Params))
    (fun _ _ => rfl)
    (fun A b s' m => by
      dsimp only [kopisByteMsgPkeScheme, MKeyPkeScheme.encrypt, kopisMaskMsg, pkeEncryptFromNonce]
      exact congrArg (Prod.mk _) (compressToRT_sub_encodeMsgPoly _ _ _).symm)
    hyb divs hdivs jStar ivkC epkStar pt0 pt1

/-- Concrete **Kopis-1024 `UnifiedConfig`** at `M = 10 ^ 6` (using `cbdSecretPMF xiphos1024Params`,
`kopis1024Codec`, `kopisEncodePk`, and `kopisEncodeCt`). -/
noncomputable def kopis1024UnifiedConfig (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    UnifiedConfig (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6) :=
  kopisUnifiedConfig xiphos1024Params kopis1024Codec H
    (kopisByteMsgPkeScheme xiphos1024Params kopis1024Codec
      (cbdSecretPMF xiphos1024Params) (cbdSecretPMF xiphos1024Params))
    (fun _ _ => rfl)
    (fun A b s' m => by
      dsimp only [kopisByteMsgPkeScheme, MKeyPkeScheme.encrypt, kopisMaskMsg, pkeEncryptFromNonce]
      exact congrArg (Prod.mk _) (compressToRT_sub_encodeMsgPoly _ _ _).symm)
    hyb divs hdivs jStar ivkC epkStar pt0 pt1

/-- Concrete **Kopis-768 `HonestQromConfig`** at `M = 10 ^ 6, m = 256`. -/
noncomputable def kopis768HonestQromConfig (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    HonestQromConfig (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
      (10 ^ 6) 256 :=
  HonestQromConfig.ofUnifiedConfig
    (kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
    (kopisOracleCodec256 xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    epkStar pt0 pt1

/-- Concrete **Kopis-1024 `HonestQromConfig`** at `M = 10 ^ 6, m = 256`. -/
noncomputable def kopis1024HonestQromConfig (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    HonestQromConfig (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
      (10 ^ 6) 256 :=
  HonestQromConfig.ofUnifiedConfig
    (kopis1024UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
    (kopisOracleCodec256 xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    epkStar pt0 pt1

/-- Concrete **Kopis-768 `HonestMlwrBridge`** wired directly to `kopisByteMsgPkeScheme`,
`kopisEncodePk`, and `kopisEncodeCt` (Option 2: zero `invGenMat`). -/
noncomputable def kopis768HonestMlwrBridge (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    HonestMlwrBridge
      (Secret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (EncSecret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Matrix := MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Sample := VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (CtU := VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (CtMask := PolyT xiphos768Params)
      (CtTag := PolyT xiphos768Params)
      (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) where
  pke := kopisByteMsgPkeScheme xiphos768Params kopis768Codec
    (cbdSecretPMF xiphos768Params) (cbdSecretPMF xiphos768Params)
  genMat := H.samplers.genMat
  genSecret := H.samplers.genSecret
  encodePk := kopisEncodePk xiphos768Params kopis768Codec
  encodeCt := kopisEncodeCt xiphos768Params kopis768Codec
  secretEquiv := Equiv.refl _
  secretDist_eq := (PMF.map_id _).symm
  derivePk_eq_encodePk := fun _ _ => rfl
  encrypt_eq_pkeEncrypt := fun s rho r m => by
    change kopis768Codec.serializeCt
        (pkeEncryptFromNonce xiphos768Params
          ⟨H.samplers.genMat (kopis768Codec.deserializePk
              (kopis768Codec.serializePk
                (compressToR10 xiphos768Params
                    (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho))).2,
           (kopis768Codec.deserializePk
              (kopis768Codec.serializePk
                (compressToR10 xiphos768Params
                    (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho))).1⟩
          (kopis768Codec.deserializeMsg m) (H.samplers.genSecret r)) =
      kopis768Codec.serializeCt
        ⟨compressToR10 xiphos768Params (matVecMul (H.samplers.genMat rho) (H.samplers.genSecret r)),
         kopisMaskMsg xiphos768Params
           (compressToRT xiphos768Params
             (vecDot (compressToR10 xiphos768Params
                 (matVecMul (matTranspose (H.samplers.genMat rho)) s))
               (vecMap (castQP xiphos768Params) (H.samplers.genSecret r))))
           (kopis768Codec.deserializeMsg m)⟩
    rw [kopis768Codec.deserializePk_serializePk]
    exact congrArg kopis768Codec.serializeCt
      (congrArg (PkeCiphertext.mk _) (compressToRT_sub_encodeMsgPoly _ _ _))

/-- Concrete **Kopis-1024 `HonestMlwrBridge`** wired directly to `kopisByteMsgPkeScheme`,
`kopisEncodePk`, and `kopisEncodeCt` (Option 2: zero `invGenMat`). -/
noncomputable def kopis1024HonestMlwrBridge (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    HonestMlwrBridge
      (Secret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (EncSecret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Matrix := MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Sample := VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (CtU := VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (CtMask := PolyT xiphos1024Params)
      (CtTag := PolyT xiphos1024Params)
      (kopis1024HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) where
  pke := kopisByteMsgPkeScheme xiphos1024Params kopis1024Codec
    (cbdSecretPMF xiphos1024Params) (cbdSecretPMF xiphos1024Params)
  genMat := H.samplers.genMat
  genSecret := H.samplers.genSecret
  encodePk := kopisEncodePk xiphos1024Params kopis1024Codec
  encodeCt := kopisEncodeCt xiphos1024Params kopis1024Codec
  secretEquiv := Equiv.refl _
  secretDist_eq := (PMF.map_id _).symm
  derivePk_eq_encodePk := fun _ _ => rfl
  encrypt_eq_pkeEncrypt := fun s rho r m => by
    change kopis1024Codec.serializeCt
        (pkeEncryptFromNonce xiphos1024Params
          ⟨H.samplers.genMat (kopis1024Codec.deserializePk
              (kopis1024Codec.serializePk
                (compressToR10 xiphos1024Params
                    (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho))).2,
           (kopis1024Codec.deserializePk
              (kopis1024Codec.serializePk
                (compressToR10 xiphos1024Params
                    (matVecMul (matTranspose (H.samplers.genMat rho)) s), rho))).1⟩
          (kopis1024Codec.deserializeMsg m) (H.samplers.genSecret r)) =
      kopis1024Codec.serializeCt
        ⟨compressToR10 xiphos1024Params (matVecMul (H.samplers.genMat rho) (H.samplers.genSecret r)),
         kopisMaskMsg xiphos1024Params
           (compressToRT xiphos1024Params
             (vecDot (compressToR10 xiphos1024Params
                 (matVecMul (matTranspose (H.samplers.genMat rho)) s))
               (vecMap (castQP xiphos1024Params) (H.samplers.genSecret r))))
           (kopis1024Codec.deserializeMsg m)⟩
    rw [kopis1024Codec.deserializePk_serializePk]
    exact congrArg kopis1024Codec.serializeCt
      (congrArg (PkeCiphertext.mk _) (compressToRT_sub_encodeMsgPoly _ _ _))

/-- Direct instantiation of `xiphos_unified_rom_ind_cca2_u12_prob_le` on
`kopis768UnifiedConfig` (all structural bridge fields discharged concretely). -/
theorem kopis768_unified_rom_ind_cca2_u12_inst (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
        ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
          pkeMaxKeyDfr ucfg.cfg.alg s
            (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ pk m' ct, (uniform (Bytes 32)).toOuterMeasure
        {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ c, (uniform (Bytes 32)).toOuterMeasure
        {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
      (10 ^ 6)) :
    let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      let u12 : ℝ≥0∞ :=
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card (Bytes 32) +
        (A.qRO .H_FO : ℝ≥0∞) * δ_DFR +
        (A.qD : ℝ≥0∞) * (ε_aead +
          ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card (Bytes 32) +
          ((10 ^ 6 + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card (Bytes 32) +
          (A.qRO .H_FO : ℝ≥0∞) / Fintype.card (Bytes 32) + γ)
      7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A true)) +
      (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg (10 ^ 6)
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      2 * (game01FullErr (T := kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
            A.qRO A.qD +
        δ_DFR +
        (A.qD : ℝ≥0∞) * ε_aead +
        8 * u12 +
        7 * (((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card (Bytes 32)) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card (Bytes 32)) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card (Bytes 32) +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card (Bytes 32)) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card (Bytes 32)) +
        8 * ((A.qD : ℝ≥0∞) * γ) +
        (A.qRO .H_FO : ℝ≥0∞) * γ +
        13 * (((10 ^ 6).choose 2 : ℕ) / Fintype.card (Bytes 32)) +
        9 * (((10 ^ 6).choose 2 : ℕ) / Fintype.card (Bytes 32))) :=
  xiphos_unified_rom_ind_cca2_u12_prob_le
    (kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) hDFR hSpread hAead A

/-- Direct instantiation of `Xiphos.Capstones.xiphos768_unified_rom_capstone` on
`kopis768UnifiedConfig` (using `kopis768ByteMKeyPkeScheme`, `kopisEncodePk`, `kopisEncodeCt`,
and `cbdSecretPMF xiphos768Params`). -/
theorem kopis768_unified_rom_capstone_inst (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {γ ε_aead : ℝ≥0∞}
    (hDFR : let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∑' s : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ,
        cbdSecretPMF xiphos768Params s *
          ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
            pkeMaxKeyDfr ucfg.cfg.alg s
              (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
        ((2 : ℝ≥0∞) ^ 136)⁻¹)
    (hSpread : let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ pk m' ct, (uniform (Bytes 32)).toOuterMeasure
        {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ c, (uniform (Bytes 32)).toOuterMeasure
        {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
      (10 ^ 6)) {qH qD : ℕ} (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let ucfg := kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCapTotal ucfg A qH qD 136 γ ε_aead :=
  (Xiphos.Capstones.xiphos768_unified_rom_capstone
    (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (kopis768UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
    (fun _ _ => rfl)
    (fun _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ => rfl)
    hDFR hSpread hAead A hqRO hqD).2.1

/-- Direct instantiation of `Xiphos.Capstones.xiphos1024_unified_rom_capstone` on
`kopis1024UnifiedConfig` (using `kopis1024ByteMKeyPkeScheme`, `kopisEncodePk`, `kopisEncodeCt`,
and `cbdSecretPMF xiphos1024Params`). -/
theorem kopis1024_unified_rom_capstone_inst (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {γ ε_aead : ℝ≥0∞}
    (hDFR : let ucfg := kopis1024UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∑' s : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ,
        cbdSecretPMF xiphos1024Params s *
          ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
            pkeMaxKeyDfr ucfg.cfg.alg s
              (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤
        ((2 : ℝ≥0∞) ^ 165)⁻¹)
    (hSpread : let ucfg := kopis1024UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ pk m' ct, (uniform (Bytes 32)).toOuterMeasure
        {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : let ucfg := kopis1024UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ c, (uniform (Bytes 32)).toOuterMeasure
        {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
      (10 ^ 6)) {qH qD : ℕ} (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let ucfg := kopis1024UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCapTotal ucfg A qH qD 165 γ ε_aead :=
  (Xiphos.Capstones.xiphos1024_unified_rom_capstone
    (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (kopis1024UnifiedConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
    (fun _ _ => rfl)
    (fun _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ => rfl)
    hDFR hSpread hAead A hqRO hqD).2.1

/-- Direct instantiation of `honest_live_qrom_ind_cca2_u12_prob_le` on
`kopis768HonestQromConfig` and `kopis768HonestMlwrBridge`. -/
theorem kopis768_honest_live_qrom_inst (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Css] [Fintype Epk] [Fintype AeadCt] [Fintype Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {qD γ : ℕ} {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    [Fintype W] [DecidableEq W] [Fintype X_ext] [DecidableEq X_ext]
    [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    (A : InteractiveXiphosQAdv
      (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note) (10 ^ 6) 256 qD W)
    (msgEnum : List (Bytes 32)) (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (matchCap : ℕ)
    (hMatchCap : ∀ (smp : HonestSample (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note) 256)
      (hCt : Bytes xiphos768Params.ctSize → BitVec 256)
      (hPk : Bytes xiphos768Params.pkSize → BitVec 256)
      (hFO : LiveFoTbl (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note) 256)
      (q : DecapQuery (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)),
      q.ctX ≠ smp.challengeCt (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) →
      (simCandSsSet (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
        (fun j => (smp.pubKeys (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) j).2)
        hCt smp.hSs hPk hFO msgEnum q).card ≤ matchCap)
    (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) A msgEnum b)
    (hOwStep : ∀ b : Bool,
      |probHonestGame225 (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) A msgEnum b -
        probHonestGame25 (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) A msgEnum b| ≤
        liveOwStepBound (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
          (kopis768HonestMlwrBridge H hyb divs hdivs jStar ivkC epkStar pt0 pt1) A msgEnum b) :
    let cfg := kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let br := kopis768HonestMlwrBridge H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := γ) cfg A.qRO (cfg.challengePt b)
        (W12 b).intCtxtAdv (W12 b).εFresh (W12 b).ffpGame (W12 b).ffpAdv (W12 b).δInd
        (honestCtCollProb cfg A msgEnum b) (liveOwStepBound cfg br A msgEnum b) matchCap
        (samplerDistAdvantage br.genSecret br.pke.encSecretDist
          (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg (10 ^ 6)
          (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A msgEnum b)).toReal
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤ perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A msgEnum)).toReal :=
  honest_live_qrom_ind_cca2_u12_prob_le
    (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
    (kopis768HonestMlwrBridge H hyb divs hdivs jStar ivkC epkStar pt0 pt1)
    A msgEnum hqOwPos matchCap hMatchCap W12 hOwStep

/-! ## Section 2: Defeats C-1 Counterexample (`M = 1, qD = 0, Seed = BitVec 1`) -/

/-- Exact 1-bit `XiphosTypes` for the C-1 counterexample (`Seed = BitVec 1` partitioned into
`{0#1}` and `{1#1}` of equal probability `1 / 2`). -/
abbrev c1Types : XiphosTypes where
  Seed := BitVec 1
  Div := Unit
  Msg := BitVec 1
  CtHash := BitVec 1
  PkHash := BitVec 1
  SharedSecret := BitVec 1
  FoRand := BitVec 1
  Pk := BitVec 1
  Ct := BitVec 1
  ClassicalIvk := Unit
  ClassicalSS := Unit
  Epk := Unit
  AeadKey := BitVec 1
  AeadCt := Unit
  Plaintext := Unit
  Note := Unit
  SecretVec := Unit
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

/-- Deterministic algorithms for C-1: `derivePk _ rho := rho`, `pkSeed := id`, and perfectly
correct `pkeEncrypt _ _ msg := msg` / `pkeDecrypt _ ct := ct`. -/
def c1Alg : XiphosAlg c1Types where
  derivePk _ rho := rho
  pkSeed := id
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt _ _ msg := msg
  pkeDecrypt _ ct := ct
  kaAgree _ _ := ()
  aeadEncrypt _ _ := ()
  aeadDecrypt _ _ := some ()
  extractDiv _ := ()
  checkNote _ _ _ := some ()
  zeroDiv := ()

/-- Identity 1-bit bijective oracle codec for C-1. -/
def c1Codec : HonestOracleCodec c1Types 1 where
  toSeedEquiv := Equiv.refl _
  toCtHashEquiv := Equiv.refl _
  toSharedSecretEquiv := Equiv.refl _
  toPkHashEquiv := Equiv.refl _
  toFoRandEquiv := Equiv.refl _
  toAeadKeyEquiv := Equiv.refl _

/-- Concrete `HonestQromConfig` for C-1 (`M = 1, m = 1`). -/
noncomputable def c1Config : HonestQromConfig c1Types 1 1 where
  alg := c1Alg
  codec := c1Codec
  secretDist := PMF.pure ()
  diversifiers _ := ()
  diversifiers_injective := fun i j _ => Subsingleton.elim i j
  challengeIdx := ⟨0, Nat.zero_lt_one⟩
  ivkC := ()
  epkStar := ()
  pt0 := ()
  pt1 := ()

/-- Concrete `HonestMlwrBridge` for C-1. -/
noncomputable def c1MlwrBridge :
    HonestMlwrBridge (Secret := Unit) (EncSecret := BitVec 1) (Matrix := BitVec 1)
      (Sample := Unit) (CtU := Unit) (CtMask := BitVec 1) (CtTag := BitVec 1) c1Config where
  pke :=
    { keyCfg := { secretDist := PMF.pure (), roundProd := fun _ _ => () }
      encSecretDist := uniform (BitVec 1)
      encU := fun _ _ => ()
      encMask := fun _ _ => 0#1
      maskMsg := fun mask m => mask ^^^ m
      maskMsg_bijective := fun m => Function.bijective_iff_has_inverse.mpr
        ⟨fun x => x ^^^ m, fun x => by change (x ^^^ m) ^^^ m = x; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero],
         fun x => by change (x ^^^ m) ^^^ m = x; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩ }
  genMat := id
  genSecret := id
  encodePk rho _ := rho
  encodeCt p := p.2
  secretEquiv := Equiv.refl _
  secretDist_eq := (PMF.map_id _).symm
  derivePk_eq_encodePk := fun _ _ => rfl
  encrypt_eq_pkeEncrypt := fun _ _ _ msg => by
    change msg = 0#1 ^^^ msg
    rw [BitVec.zero_xor]

/-- Base register state for the C-1 adversary. -/
def c1InitReg : MultiReg (xiphosQDom c1Types) (fun _ => 1) Unit :=
  (fun i => match i with
    | .H_div => ((0#1, ()), 0#1)
    | .H_ct  => (0#1, 0#1)
    | .H_ss  => ((0#1, 0#1), 0#1)
    | .H_fb  => ((0#1, 0#1), 0#1)
    | .H_pk  => (0#1, 0#1)
    | .H_FO  => ((0#1, 0#1), 0#1)
    | .H_KDF => (((), (), 0#1), 0#1), ())

/-- The exact Fable/Astra/Carbon C-1 adversary (`M = 1, qD = 0`): accepts (`true`) iff
`pkSeed (pk_0) = 1#1` (i.e. `pkSeed (pk_0) ∈ Seed_1`). -/
noncomputable def c1Adv : InteractiveXiphosQAdv c1Types 1 1 0 Unit where
  sched _ := [.H_FO]
  initStateOf _ := QState.basis c1InitReg
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  queryExtractOf _ i := Fin.elim0 i
  outProjOf pv _ :=
    if c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1 then LinearMap.id else 0
  outProjOf_isProj pv _ := by
    by_cases h : c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1
    · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩

private theorem c1Adv_interactiveProb_eq_pv (pv : PublicView c1Types 1)
    (tbl : LiveTables c1Types 1) (O : Fin 0 → DecapQuery c1Types → U12Outcome Unit) :
    interactiveProb (c1Adv.toInteractiveQAlg pv) tbl O =
      if c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1 then (1 : ℝ) else 0 := by
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single Fin.elim0]
  · have hnorm : ‖branchStateAux (c1Adv.toInteractiveQAlg pv)
        tbl O 0 (le_refl 0) Fin.elim0‖ = 1 := by
      have hsq := sum_norm_sq_branchStateAux (c1Adv.toInteractiveQAlg pv)
        tbl O 0 (le_refl 0)
      rw [Finset.sum_eq_single Fin.elim0] at hsq
      · nlinarith [norm_nonneg (branchStateAux
          (c1Adv.toInteractiveQAlg pv) tbl O 0 (le_refl 0) Fin.elim0)]
      · intro qs _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    by_cases h : c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1
    · change measProb (if c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1
          then LinearMap.id else 0)
        (branchStateAux (c1Adv.toInteractiveQAlg pv) tbl O 0 (le_refl 0) Fin.elim0) =
        if c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1 then (1 : ℝ) else 0
      simp only [h, ↓reduceIte, measProb, LinearMap.id_apply, hnorm, one_pow]
    · change measProb (if c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1
          then LinearMap.id else 0)
        (branchStateAux (c1Adv.toInteractiveQAlg pv) tbl O 0 (le_refl 0) Fin.elim0) =
        if c1Alg.pkSeed (pv.pubKeys ⟨0, Nat.zero_lt_one⟩) = 1#1 then (1 : ℝ) else 0
      simp only [h, ↓reduceIte, measProb, LinearMap.zero_apply,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  · intro qs _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem c1Adv_interactiveProb_eq (smp : HonestSample c1Types 1) (b : Bool)
    (tbl : LiveTables c1Types 1) (O : Fin 0 → DecapQuery c1Types → U12Outcome Unit) :
    interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b)) tbl O =
      if smp.rhoOf () = 1#1 then (1 : ℝ) else 0 :=
  c1Adv_interactiveProb_eq_pv (honestView c1Config smp b) tbl O

private theorem c1_probHonestGame1_eq_fullAvg_ind (b : Bool) :
    probHonestGame1 c1Config c1Adv b =
      honestFullAvg c1Config (fun smp _ _ _ => if smp.rhoOf () = 1#1 then (1 : ℝ) else 0) := by
  unfold probHonestGame1 honestFullAvg honestSampleAvg
  refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c1Config smp).toReal * ·) ?_)
  unfold avgCtPkFo
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => c1Adv_interactiveProb_eq smp b _ _)

private theorem c1_probHonestGame1NoColl_eq_Game1 (b : Bool) :
    probHonestGame1NoColl c1Config c1Adv b = probHonestGame1 c1Config c1Adv b := by
  have h := honest_game1_to_noColl_prob_le c1Config c1Adv b
  have h0 : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) / (2 ^ 1 : ℝ) = 0 := by norm_num
  rw [h0] at h
  linarith [abs_nonpos_iff.mp h]

/-- **Exact C-1 Game 0 acceptance probability:** `probHonestGame0 c1Config c1Adv b = 1 / 2`. -/
theorem c1_probHonestGame0_eq_half (b : Bool) :
    probHonestGame0 c1Config c1Adv b = 1 / 2 := by
  have h01 : probHonestGame0 c1Config c1Adv b = probHonestGame1 c1Config c1Adv b := by
    unfold probHonestGame0 probHonestGame1 honestSampleAvg
    refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c1Config smp).toReal * ·) ?_)
    have hfb : ∀ (fbBits : c1Types.CtHash → BitVec 1) (z ms : c1Types.Seed),
        avgCtPkFo (fun hCt hPk hFO =>
          interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b))
            (smp.honestGame0Tables c1Config ms z fbBits hCt hPk hFO)
            (fun _ => honestRealDecapOracle c1Config smp b ms z fbBits hCt hPk hFO)) =
        if smp.rhoOf () = 1#1 then (1 : ℝ) else 0 := fun _ _ _ => by
      simp_rw [c1Adv_interactiveProb_eq smp b]; exact avgCtPkFo_const_eq _
    have h1r : avgCtPkFo (fun hCt hPk hFO =>
          interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b))
            (smp.honestGame1Tables c1Config hCt hPk hFO)
            (fun _ => honestDecapOracle c1Config smp b hCt hPk hFO)) =
        if smp.rhoOf () = 1#1 then (1 : ℝ) else 0 := by
      simp_rw [c1Adv_interactiveProb_eq smp b]; exact avgCtPkFo_const_eq _
    simp_rw [hfb, h1r, avg_const_eq]
  rw [h01, c1_probHonestGame1_eq_fullAvg_ind b]
  let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
      (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
    if smp.rhoOf () = 1#1 then 1 else 0
  have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
  have h1tsum := honestFullAvg_eq_tsum c1Config F hF
  rw [h1tsum]
  rw [show (∑' p, (honestFullDist c1Config p).toReal * F p.1 p.2.1 p.2.2.1 p.2.2.2) =
      (((honestFullDist c1Config).bind fun p => bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]]
  unfold honestFullDist honestSampleDist c1Config
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind, F]
  have hdrop_all : ∀ rhoOf : Unit → BitVec 1,
      ((uniform (BitVec 1)).bind fun _ =>
        (uniform (BitVec 1)).bind fun _ =>
        (uniform (BitVec 1)).bind fun _ =>
        (uniform (BitVec 1)).bind fun _ =>
        (uniform (c1Types.Seed × c1Types.Div → BitVec 1)).bind fun _ =>
        (uniform (c1Types.Msg × c1Types.CtHash → BitVec 1)).bind fun _ =>
        (uniform (c1Types.Seed × c1Types.CtHash → BitVec 1)).bind fun _ =>
        (uniform (c1Types.ClassicalSS × c1Types.Epk × c1Types.SharedSecret → BitVec 1)).bind fun _ =>
        (uniform (c1Types.Ct → BitVec 1)).bind fun _ =>
        (uniform (c1Types.Pk → BitVec 1)).bind fun _ =>
        (uniform (c1Types.Msg × c1Types.PkHash → BitVec 1)).bind fun _ =>
          bernoulliPMF (if rhoOf () = 1#1 then (1 : ℝ) else 0)
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
      bernoulliPMF (if rhoOf () = 1#1 then (1 : ℝ) else 0)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := fun rhoOf => by
    simp only [pmf_bind_drop]
  change ((((uniform (Unit → BitVec 1)).bind fun rhoOf =>
      (uniform (BitVec 1)).bind fun _ =>
      (uniform (BitVec 1)).bind fun _ =>
      (uniform (BitVec 1)).bind fun _ =>
      (uniform (BitVec 1)).bind fun _ =>
      (uniform (c1Types.Seed × c1Types.Div → BitVec 1)).bind fun _ =>
      (uniform (c1Types.Msg × c1Types.CtHash → BitVec 1)).bind fun _ =>
      (uniform (c1Types.Seed × c1Types.CtHash → BitVec 1)).bind fun _ =>
      (uniform (c1Types.ClassicalSS × c1Types.Epk × c1Types.SharedSecret → BitVec 1)).bind fun _ =>
      (uniform (c1Types.Ct → BitVec 1)).bind fun _ =>
      (uniform (c1Types.Pk → BitVec 1)).bind fun _ =>
      (uniform (c1Types.Msg × c1Types.PkHash → BitVec 1)).bind fun _ =>
        bernoulliPMF (if rhoOf () = 1#1 then (1 : ℝ) else 0)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal) = 1 / 2
  simp_rw [hdrop_all]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun _ => by split_ifs <;> norm_num)]
  have hcard : Fintype.card (Unit → BitVec 1) = 2 := by
    rw [Fintype.card_fun, Fintype.card_unit, pow_one, card_bitVec_eq 1]; norm_num
  have hsum : (∑ rhoOf : Unit → BitVec 1, if rhoOf () = 1#1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (fun _ => 1#1)]
    · rw [ite_eq_left rfl]
    · intro g _ hne; exact ite_eq_right fun h => hne (funext fun _ => h)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [show (∑ x : Unit → BitVec 1, ((uniform (Unit → BitVec 1)) x).toReal *
      (if x () = 1#1 then (1 : ℝ) else 0)) =
      (∑ x : Unit → BitVec 1, ((2 : ℝ)⁻¹ * (if x () = 1#1 then (1 : ℝ) else 0))) by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]; norm_num]
  rw [← Finset.mul_sum, hsum]
  norm_num

private theorem c1_bernoulli_eq_ite {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF α) (r : Unit → BitVec 1)
    (f : α → HonestSample c1Types 1 × (c1Types.Ct → BitVec 1) ×
      (c1Types.Pk → BitVec 1) × LiveFoTbl c1Types 1)
    (hr : ∀ a, (f a).1.rhoOf = r) :
    (((μ.map f).bind fun p =>
      bernoulliPMF (if p.1.rhoOf () = 1#1 then (1 : ℝ) else 0)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
      if r () = 1#1 then (1 : ℝ) else 0 := by
  rw [PMF.map, PMF.bind_bind]
  simp_rw [Function.comp_apply, PMF.pure_bind]
  rw [pmfBind_bernoulli_true_toReal _ _ (fun _ => by split_ifs <;> norm_num)]
  simp_rw [hr, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private theorem c1_probHonestGame1_eq_half (b : Bool) :
    probHonestGame1 c1Config c1Adv b = 1 / 2 := by
  have h01 : probHonestGame0 c1Config c1Adv b = probHonestGame1 c1Config c1Adv b := by
    unfold probHonestGame0 probHonestGame1 honestSampleAvg
    refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c1Config smp).toReal * ·) ?_)
    have hfb : ∀ (fbBits : c1Types.CtHash → BitVec 1) (z ms : c1Types.Seed),
        avgCtPkFo (fun hCt hPk hFO =>
          interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b))
            (smp.honestGame0Tables c1Config ms z fbBits hCt hPk hFO)
            (fun _ => honestRealDecapOracle c1Config smp b ms z fbBits hCt hPk hFO)) =
        if smp.rhoOf () = 1#1 then (1 : ℝ) else 0 := fun _ _ _ => by
      simp_rw [c1Adv_interactiveProb_eq smp b]; exact avgCtPkFo_const_eq _
    have h1r : avgCtPkFo (fun hCt hPk hFO =>
          interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b))
            (smp.honestGame1Tables c1Config hCt hPk hFO)
            (fun _ => honestDecapOracle c1Config smp b hCt hPk hFO)) =
        if smp.rhoOf () = 1#1 then (1 : ℝ) else 0 := by
      simp_rw [c1Adv_interactiveProb_eq smp b]; exact avgCtPkFo_const_eq _
    simp_rw [hfb, h1r, avg_const_eq]
  rw [← h01, c1_probHonestGame0_eq_half]

/-- Trivial 0-query `H_KDF` algorithm for `c1Hop12Witness`. -/
noncomputable def c1KdfAlg : LiveKdfQAlg c1Types 1 (c1Adv.qRO .H_KDF) Unit :=
  QAlg.trivial ((), (), 0#1) 0#1 () (c1Adv.qRO .H_KDF)

/-- Concrete `LiveHop12Witness` for the C-1 counterexample (`M = 1, qD = 0`), with **every**
intermediate probability equal to `1 / 2` over the full outer expectation (zero fixed-view
collapse). -/
noncomputable def c1Hop12Witness (b : Bool) :
    LiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (PubData := Unit) (SecData := Unit) (State_ffp := Bool) (Z_int := Unit)
      (γ := 1) c1Config c1Adv [0#1, 1#1] b where
  probNoUnpub := probHonestGame1NoColl c1Config c1Adv b
  probKdfGuard := probHonestGame1NoColl c1Config c1Adv b
  probSameGuard := probHonestGame1NoColl c1Config c1Adv b
  probGuarded := probHonestGame1NoColl c1Config c1Adv b
  probExtracted := probHonestGame1NoColl c1Config c1Adv b
  pDiv := 0
  pPkFiber := 0
  pRhoColl := 0
  pPkhColl := 0
  pSpread := 0
  hUnpubEq := by simp
  hUnpubDiv := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  hUnpubPkFiber := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  hUnpubColl := by norm_num
  hUnpubSpread := by positivity
  kdfAlg := fun _ => c1KdfAlg
  kdfG := fun _ _ _ => 0#1
  kdfH := fun _ _ => 0#1
  kdfAgree := fun _ _ _ _ => rfl
  kdfProj := fun ctx => if ctx.rhoOf () = 1#1 then LinearMap.id else 0
  kdfProj_isProj := fun ctx => by
    by_cases h : ctx.rhoOf () = 1#1
    · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩
  hKdfStart := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoSsDist c1Config) _
        (honestFullDist_eq_ctxNoSs_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoSsDist c1Config ctx).toReal * ·) ?_)
    have hmp : ∀ (H : LiveKdfTbl c1Types 1),
        measProb (if ctx.rhoOf () = 1#1 then LinearMap.id else 0) (runQAlgBitVec c1KdfAlg H) =
          if ctx.rhoOf () = 1#1 then (1 : ℝ) else 0 := fun H => by
      have hnorm : ‖runQAlgBitVec c1KdfAlg H‖ = 1 :=
        norm_runQAlgWith c1KdfAlg (bitVecXorOracle_isUnitary H)
      by_cases h : ctx.rhoOf () = 1#1
      · simp only [h, ↓reduceIte, measProb, LinearMap.id_apply, hnorm, one_pow]
      · simp only [h, ↓reduceIte, measProb, LinearMap.zero_apply, norm_zero,
          zero_pow (by norm_num : 2 ≠ 0)]
    rw [c1_bernoulli_eq_ite (uniform (BitVec 1)) ctx.rhoOf _ fun _ => rfl]
    simp_rw [hmp]
    exact (avg_const_eq _).symm
  hKdfEnd := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoSsDist c1Config) _
        (honestFullDist_eq_ctxNoSs_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoSsDist c1Config ctx).toReal * ·) ?_)
    have hnorm : ‖runQAlgBitVec c1KdfAlg (fun _ => 0#1)‖ = 1 :=
      norm_runQAlgWith c1KdfAlg (bitVecXorOracle_isUnitary _)
    rw [c1_bernoulli_eq_ite (uniform (BitVec 1)) ctx.rhoOf _ fun _ => rfl]
    by_cases h : ctx.rhoOf () = 1#1
    · rw [ite_eq_left h, ite_eq_left h, measProb, LinearMap.id_apply, hnorm, one_pow]
    · rw [ite_eq_right h, ite_eq_right h, measProb, LinearMap.zero_apply, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
  intOtherDecap := fun _ _ => .botStage1
  intRealDecap := fun _ _ _ => .botStage1
  hSameAgree := fun _ _ _ _ => by unfold guardSameEpkOracle; split_ifs <;> rfl
  hSameStart := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoKDist c1Config) _
        (honestFullDist_eq_ctxNoK_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoKDist c1Config ctx).toReal * ·) ?_)
    rw [c1_bernoulli_eq_ite (uniform (BitVec 1)) ctx.rhoOf _ fun _ => rfl]
    symm
    refine (congrArg (· / (Fintype.card c1Types.AeadKey : ℝ))
      (Finset.sum_congr rfl fun kStar _ => by
        dsimp only
        rw [c1Adv_interactiveProb_eq_pv]; rfl)).trans (avg_const_eq _)
  hSameEnd := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoKDist c1Config) _
        (honestFullDist_eq_ctxNoK_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoKDist c1Config ctx).toReal * ·) ?_)
    rw [c1_bernoulli_eq_ite (uniform (BitVec 1)) ctx.rhoOf _ fun _ => rfl]
    symm
    refine (congrArg (· / (Fintype.card c1Types.AeadKey : ℝ))
      (Finset.sum_congr rfl fun kStar _ => by
        dsimp only
        rw [c1Adv_interactiveProb_eq_pv]; rfl)).trans (avg_const_eq _)
  εFresh := 1
  hFresh := fun c => le_of_eq (by
    unfold aeadFreshAcceptProb
    have hp : (0 : ℝ) < @Fintype.card c1Types.AeadKey c1Types.fintypeAeadKey :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ c1Types.fintypeAeadKey c1Types.nonemptyAeadKey)
    have hfilt : ((@Finset.univ c1Types.AeadKey c1Types.fintypeAeadKey).filter
        fun k => (c1Config.alg.aeadDecrypt k c).isSome) =
        @Finset.univ c1Types.AeadKey c1Types.fintypeAeadKey := by
      ext k; simp [c1Config, c1Alg]
    rw [hfilt, Finset.card_univ, div_self hp.ne'])
  diffOtherDecap := fun _ _ => .botStage1
  diffRealDecap := fun _ _ _ => .botStage1
  hDiffAgree := fun _ _ _ _ => by unfold guardDiffEpkOracle; split_ifs <;> rfl
  hDiffStart := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoKdfDist c1Config) _
        (honestFullDist_eq_ctxNoKdf_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoKdfDist c1Config ctx).toReal * ·) ?_)
    rw [c1_bernoulli_eq_ite (uniform (LiveKdfTbl c1Types 1)) ctx.rhoOf _ fun _ => rfl]
    simp_rw [c1Adv_interactiveProb_eq (ctx.withKdf (fun _ => 0#1)) b]
    exact (avg_const_eq _).symm
  hDiffEnd := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoKdfDist c1Config) _
        (honestFullDist_eq_ctxNoKdf_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoKdfDist c1Config ctx).toReal * ·) ?_)
    have hstep := c1Adv_interactiveProb_eq (ctx.withKdf (fun _ => 0#1)) b
      ((ctx.withKdf (fun _ => 0#1)).honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
      (fun _ => guardDiffEpkOracle (honestView c1Config (ctx.withKdf (fun _ => 0#1)) b).challenge
        (fun _ => .botStage1))
    rw [c1_bernoulli_eq_ite (uniform (LiveKdfTbl c1Types 1)) ctx.rhoOf _ fun _ => rfl]
    exact hstep.symm
  extSpecs := Fin.elim0
  extFinalSteps := []
  extProj := LinearMap.id
  extInit := (Real.sqrt 2 : ℂ)⁻¹ •
    @QState.basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1)
      (Classical.decEq _)
      ((), 0#1, ((), fun _ => none), fun _ => none)
  extInit_norm := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      @QState.norm_basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1) _
        (Classical.decEq _),
      mul_one]
    exact inv_le_one_of_one_le₀ (by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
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
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_half]
    simp only [hybridDiag, runHybrid, runHybridRange, runSuffixSteps,
      LinearMap.id_apply, measProb, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2),
      @QState.norm_basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1) _
        (Classical.decEq _),
      mul_one, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  hExtEnd := by
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_half]
    simp only [hybridRecord, runHybrid, runHybridRange, runSuffixSteps,
      LinearMap.id_apply, measProb, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2),
      @QState.norm_basis (Unit × BitVec 1 × (Unit × PrivateRecord Unit 0) × DB Unit 1) _
        (Classical.decEq _),
      mul_one, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  ffpChain :=
    { init := (Real.sqrt 2 : ℂ)⁻¹ • (QState.basis true + QState.basis false)
      init_norm_le := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hsq : ‖QState.basis true + QState.basis false‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp [QState.basis]; norm_num
        have hnorm : ‖QState.basis true + QState.basis false‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq]
        rw [hnorm, inv_mul_cancel₀ (by positivity)]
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
  ffpGame :=
    { corrDist := FinDist.uniform (Unit × Unit)
      indDist := FinDist.uniform (Unit × Unit)
      failCheck := fun _ _ _ => false }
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
        have hc : mFfpNgCheckProj
            ({ corrDist := FinDist.uniform (Unit × Unit)
               indDist := FinDist.uniform (Unit × Unit)
               failCheck := fun _ _ _ => false } : MFfpNgGame Unit Unit (Fin 1) (BitVec 1) (BitVec 1))
            (fun _ => none) ps.1 ps.2 (QState.basis true) = 0 := by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        change (FinDist.uniform (Unit × Unit)).w ps *
          measProb (mFfpNgCheckProj _ (fun _ => none) ps.1 ps.2) (QState.basis true) = 0
        simp [measProb, hc] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    rw [Fin.sum_univ_one]
    have hzero : ∀ ps : Unit × Unit,
        measProb (mFfpNgCheckProj
          ({ corrDist := FinDist.uniform (Unit × Unit)
             indDist := FinDist.uniform (Unit × Unit)
             failCheck := fun _ _ _ => false } : MFfpNgGame Unit Unit (Fin 1) (BitVec 1) (BitVec 1))
          (fun _ => none) ps.1 ps.2) (QState.basis true) = 0 := fun ps => by
      unfold mFfpNgCheckProj measProb
      have hc : coordProj {s : Bool | mFfpNgFailOpt
          ({ corrDist := FinDist.uniform (Unit × Unit)
             indDist := FinDist.uniform (Unit × Unit)
             failCheck := fun _ _ _ => false } : MFfpNgGame Unit Unit (Fin 1) (BitVec 1) (BitVec 1))
          ps.1 ps.2 none = true} (QState.basis true) = 0 := by
        ext s; simp [coordProj_apply, mFfpNgFailOpt]
      rw [hc, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < (0 : ℕ) + 1)).mpr ?_
    rw [zero_mul]
    exact le_of_eq (by
      refine Finset.sum_eq_zero fun x _ => ?_
      change (FinDist.uniform (Unit × Unit)).w x *
        measProb (mFfpNgCheckProj _ (fun _ => none) x.1 x.2) (QState.basis true) = 0
      rw [hzero x, mul_zero])
  hFfpStart := by
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_half]
    simp only [RecordedHybridChain.hybridProb, RecordedHybridChain.hybridStateAt,
      RecordedHybridChain.realTailFrom, Fin.val_zero, Nat.lt_irrefl, ↓reduceDIte,
      RecordedHybridChain.simStateBeforeAux, LinearMap.id_apply, measProb,
      EuclideanSpace.norm_sq_eq, Fintype.sum_bool, coordProj_apply, QState.basis]
    norm_num
  hFfpEnd := by
    rw [← honest_live_qrom_zero_rounds_eq c1Config c1Adv [0#1, 1#1] b, c1_probHonestGame1_eq_half]
    simp only [RecordedHybridChain.hybridProb, RecordedHybridChain.hybridStateAt,
      RecordedHybridChain.realTailFrom, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte,
      RecordedHybridChain.simStateBeforeAux, LinearMap.id_apply, measProb,
      EuclideanSpace.norm_sq_eq, Fintype.sum_bool, coordProj_apply, QState.basis]
    norm_num

/-- **Defeats C-1:** direct instantiation of `live_hop12_zero_residual_prob_le` on the exact
Fable/Astra/Carbon C-1 adversary (`M = 1, qD = 0, Seed = BitVec 1`, acceptance prob `1 / 2`). -/
theorem c1_live_hop12_inst (b : Bool) :
    |probHonestGame1 c1Config c1Adv b - probHonestGame2 c1Config c1Adv [0#1, 1#1] b| ≤
      liveHop12Bound (γ := 1) c1Config c1Adv.qRO (c1Config.challengePt b)
        (c1Hop12Witness b).intCtxtAdv (c1Hop12Witness b).εFresh
        (c1Hop12Witness b).ffpGame (c1Hop12Witness b).ffpAdv (c1Hop12Witness b).δInd :=
  live_hop12_zero_residual_prob_le c1Config c1Adv [0#1, 1#1] b (c1Hop12Witness b)

/-- **Defeats C-1 (end-to-end headline QROM theorem):** direct instantiation of
`honest_live_qrom_ind_cca2_u12_prob_le` on the exact C-1 adversary with ZERO fixed-view
collapse. -/
theorem c1_honest_live_qrom_inst :
    let cfg := c1Config
    let br := c1MlwrBridge
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := 1) cfg c1Adv.qRO (cfg.challengePt b)
        (c1Hop12Witness b).intCtxtAdv (c1Hop12Witness b).εFresh
        (c1Hop12Witness b).ffpGame (c1Hop12Witness b).ffpAdv (c1Hop12Witness b).δInd
        (honestCtCollProb cfg c1Adv [0#1, 1#1] b)
        (liveOwStepBound cfg br c1Adv [0#1, 1#1] b) 1
        (samplerDistAdvantage br.genSecret br.pke.encSecretDist
          (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt c1Adv [0#1, 1#1] b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg 1
          (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt c1Adv [0#1, 1#1] b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt c1Adv [0#1, 1#1] b)).toReal
    |probHonestGame0 cfg c1Adv false - probHonestGame0 cfg c1Adv true| ≤ perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt c1Adv [0#1, 1#1])).toReal :=
  honest_live_qrom_ind_cca2_u12_prob_le c1Config c1MlwrBridge c1Adv [0#1, 1#1]
    (by decide) 1
    (fun smp hCt _ hFO q _ => by
      unfold simCandSsSet
      refine le_trans (List.toFinset_card_le _) ?_
      have hcases : q.ctX = 0#1 ∨ q.ctX = 1#1 := by
        cases h : q.ctX.toFin with
        | mk val isLt =>
          rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
          · left; exact BitVec.eq_of_toFin_eq (by simpa using h)
          · right; exact BitVec.eq_of_toFin_eq (by simpa using h)
      rcases hcases with h0 | h1
      · simp [c1Config, c1Alg, c1Codec, List.finRange_succ, h0]
      · simp [c1Config, c1Alg, c1Codec, List.finRange_succ, h1])
    c1Hop12Witness
    (fun b => by
      have h225 : probHonestGame225 c1Config c1Adv [0#1, 1#1] b = 1 / 2 := by
        unfold probHonestGame225 honestFullAvg
        rw [← c1_probHonestGame1_eq_half b, c1_probHonestGame1_eq_fullAvg_ind b]
        unfold honestFullAvg honestSampleAvg
        refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c1Config smp).toReal * ·) ?_)
        simp_rw [c1Adv_interactiveProb_eq smp b]
      have h25 : probHonestGame25 c1Config c1Adv [0#1, 1#1] b = 1 / 2 := by
        unfold probHonestGame25 honestFullAvg
        rw [← c1_probHonestGame1_eq_half b, c1_probHonestGame1_eq_fullAvg_ind b]
        unfold honestFullAvg honestSampleAvg
        refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c1Config smp).toReal * ·) ?_)
        simp_rw [c1Adv_interactiveProb_eq smp b]
      rw [h225, h25, sub_self, abs_zero]
      exact tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-! ## Section 3: Defeats C-2 Counterexample (`M = 1, m = 1, q_KDF = 0, q_D = 1`) -/

/-- Exact 1-bit `XiphosTypes` for the C-2 counterexample (`M = 1, m = 1, q_KDF = 0, q_D = 1`).
Uses `AeadCt := BitVec 1 × Bool`, `Plaintext := Bool`, `Note := Bool` so a non-challenge
decryption query genuinely tests whether `liveSimOracleFull` hits `programHKdf` vs `hKdf`. -/
abbrev c2Types : XiphosTypes where
  Seed := BitVec 1
  Div := Unit
  Msg := BitVec 1
  CtHash := BitVec 1
  PkHash := BitVec 1
  SharedSecret := BitVec 1
  FoRand := BitVec 1
  Pk := BitVec 1
  Ct := BitVec 1
  ClassicalIvk := Unit
  ClassicalSS := Unit
  Epk := Unit
  AeadKey := BitVec 1
  AeadCt := BitVec 1 × Bool
  Plaintext := Bool
  Note := Bool
  SecretVec := Unit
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

/-- Deterministic algorithms for C-2: `aeadEncrypt k pt := (k, pt)` and
`aeadDecrypt k (k', pt) := if k = k' then some pt else none`. -/
def c2Alg : XiphosAlg c2Types where
  derivePk _ rho := rho
  pkSeed := id
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt _ _ msg := msg
  pkeDecrypt _ ct := ct
  kaAgree _ _ := ()
  aeadEncrypt k pt := (k, pt)
  aeadDecrypt k c := if k = c.1 then some c.2 else none
  extractDiv _ := ()
  checkNote _ _ pt := some pt
  zeroDiv := ()

/-- Identity 1-bit bijective oracle codec for C-2. -/
def c2Codec : HonestOracleCodec c2Types 1 where
  toSeedEquiv := Equiv.refl _
  toCtHashEquiv := Equiv.refl _
  toSharedSecretEquiv := Equiv.refl _
  toPkHashEquiv := Equiv.refl _
  toFoRandEquiv := Equiv.refl _
  toAeadKeyEquiv := Equiv.refl _

/-- Concrete `HonestQromConfig` for C-2 (`M = 1, m = 1`). -/
noncomputable def c2Config : HonestQromConfig c2Types 1 1 where
  alg := c2Alg
  codec := c2Codec
  secretDist := PMF.pure ()
  diversifiers _ := ()
  diversifiers_injective := fun i j _ => Subsingleton.elim i j
  challengeIdx := ⟨0, Nat.zero_lt_one⟩
  ivkC := ()
  epkStar := ()
  pt0 := false
  pt1 := true

/-- Concrete `HonestMlwrBridge` for C-2. -/
noncomputable def c2MlwrBridge :
    HonestMlwrBridge (Secret := Unit) (EncSecret := BitVec 1) (Matrix := BitVec 1)
      (Sample := Unit) (CtU := Unit) (CtMask := BitVec 1) (CtTag := BitVec 1) c2Config where
  pke :=
    { keyCfg := { secretDist := PMF.pure (), roundProd := fun _ _ => () }
      encSecretDist := uniform (BitVec 1)
      encU := fun _ _ => ()
      encMask := fun _ _ => 0#1
      maskMsg := fun mask m => mask ^^^ m
      maskMsg_bijective := fun m => Function.bijective_iff_has_inverse.mpr
        ⟨fun x => x ^^^ m, fun x => by change (x ^^^ m) ^^^ m = x; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero],
         fun x => by change (x ^^^ m) ^^^ m = x; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩ }
  genMat := id
  genSecret := id
  encodePk rho _ := rho
  encodeCt p := p.2
  secretEquiv := Equiv.refl _
  secretDist_eq := (PMF.map_id _).symm
  derivePk_eq_encodePk := fun _ _ => rfl
  encrypt_eq_pkeEncrypt := fun _ _ _ msg => by
    change msg = 0#1 ^^^ msg
    rw [BitVec.zero_xor]

/-- Base register state for the C-2 adversary. -/
def c2InitReg : MultiReg (xiphosQDom c2Types) (fun _ => 1) Unit :=
  (fun i => match i with
    | .H_div => ((0#1, ()), 0#1)
    | .H_ct  => (0#1, 0#1)
    | .H_ss  => ((0#1, 0#1), 0#1)
    | .H_fb  => ((0#1, 0#1), 0#1)
    | .H_pk  => (0#1, 0#1)
    | .H_FO  => ((0#1, 0#1), 0#1)
    | .H_KDF => (((), (), 0#1), 0#1), ())

/-- The exact Astra/Carbon C-2 adversary: `q_KDF = 0` (`sched _ := []`), `q_D = 1`, submits the
non-challenge decryption query `⟨(), pv.challenge.aeadCt, pv.challenge.ctX ^^^ 1#1⟩` and accepts
iff `liveSimOracleFull` returns `.note true`. -/
noncomputable def c2Adv : InteractiveXiphosQAdv c2Types 1 1 1 Unit where
  sched _ := []
  initStateOf _ := QState.basis c2InitReg
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  queryExtractOf pv _ _ := ⟨(), pv.challenge.aeadCt, pv.challenge.ctX ^^^ 1#1⟩
  outProjOf _ τ := if (τ ⟨0, Nat.zero_lt_one⟩).2 = .note true then LinearMap.id else 0
  outProjOf_isProj _ τ := by
    by_cases h : (τ ⟨0, Nat.zero_lt_one⟩).2 = .note true
    · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨by ext ψ x; simp, fun _ _ => by simp⟩

/-- `c2Adv` makes **zero** quantum `H_KDF` queries (`q_KDF = 0`). -/
theorem c2_q_kdf_eq_zero : c2Adv.qRO .H_KDF = 0 := rfl

/-- Exact candidate cap for C-2: with `msgEnum = [0#1, 1#1]`, `pkeEncrypt r pk msg = msg` matches
at most `1` message per ciphertext, so `matchCap = 1`. -/
theorem c2_simCandSsSet_card_le (smp : HonestSample c2Types 1)
    (hCt : c2Types.Ct → BitVec 1) (hPk : c2Types.Pk → BitVec 1) (hFO : LiveFoTbl c2Types 1)
    (q : DecapQuery c2Types) (_hct : q.ctX ≠ smp.challengeCt c2Config) :
    (simCandSsSet c2Config (fun j => (smp.pubKeys c2Config j).2) hCt smp.hSs hPk hFO
      [0#1, 1#1] q).card ≤ 1 := by
  unfold simCandSsSet
  refine le_trans (List.toFinset_card_le _) ?_
  have hlen : (([0#1, 1#1] : List (BitVec 1)).filterMap fun msg =>
      if msg = q.ctX then some (smp.hSs (msg, hCt q.ctX)) else none).length ≤ 1 := by
    have : q.ctX = 0#1 ∨ q.ctX = 1#1 := by
      cases h : q.ctX.toFin with
      | mk val isLt =>
        rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
        · left; exact BitVec.eq_of_toFin_eq (by simpa using h)
        · right; exact BitVec.eq_of_toFin_eq (by simpa using h)
    rcases this with h0 | h1
    · simp [h0]
    · simp [h1]
  simpa [c2Config, c2Alg, c2Codec, List.finRange_succ] using hlen

/-- **Defeats C-2 (Hop 2.5 → 2.75):** instantiates `live_game25_to_game275_prob_le` on the exact
1-bit model (`M = 1, m = 1, q_KDF = 0, q_D = 1, matchCap = 1`), yielding the honest consistent
bound `1 / 2` (never `0`!). -/
theorem c2_live_game25_to_game275_inst (b : Bool) :
    |probHonestGame25 c2Config c2Adv [0#1, 1#1] b -
      probHonestGame275 c2Config c2Adv [0#1, 1#1] b| ≤ 1 / 2 := by
  have h := live_game25_to_game275_prob_le c2Config c2Adv [0#1, 1#1] b 1 c2_simCandSsSet_card_le
  rw [c2_q_kdf_eq_zero] at h
  exact h.trans_eq (by norm_num)

/-- **Defeats C-2 (Hop 2.75 → 3):** instantiates `live_game275_to_game3_prob_le` cleanly with
`q_KDF = 0` (exact bound `0` because `liveSimOracleFull` uses unprogrammed `hKdf` in both). -/
theorem c2_live_game275_to_game3_inst (b : Bool) :
    |probHonestGame275 c2Config c2Adv [0#1, 1#1] b -
      probHonestGame3 c2Config c2Adv [0#1, 1#1] b| = 0 := by
  have h := live_game275_to_game3_prob_le c2Config c2Adv [0#1, 1#1] b
  rw [c2_q_kdf_eq_zero] at h
  exact le_antisymm (h.trans_eq (by norm_num)) (abs_nonneg _)

/-- **Defeats C-2 (Game 3 MLWR bridge):** instantiates `probHonestGame3_eq_game3Gen` on `c2Config`,
`c2MlwrBridge`, and `c2Adv` with zero hypothesis contradiction. -/
theorem c2_probHonestGame3_eq_game3Gen_inst (b : Bool) :
    probHonestGame3 c2Config c2Adv [0#1, 1#1] b =
      probHonestGame3Gen c2Config c2MlwrBridge.pke c2MlwrBridge.genMat c2MlwrBridge.genSecret
        c2MlwrBridge.encodePk c2MlwrBridge.encodeCt c2Adv [0#1, 1#1] b :=
  probHonestGame3_eq_game3Gen c2Config c2MlwrBridge c2Adv [0#1, 1#1] b

/-! ## Section 4: Classical ROM single-`matSeed` Game 0 + weak-key / key-averaged DFR -/

/-- Concrete finite `XiphosTypes` for the weak-key vs. key-averaged HHK17 DFR witness. -/
abbrev romWeakTypes : XiphosTypes where
  Seed := Bool
  Div := Unit
  Msg := Bool
  CtHash := Bool
  PkHash := Bool
  SharedSecret := Bool
  FoRand := Bool
  Pk := Bool
  Ct := Bool
  ClassicalIvk := Unit
  ClassicalSS := Unit
  Epk := Unit
  AeadKey := Bool
  AeadCt := Bool
  Plaintext := Bool
  Note := Bool
  SecretVec := Bool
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

/-- Weak-key algorithm bundle: `s = false` decrypts with **0%** failure rate; `s = true`
(a weak key chosen with probability `1 / 2`) decrypts with **100%** failure rate! -/
def romWeakAlg : XiphosAlg romWeakTypes where
  derivePk _ rho := rho
  pkSeed := id
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt _ _ m := m
  pkeDecrypt s ct := if s then !ct else ct
  kaAgree _ _ := ()
  aeadEncrypt k pt := xor k pt
  aeadDecrypt k c := some (xor k c)
  extractDiv _ := ()
  checkNote _ _ pt := some pt
  zeroDiv := ()

/-- Concrete single-`matSeed` `UnifiedConfig` with uniform secret key `s ← uniform Bool`. -/
noncomputable def romWeakUnifiedConfig :
    UnifiedConfig romWeakTypes Bool Bool Unit Unit Bool Bool 1 where
  cfg :=
    { alg := romWeakAlg
      pke :=
        { keyCfg := { secretDist := uniform Bool, roundProd := fun _ _ => () }
          encSecretDist := uniform Bool
          encU := fun _ _ => ()
          encMask := fun _ _ => false
          maskMsg := xor
          maskMsg_bijective := fun m => Function.bijective_iff_has_inverse.mpr
            ⟨fun x => xor x m, fun x => by cases x <;> cases m <;> rfl,
             fun x => by cases x <;> cases m <;> rfl⟩ }
      genMat := id
      genSecret := id
      encodePk rho _ := rho
      encodeCt p := p.2
      diversifiers _ := ()
      challengeIdx := ⟨0, Nat.zero_lt_one⟩
      ivkC := ()
      epkStar := ()
      pt0 := false
      pt1 := true }
  encodePk_roundProd := fun _ _ => rfl
  encodeCt_encrypt := fun _ _ _ m => by change xor false m = m; simp
  diversifiers_injective := fun i j _ => Subsingleton.elim i j

/-- **Worst-case-over-keys DFR is FALSE** on `romWeakAlg`: at the weak key `s = true`,
decryption fails with probability `1 > 1 / 2`. -/
theorem romWeak_worstCase_dfr_false :
    ¬ (∀ (s : Bool) (rho : Fin 1 → Bool) (m : Bool),
        (uniform Bool).toOuterMeasure
          {r | romWeakAlg.pkeDecrypt s (romWeakAlg.pkeEncrypt r (romWeakAlg.derivePk s (rho 0)) m) ≠ m} ≤
        (2 : ℝ≥0∞)⁻¹) := by
  intro hall
  have hbad := hall true (fun _ => false) false
  have heq : {r : Bool | romWeakAlg.pkeDecrypt true
      (romWeakAlg.pkeEncrypt r (romWeakAlg.derivePk true false) false) ≠ false} = Set.univ := by
    ext r; simp [romWeakAlg]
  rw [heq, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)] at hbad
  have : (2 : ℝ≥0∞) ≤ 1 := by
    calc (2 : ℝ≥0∞) = 2 * 1 := by ring
      _ ≤ 2 * (2 : ℝ≥0∞)⁻¹ := mul_le_mul_right hbad 2
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  norm_num at this

/-- **Key-averaged HHK17 DFR is TRUE** on `romWeakUnifiedConfig`: exact expectation equals `1 / 2`,
even though worst-case-over-keys DFR is `1` (`romWeak_worstCase_dfr_false`). -/
theorem romWeak_keyAveraged_dfr_le_half :
    ∑' s, romWeakUnifiedConfig.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin 1 → Bool, (uniform (Fin 1 → Bool)) rho *
        pkeMaxKeyDfr romWeakUnifiedConfig.cfg.alg s
          (fun j => (romWeakUnifiedConfig.cfg.diversifiers j,
            romWeakUnifiedConfig.cfg.alg.derivePk s (rho j))) ≤
      (2 : ℝ≥0∞)⁻¹ := by
  have hgood : ∀ rho : Fin 1 → Bool,
      pkeMaxKeyDfr romWeakAlg false (fun j => ((), romWeakAlg.derivePk false (rho j))) = 0 := by
    intro rho; unfold pkeMaxKeyDfr pkeKeyDfr
    refine le_antisymm (iSup_le fun _ => iSup_le fun m => ?_) (bot_le)
    simp [romWeakAlg]
  have hbad : ∀ rho : Fin 1 → Bool,
      pkeMaxKeyDfr romWeakAlg true (fun j => ((), romWeakAlg.derivePk true (rho j))) = 1 := by
    intro rho; unfold pkeMaxKeyDfr pkeKeyDfr
    refine le_antisymm (iSup_le fun _ => iSup_le fun m => pmf_toOuterMeasure_le_one _ _) ?_
    refine le_iSup_of_le ⟨0, Nat.zero_lt_one⟩ (le_iSup_of_le false ?_)
    have heq : {r : Bool | romWeakAlg.pkeDecrypt true
        (romWeakAlg.pkeEncrypt r (romWeakAlg.derivePk true (rho ⟨0, Nat.zero_lt_one⟩)) false) ≠ false} =
      Set.univ := by
      ext r; simp [romWeakAlg]
    rw [heq, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
  rw [tsum_fintype, Fintype.sum_bool]
  change (uniform Bool) true * ∑' rho : Fin 1 → Bool, (uniform (Fin 1 → Bool)) rho *
        pkeMaxKeyDfr romWeakAlg true (fun j => ((), romWeakAlg.derivePk true (rho j))) +
      (uniform Bool) false * ∑' rho : Fin 1 → Bool, (uniform (Fin 1 → Bool)) rho *
        pkeMaxKeyDfr romWeakAlg false (fun j => ((), romWeakAlg.derivePk false (rho j))) ≤ _
  have h1 : ∑' rho : Fin 1 → Bool, (uniform (Fin 1 → Bool)) rho *
      pkeMaxKeyDfr romWeakAlg true (fun j => ((), romWeakAlg.derivePk true (rho j))) = 1 := by
    simp_rw [hbad, mul_one]; exact (uniform _).tsum_coe
  have h0 : ∑' rho : Fin 1 → Bool, (uniform (Fin 1 → Bool)) rho *
      pkeMaxKeyDfr romWeakAlg false (fun j => ((), romWeakAlg.derivePk false (rho j))) = 0 := by
    simp_rw [hgood, mul_zero]; exact tsum_zero
  rw [h1, h0, mul_one, mul_zero, add_zero, uniform_apply, Fintype.card_bool]
  norm_num

/-- Concrete `UnifiedCcaAdversary` making `1` genuine `O_Dec^{U12}` query (invoking
`decapU12Game0Comp` with `z` / `H_fb` live) and returning whether the output is `.note true`. -/
def romWeakAdv : UnifiedCcaAdversary romWeakTypes 1 where
  run view :=
    CcaAdversary.decQuery ⟨(), view.challenge.aeadCt, !view.challenge.ctX⟩ fun out =>
      CcaAdversary.pure (match out with | .note true => true | _ => false)
  qRO _ := 0
  qD := 1
  queryBound _ := CcaQueryBound.decQuery fun _ => CcaQueryBound.pure _ _ _

/-- **Instantiates `xiphos_unified_rom_ind_cca2_u12_prob_le` on the weak-key single-`matSeed`
config**, proving the Wave 8 theorem genuinely uses key-averaged HHK17 `pkeMaxKeyDfr` (while
worst-case-over-keys `hDFR` is FALSE by `romWeak_worstCase_dfr_false`). -/
theorem romWeak_unified_rom_inst :
    pmfDist (unifiedGame0Dist romWeakUnifiedConfig romWeakAdv false)
            (unifiedGame0Dist romWeakUnifiedConfig romWeakAdv true) ≤
      let ucfg := romWeakUnifiedConfig
      let A := romWeakAdv
      let u12 : ℝ≥0∞ :=
        (A.qRO .H_div : ℝ≥0∞) / Fintype.card Bool +
        (A.qRO .H_FO : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ +
        (A.qD : ℝ≥0∞) * (1 +
          ((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool +
          ((1 + A.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card Bool +
          (A.qRO .H_FO : ℝ≥0∞) / Fintype.card Bool + 1)
      7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A false)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A true)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A true)) +
      (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) false) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A) true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A)) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A) +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A)) +
      2 * (game01FullErr (T := romWeakTypes) A.qRO A.qD +
        (2 : ℝ≥0∞)⁻¹ +
        (A.qD : ℝ≥0∞) * 1 +
        8 * u12 +
        7 * (((A.qRO .H_FO + A.qRO .H_ss + A.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool) +
        7 * (((A.qRO .H_KDF + A.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool) +
        7 * (((1 + A.qRO .H_pk + A.qD).choose 2 : ℕ) / Fintype.card Bool +
          ((A.qRO .H_div + A.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool) +
        3 * (((1 + A.qRO .H_ct + A.qD).choose 2 : ℕ) / Fintype.card Bool) +
        8 * ((A.qD : ℝ≥0∞) * 1) +
        (A.qRO .H_FO : ℝ≥0∞) * 1 +
        13 * (((1 : ℕ).choose 2 : ℕ) / Fintype.card Bool) +
        9 * (((1 : ℕ).choose 2 : ℕ) / Fintype.card Bool)) :=
  xiphos_unified_rom_ind_cca2_u12_prob_le romWeakUnifiedConfig
    romWeak_keyAveraged_dfr_le_half
    (fun _ _ _ => pmf_toOuterMeasure_le_one _ _)
    (fun _ => pmf_toOuterMeasure_le_one _ _)
    romWeakAdv

/-! ## Section 5: Stage-1 CT concrete accumulator checks & coupled leakage witness -/

/-- Non-trivial value equivalence check on `polyMapCT`'s returned `fixedLoop` accumulator on a
non-zero degree-4 polynomial over `ZMod 16` (checks concrete non-zero output coefficients). -/
theorem polyMapCT_nonzero_check :
    let f : Poly (ZMod 16) 4 := ⟨![1, 2, 3, 4]⟩
    let φ : ZMod 16 → ZMod 16 := fun x => x + 1
    (polyMapCT φ f).1 = f.map φ ∧
      (polyMapCT φ f).1.coeff 0 = 2 ∧
      (polyMapCT φ f).1.coeff 3 = 5 := by
  refine ⟨polyMapCT_fst _ _, ?_, ?_⟩
  · rw [polyMapCT_fst]; decide
  · rw [polyMapCT_fst]; decide

/-- Non-trivial value equivalence check on `polyMulCT`'s returned `fixedLoop` accumulator in
`(ZMod 16)[X] / (X^4 + 1)`, exercising negacyclic wrap-around (`X^4 = -1`):
`(1 + X) * (2 + 3X^3) = 15 + 2X + 3X^3` (mod 16). -/
theorem polyMulCT_nonzero_check :
    let f : Poly (ZMod 16) 4 := ⟨![1, 1, 0, 0]⟩
    let g : Poly (ZMod 16) 4 := ⟨![2, 0, 0, 3]⟩
    (polyMulCT f g).1 = f * g ∧
      (polyMulCT f g).1.coeff 0 = 15 ∧
      (polyMulCT f g).1.coeff 1 = 2 ∧
      (polyMulCT f g).1.coeff 3 = 3 := by
  refine ⟨polyMulCT_fst _ _, ?_, ?_, ?_⟩
  · rw [polyMulCT_fst]; decide
  · rw [polyMulCT_fst]; decide
  · rw [polyMulCT_fst]; decide

/-- Non-trivial value equivalence check on `compressToR10CT`'s returned `fixedLoop` accumulator on
a non-zero Kopis-768 `R_13^3` vector (confirming non-zero compressed output coefficient). -/
theorem compressToR10CT_nonzero_check :
    let v : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ :=
      fun i => if i.val = 0 then ⟨fun j => if j.val = 0 then (100 : ZMod xiphos768Params.q) else 0⟩ else 0
    (compressToR10CT xiphos768Params v).1 = compressToR10 xiphos768Params v ∧
      ((compressToR10CT xiphos768Params v).1 ⟨0, by decide⟩).coeff ⟨0, by decide⟩ = 13 := by
  refine ⟨compressToR10CT_fst _ _, ?_⟩
  rw [compressToR10CT_fst]
  decide

/-- Concrete `Stage1LeafCTContracts` witness extracted directly from `kopisStage1CTOps` on
Kopis-768 (`kopis768CodecCT`, real returned `fixedLoop` accumulators, and `ctEqBytes`). -/
def kopis768LeafContracts (H : KopisHashOracles xiphos768Params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    [DecidableEq EncCt] [DecidableEq Note] [DecidableEq Epk]
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (kdf : Bytes 32 → SymKey)
    (extractDiv : Plaintext → Bytes 11) (checkNote : Plaintext → Option Note)
    (zeroPt : Plaintext) (z0 : Bytes 32) (d0 : Bytes 11) (pk0 : Bytes xiphos768Params.pkSize)
    (ct0 : Bytes xiphos768Params.ctSize) (s0 : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (sym0 : SymKey) :
    Stage1LeafCTContracts
      (kopisXiphosTypes xiphos768Params Unit Unit Epk EncCt Plaintext Note) :=
  Stage1LeafCTContracts.ofStage1CTOps
    (fun ct enc epk => ⟨ct, enc, epk⟩)
    (kopisStage1CTOps xiphos768Params kopis768CodecCT H B kdf extractDiv checkNote)
    zeroPt z0 s0 z0 z0 z0 z0 z0 sym0 zeroPt d0 pk0 z0 z0 ct0

private theorem stage1GameLeak_ofStage1CTOps_fast {T : XiphosTypes}
    {P : XiphosPrimitives} {L : Xiphos.U12.NoteLayer P}
    (alg : XiphosAlg T) (toPub : T.Ct → T.AeadCt → T.Epk → Stage1Pub P L T.Epk)
    (ops : Stage1CTOps P L T.Epk) (zeroPlaintext : T.Plaintext)
    (sk : P.Sk) (sP : P.SecVec) (zP msP : P.Seed) (m : P.Msg) (cth : P.CtHash)
    (k : P.K) (sym : L.SymKey) (pt : L.Plaintext) (d : P.D)
    (pk : P.Pk) (pkh : P.PkHash) (r : P.PkeRand) (c : P.Ct)
    (s : T.SecretVec) (z matSeed : T.Seed) (O : (xiphosOracleSpec T).Tables)
    (ivkC : T.ClassicalIvk) (dq : DecapQuery T) (sec : Stage1Sec P) :
    stage1GameLeak alg
      (Stage1LeafCTContracts.ofStage1CTOps toPub ops zeroPlaintext sk sP zP msP m cth k sym pt d
        pk pkh r c) s z matSeed O ivkC dq =
      (stage1U12CT ops (toPub dq.ctX dq.aeadCt dq.epk) sec).2 := by
  rw [stage1GameLeak_eq_publicStage1Trace]
  exact publicStage1Trace_ofStage1CTOps_eq toPub ops zeroPlaintext sk sP zP msP m cth k sym pt d
    pk pkh r c dq sec

/-- Direct coupling proof: `stage1GameLeak` of `kopis768LeafContracts` equals
`(stage1U12CT (kopisStage1CTOps ...) pub sec).2` bit-for-bit with ZERO uncoupled callback. -/
theorem kopis768_stage1GameLeak_wired_eq (H : KopisHashOracles xiphos768Params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    [DecidableEq EncCt] [DecidableEq Note] [DecidableEq Epk]
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (kdf : Bytes 32 → SymKey)
    (aeadEnc : Bytes 32 → Plaintext → EncCt)
    (extractDiv : Plaintext → Bytes 11) (checkNote : Plaintext → Option Note)
    (zeroPt : Plaintext) (z0 : Bytes 32) (d0 : Bytes 11) (pk0 : Bytes xiphos768Params.pkSize)
    (ct0 : Bytes xiphos768Params.ctSize)
    (s0 : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ) (sym0 : SymKey)
    (O : (xiphosOracleSpec (kopisXiphosTypes xiphos768Params Unit Unit Epk EncCt Plaintext Note)).Tables)
    (dq : DecapQuery (kopisXiphosTypes xiphos768Params Unit Unit Epk EncCt Plaintext Note))
    (sec : Stage1Sec (kopisXiphosPrimitives xiphos768Params kopis768Codec H)) :
    stage1GameLeak
      (kopisXiphosAlg xiphos768Params kopis768Codec H
        ⟨fun _ _ => (), aeadEnc, fun k c => aeadDecryptOf B (kdf k) c, extractDiv,
          fun _ _ => checkNote⟩)
      (kopis768LeafContracts H B kdf extractDiv checkNote zeroPt z0 d0 pk0 ct0 s0 sym0)
      s0 z0 z0 O () dq =
      (stage1U12CT (kopisStage1CTOps xiphos768Params kopis768CodecCT H B kdf extractDiv checkNote)
        ⟨dq.ctX, dq.aeadCt, dq.epk⟩ sec).2 :=
  stage1GameLeak_ofStage1CTOps_fast _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Concrete `Stage1LeafCTContracts` for the finite weak-key model `romWeakTypes`
(all 14 leaf trace slots carrying tagged constant-time events). -/
def romWeakLeafContracts : Stage1LeafCTContracts romWeakTypes where
  zeroPlaintext := false
  expandSkTrace _ _ _ := [LeakEvent.varTimeOp opExpandSk 32]
  pkeDecryptTrace _ _ _ := [LeakEvent.varTimeOp opPkeDecrypt 256]
  hCtTrace _ _ _ := [LeakEvent.varTimeOp opHCt 1088]
  hSsTrace _ _ _ := [LeakEvent.varTimeOp opHSs 64]
  hFbTrace _ _ _ := [LeakEvent.varTimeOp opHFb 64]
  kdfTrace _ _ _ := [LeakEvent.varTimeOp opKdf 32]
  symDecryptTrace _ _ _ := [LeakEvent.varTimeOp opPoly1305 16, LeakEvent.varTimeOp opChaCha20 64]
  extractDivTrace _ _ _ := [LeakEvent.varTimeOp opExtractDiv 11]
  hDivTrace _ _ _ := [LeakEvent.varTimeOp opHDiv 43]
  derivePkFromRhoTrace _ _ _ := [LeakEvent.varTimeOp opDerivePk 992]
  hPkTrace _ _ _ := [LeakEvent.varTimeOp opHPk 992]
  hFoTrace _ _ _ := [LeakEvent.varTimeOp opHFo 64]
  pkeEncryptTrace _ _ _ := [LeakEvent.varTimeOp opPkeEncrypt 1088]
  ctEqCtTrace _ _ _ := [LeakEvent.memAccess 0 0]

/-- Concrete leakage-observing `UnifiedCcaLeakAdversary` invoking `O_Dec^{U12}` and inspecting
the coupled Stage-1 trace emitted by `stage1U12CT`. -/
def romWeakLeakAdv : UnifiedCcaLeakAdversary romWeakTypes 1 where
  run view :=
    CcaLeakAdv.decQuery ⟨(), view.challenge.aeadCt, !view.challenge.ctX⟩ fun p =>
      CcaLeakAdv.pure (decide (p.1 = .note true ∧ p.2.length > 0))
  qRO _ := 0
  qD := 1
  queryBound _ := CcaLeakQueryBound.decQuery fun _ => CcaLeakQueryBound.pure _ _ _

/-- **Instantiates `leakage_augmented_rom_ind_cca2_prob_le`** on `romWeakUnifiedConfig`,
`romWeakLeafContracts`, and `romWeakLeakAdv` with ZERO uncoupled `actualLeak`/`hct` callback! -/
theorem romWeak_leakage_augmented_rom_inst :
    pmfDist (unifiedGame0LeakDist romWeakUnifiedConfig romWeakLeafContracts romWeakLeakAdv false)
            (unifiedGame0LeakDist romWeakUnifiedConfig romWeakLeafContracts romWeakLeakAdv true) ≤
      let ucfg := romWeakUnifiedConfig
      let A' := stripUnifiedLeakAdv (fun _ => publicStage1Trace romWeakLeafContracts) romWeakLeakAdv
      let u12 : ℝ≥0∞ :=
        (A'.qRO .H_div : ℝ≥0∞) / Fintype.card Bool +
        (A'.qRO .H_FO : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ +
        (A'.qD : ℝ≥0∞) * (1 +
          ((A'.qRO .H_KDF + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool +
          ((1 + A'.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card Bool +
          (A'.qRO .H_FO : ℝ≥0∞) / Fintype.card Bool + 1)
      7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' false)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' false)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A' false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' true)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' true)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A' true)) +
      (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg 1
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A')) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A') +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A')) +
      2 * (game01FullErr (T := romWeakTypes) A'.qRO A'.qD +
        (2 : ℝ≥0∞)⁻¹ +
        (A'.qD : ℝ≥0∞) * 1 +
        8 * u12 +
        7 * (((A'.qRO .H_FO + A'.qRO .H_ss + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool) +
        7 * (((A'.qRO .H_KDF + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool) +
        7 * (((1 + A'.qRO .H_pk + A'.qD).choose 2 : ℕ) / Fintype.card Bool +
          ((A'.qRO .H_div + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card Bool) +
        3 * (((1 + A'.qRO .H_ct + A'.qD).choose 2 : ℕ) / Fintype.card Bool) +
        8 * ((A'.qD : ℝ≥0∞) * 1) +
        (A'.qRO .H_FO : ℝ≥0∞) * 1 +
        13 * (((1 : ℕ).choose 2 : ℕ) / Fintype.card Bool) +
        9 * (((1 : ℕ).choose 2 : ℕ) / Fintype.card Bool)) :=
  leakage_augmented_rom_ind_cca2_prob_le romWeakUnifiedConfig
    romWeak_keyAveraged_dfr_le_half
    (fun _ _ _ => pmf_toOuterMeasure_le_one _ _)
    (fun _ => pmf_toOuterMeasure_le_one _ _)
    romWeakLeafContracts romWeakLeakAdv

end Xiphos.Meta.InhabitanceTests
