module

public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Spread
public import Xiphos.Params
public import Xiphos.Security.MLWR
public import Xiphos.Spec

@[expose] public section

/-!
# Algebraic and wire-format bridge from Kopis PKE to Xiphos KEM and MLWR

Connects `Xiphos.Kopis.{PKE,Ring,Serialize,Spread}` to `Xiphos.Spec` and `Xiphos.Security.MLWR`:
`CompressToRt` message-masking commutation and bijectivity, `kopisMKeyPkeScheme` and MLWR/OW-CPA
bounds, `kopisXiphosPrimitives`, and end-to-end serialized correctness theorems.
-/

namespace Xiphos.Kopis

open Xiphos.Security Xiphos.Spec
open scoped ENNReal

/-! ## Exact `CompressToRt` message-masking commutation and bijectivity -/

/-- Message encoding `(m as R_T) << (logT - 1)` on a single bit in `ZMod P.T`. -/
def encodeMsgTCoeff (P : XiphosParams) (m : ZMod 2) : ZMod P.T := ((m.val * 2 ^ (P.logT - 1) : ℕ) : ZMod P.T)
/-- Message encoding `(m as R_T) << (logT - 1)` on `Poly2 P`. -/
def encodeMsgTPoly (P : XiphosParams) (m : Poly2 P) : PolyT P := m.map (encodeMsgTCoeff P)
/-- Ciphertext masking map in `R_T`: `mask ↦ mask - (m << (logT - 1))`. -/
def kopisMaskMsg (P : XiphosParams) (mask : PolyT P) (m : Poly2 P) : PolyT P := mask - encodeMsgTPoly P m

/-- **Exact coefficient-level commutation of `CompressToRt` with message subtraction.** -/
theorem compressToRTCoeff_sub_encodeMsgCoeff (P : XiphosParams) (r : ZMod P.p) (m : ZMod 2) :
    compressToRTCoeff P (r - encodeMsgCoeff P m) = compressToRTCoeff P r - encodeMsgTCoeff P m := by
  rcases (by have := m.val_lt; omega : m.val = 0 ∨ m.val = 1) with hm0 | hm1
  · have hm_eq : m = 0 := ZMod.val_injective 2 hm0; subst hm_eq
    simp [encodeMsgCoeff, encodeMsgTCoeff]
  · have hm_eq : m = 1 := ZMod.val_injective 2 hm1; subst hm_eq
    unfold compressToRTCoeff encodeMsgCoeff encodeMsgTCoeff
    simp only [show (1 : ZMod 2).val = 1 from rfl, one_mul]
    set z := (r + (P.h1 : ZMod P.p)).val with hz
    set H := 2 ^ (P.logP - 1); set S := 2 ^ P.shiftPT; set HT := 2 ^ (P.logT - 1)
    have hzlt : z < P.p := ZMod.val_lt _
    have hSpos : 0 < S := Nat.two_pow_pos P.shiftPT
    have hp2H : P.p = 2 * H := P.p_eq_two_mul_half
    have hH_fac : H = HT * S := by
      change 2 ^ (P.logP - 1) = 2 ^ (P.logT - 1) * 2 ^ P.shiftPT
      unfold XiphosParams.shiftPT; rw [← Nat.pow_add]; congr 1
      have := P.hlogT_pos; have := P.hlogT_lt_logP; omega
    have hT2HT : P.T = 2 * HT := by
      unfold XiphosParams.T
      rw [show P.logT = (P.logT - 1) + 1 by have := P.hlogT_pos; omega, Nat.pow_succ, Nat.mul_comm]
    have hnegH : -((H : ℕ) : ZMod P.p) = ((H : ℕ) : ZMod P.p) :=
      neg_eq_iff_add_eq_zero.mpr (by rw [← Nat.cast_add, ← Nat.two_mul, ← hp2H, ZMod.natCast_self])
    have haddHT : ∀ a : ZMod P.T, a + ((HT : ℕ) : ZMod P.T) = a - ((HT : ℕ) : ZMod P.T) := fun _ => by
      rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr
        (by rw [← Nat.cast_add, ← Nat.two_mul, ← hT2HT, ZMod.natCast_self])]
    rw [show r - ((H : ℕ) : ZMod P.p) + (P.h1 : ZMod P.p) =
        (r + (P.h1 : ZMod P.p)) + ((H : ℕ) : ZMod P.p) by rw [sub_eq_add_neg, hnegH, add_right_comm],
      ZMod.val_add, ← hz, ZMod.val_natCast_of_lt (by omega : H < P.p)]
    by_cases hlt : z < H
    · rw [Nat.mod_eq_of_lt (by omega), hH_fac, Nat.add_mul_div_right _ _ hSpos, Nat.cast_add]; exact haddHT _
    · rw [show (z + H) % P.p = z - H by
          rw [show z + H = (z - H) + P.p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      have hcast := congrArg (fun n : ℕ => (n : ZMod P.T))
        (calc (z - H) / S + HT = (z - H + HT * S) / S := (Nat.add_mul_div_right _ _ hSpos).symm
          _ = z / S := by congr 1; omega)
      rw [Nat.cast_add] at hcast; exact eq_sub_of_add_eq hcast

/-- **Exact polynomial-level commutation of `CompressToRt` with message subtraction.** -/
theorem compressToRT_sub_encodeMsgPoly (P : XiphosParams) (v' : PolyP P) (m : Poly2 P) :
    compressToRT P (v' - encodeMsgPoly P m) = kopisMaskMsg P (compressToRT P v') m := by
  ext k; exact compressToRTCoeff_sub_encodeMsgCoeff P (v'.coeff k) (m.coeff k)

/-- **Kopis ciphertext masking bijectivity.** `mask ↦ mask - (m << (logT - 1))` is bijective. -/
theorem kopis_maskMsg_bijective (P : XiphosParams) (m : Poly2 P) :
    Function.Bijective (fun mask => kopisMaskMsg P mask m) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun cm => cm + encodeMsgTPoly P m, fun _ => sub_add_cancel _ _, fun _ => add_sub_cancel_right _ _⟩

/-- The `cm` component of `pkeEncryptFromNonce` equals `kopisMaskMsg` applied to `compressToRT (b ⋅ s')`. -/
theorem pkeEncryptFromNonce_cm_eq_kopisMaskMsg (P : XiphosParams) (pk : PkePublicKey P)
    (m : Poly2 P) (s' : VecR (ZMod P.q) P.n P.ℓ) :
    (pkeEncryptFromNonce P pk m s').cm =
      kopisMaskMsg P (compressToRT P (vecDot pk.vecB (vecMap (castQP P) s'))) m :=
  compressToRT_sub_encodeMsgPoly P _ m

/-! ## Concrete `MKeyPkeScheme` instantiation from Kopis PKE -/

/-- Key-generation Multi-Sample Decision-MLWR configuration for Kopis. -/
def kopisKeyMlwrConfig (P : XiphosParams) (keySecretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MLWRConfig (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) :=
  { secretDist := keySecretDist, roundProd := fun A s => compressToR10 P (matVecMul (matTranspose A) s) }

/-- Concrete `Xiphos.Security.MKeyPkeScheme` constructed from `Xiphos.Kopis.PKE`. -/
def kopisMKeyPkeScheme (P : XiphosParams) (keySecretDist encSecretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MKeyPkeScheme (VecR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.q) P.n P.ℓ)
      (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P) (PolyT P) (Poly2 P) where
  keyCfg := kopisKeyMlwrConfig P keySecretDist
  encSecretDist := encSecretDist
  encU A s' := compressToR10 P (matVecMul A s')
  encMask b s' := compressToRT P (vecDot b (vecMap (castQP P) s'))
  maskMsg := kopisMaskMsg P
  maskMsg_bijective := kopis_maskMsg_bijective P

/-- Concrete Kopis-768 `MKeyPkeScheme` with i.i.d. `CBD_8` secrets. -/
noncomputable def kopis768MKeyPkeScheme :=
  kopisMKeyPkeScheme xiphos768Params (cbdSecretPMF xiphos768Params) (cbdSecretPMF xiphos768Params)
/-- Concrete Kopis-1024 `MKeyPkeScheme` with i.i.d. `CBD_6` secrets. -/
noncomputable def kopis1024MKeyPkeScheme :=
  kopisMKeyPkeScheme xiphos1024Params (cbdSecretPMF xiphos1024Params) (cbdSecretPMF xiphos1024Params)

/-- **Exact encryption correspondence** between `kopisMKeyPkeScheme` and `pkeEncryptFromNonce`. -/
theorem kopisMKeyPkeScheme_encrypt_eq (P : XiphosParams) (keyDist encDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (A : MatR (ZMod P.q) P.n P.ℓ) (b : VecR (ZMod P.p) P.n P.ℓ)
    (s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    let ct := (kopisMKeyPkeScheme P keyDist encDist).encrypt A b s' m
    PkeCiphertext.mk ct.1 ct.2 = pkeEncryptFromNonce P ⟨A, b⟩ m s' :=
  congrArg (PkeCiphertext.mk _) (pkeEncryptFromNonce_cm_eq_kopisMaskMsg P ⟨A, b⟩ m s').symm

/-- **One-shot tight `M`-diversifier key replacement instantiated on Kopis PKE.** -/
theorem kopis_mlwr_oneshot_replace_keys_prob_le (P : XiphosParams)
    (keyDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) (M : ℕ)
    (D : MLWRDistinguisher (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) M) :
    ((mlwrRealDist (kopisKeyMlwrConfig P keyDist) M).bind D.run) true ≤
      ((mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) M).bind D.run) true +
        mlwrAdvantage (kopisKeyMlwrConfig P keyDist) M D :=
  mlwr_oneshot_replace_keys_prob_le (kopisKeyMlwrConfig P keyDist) M D

/-- **One-shot tight `M`-key list-OW-CPA instantiated on Kopis PKE.** -/
theorem kopis_mKey_listOwCpa_prob_le (P : XiphosParams)
    (keyDist encDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) {M : ℕ}
    (A : MKeyListOwCpaAdversary (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (PolyT P) (Poly2 P) M) :
    (mKeyListOwCpaGame (kopisMKeyPkeScheme P keyDist encDist) A) true ≤
      mlwrAdvantage (kopisKeyMlwrConfig P keyDist) M (mKeyKeysDistinguisher (kopisMKeyPkeScheme P keyDist encDist) A) +
      mlwrAdvantage (kopisMKeyPkeScheme P keyDist encDist).encMlwrConfig 1 (mKeyCtDistinguisher (kopisMKeyPkeScheme P keyDist encDist) A) +
      (A.maxGuesses : ℝ≥0∞) / ((2 ^ P.n : ℕ) : ℝ≥0∞) := by
  have h := mKey_listOwCpa_prob_le (kopisMKeyPkeScheme P keyDist encDist) A
  rwa [card_poly2 P] at h

/-- **Concrete Kopis-768 `M`-key OW-CPA security (`2 ^ (-256)` residual).** -/
theorem kopis768_mKey_owCpa_prob_le {M : ℕ}
    (A : MKeyOwCpaAdversary
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (Poly2 xiphos768Params) M) :
    (mKeyOwCpaGame kopis768MKeyPkeScheme A) true ≤
      mlwrAdvantage kopis768MKeyPkeScheme.keyCfg M (mKeyKeysDistinguisher kopis768MKeyPkeScheme A.toListAdversary) +
      mlwrAdvantage kopis768MKeyPkeScheme.encMlwrConfig 1 (mKeyCtDistinguisher kopis768MKeyPkeScheme A.toListAdversary) +
      ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := mKey_owCpa_prob_le kopis768MKeyPkeScheme A
  rwa [card_poly2] at h

/-- **Concrete Kopis-1024 `M`-key OW-CPA security (`2 ^ (-256)` residual).** -/
theorem kopis1024_mKey_owCpa_prob_le {M : ℕ}
    (A : MKeyOwCpaAdversary
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (Poly2 xiphos1024Params) M) :
    (mKeyOwCpaGame kopis1024MKeyPkeScheme A) true ≤
      mlwrAdvantage kopis1024MKeyPkeScheme.keyCfg M (mKeyKeysDistinguisher kopis1024MKeyPkeScheme A.toListAdversary) +
      mlwrAdvantage kopis1024MKeyPkeScheme.encMlwrConfig 1 (mKeyCtDistinguisher kopis1024MKeyPkeScheme A.toListAdversary) +
      ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := mKey_owCpa_prob_le kopis1024MKeyPkeScheme A
  rwa [card_poly2] at h

/-! ## Concrete `XiphosPrimitives` instantiation from Kopis PKE and `Serialize` -/

/-- Exact bijective byte-serialization codec bundle for `params`. -/
structure KopisCodec (params : XiphosParams) where
  serializePk : VecR (ZMod params.p) params.n params.ℓ × Bytes 32 → Bytes params.pkSize
  deserializePk : Bytes params.pkSize → VecR (ZMod params.p) params.n params.ℓ × Bytes 32
  deserializePk_serializePk : ∀ x, deserializePk (serializePk x) = x
  serializePk_deserializePk : ∀ b, serializePk (deserializePk b) = b
  serializeCt : PkeCiphertext params → Bytes params.ctSize
  deserializeCt : Bytes params.ctSize → PkeCiphertext params
  deserializeCt_serializeCt : ∀ c, deserializeCt (serializeCt c) = c
  serializeCt_deserializeCt : ∀ b, serializeCt (deserializeCt b) = b
  serializeMsg : Poly2 params → Bytes 32
  deserializeMsg : Bytes 32 → Poly2 params
  deserializeMsg_serializeMsg : ∀ m, deserializeMsg (serializeMsg m) = m
  serializeMsg_deserializeMsg : ∀ b, serializeMsg (deserializeMsg b) = b

/-- Concrete Kopis-768 byte-serialization codec. -/
def kopis768Codec : KopisCodec xiphos768Params :=
  ⟨serializePk768, deserializePk768, deserializePk768_serializePk768, serializePk768_deserializePk768,
   serializeCt768, deserializeCt768, deserializeCt768_serializeCt768, serializeCt768_deserializeCt768,
   serializeElem1, deserializeElem1, deserializeElem1_serializeElem1, serializeElem1_deserializeElem1⟩
/-- Concrete Kopis-1024 byte-serialization codec. -/
def kopis1024Codec : KopisCodec xiphos1024Params :=
  ⟨serializePk1024, deserializePk1024, deserializePk1024_serializePk1024, serializePk1024_deserializePk1024,
   serializeCt1024, deserializeCt1024, deserializeCt1024_serializeCt1024, serializeCt1024_deserializeCt1024,
   serializeElem1, deserializeElem1, deserializeElem1_serializeElem1, serializeElem1_deserializeElem1⟩

/-- External hash/XOF oracles and `(GenMat, GenSecret)` samplers for Xiphos over Kopis. -/
structure KopisHashOracles (params : XiphosParams) where
  H_kg : Bytes params.skSize → Bytes 32 × Bytes 32 × Bytes 32
  H_div : Bytes 32 → Bytes params.divLen → Bytes 32
  H_pk : Bytes params.pkSize → Bytes 32
  H_fo : Bytes 32 → Bytes 32 → FoOutput (Bytes 32) (Bytes 32)
  H_ct : Bytes params.ctSize → Bytes 32
  H_ss : Bytes 32 → Bytes 32 → Bytes 32
  H_fb : Bytes 32 → Bytes 32 → Bytes 32
  samplers : KopisSamplers params (Bytes 32)

/-- Parameter-indexed `ParamPrimitives` wired to Kopis PKE and `KopisCodec`. -/
def kopisParamPrimitives (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params) : ParamPrimitives params where
  SecVec := VecR (ZMod params.q) params.n params.ℓ
  expandSk sk := let t := H.H_kg sk; { s := H.samplers.genSecret t.2.1, z := t.2.2, matSeed := t.1 }
  H_div := H.H_div; H_pk := H.H_pk; H_fo := H.H_fo; H_ct := H.H_ct; H_ss := H.H_ss; H_fb := H.H_fb
  derivePkFromRho s rho := codec.serializePk ((pkeDerivePublicKey params H.samplers s rho).vecB, rho)
  pkeEncrypt r pkBytes msgBytes :=
    let u := codec.deserializePk pkBytes
    codec.serializeCt (pkeEncrypt params H.samplers ⟨H.samplers.genMat u.2, u.1⟩ (codec.deserializeMsg msgBytes) r)
  pkeDecrypt s ctBytes := codec.serializeMsg (pkeDecrypt params s (codec.deserializeCt ctBytes))

/-- Concrete `XiphosPrimitives` built from Kopis PKE and exact byte serialization. -/
def kopisXiphosPrimitives (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params) : XiphosPrimitives := (kopisParamPrimitives params codec H).toPrimitives
/-- Concrete Xiphos-768 `XiphosPrimitives` wired to `kopis768Codec`. -/
def kopis768XiphosPrimitives (H : KopisHashOracles xiphos768Params) : XiphosPrimitives :=
  kopisXiphosPrimitives xiphos768Params kopis768Codec H
/-- Concrete Xiphos-1024 `XiphosPrimitives` wired to `kopis1024Codec`. -/
def kopis1024XiphosPrimitives (H : KopisHashOracles xiphos1024Params) : XiphosPrimitives :=
  kopisXiphosPrimitives xiphos1024Params kopis1024Codec H

/-! ### `UnifiedConfig` encoding bridges for `kopisMKeyPkeScheme` -/

/-- Serialize a `(Seed, Sample)` public-key pair `(rho, vecB)` into bytes. Matches
`kopisParamPrimitives.derivePkFromRho` identically without requiring any left inverse or
injectivity on `genMat`. -/
def kopisEncodePk (params : XiphosParams) (codec : KopisCodec params)
    (rho : Bytes 32) (b : VecR (ZMod params.p) params.n params.ℓ) : Bytes params.pkSize :=
  codec.serializePk (b, rho)

/-- Serialize an algebraic `kopisMKeyPkeScheme` ciphertext pair `(vecBPrime, cm)` into bytes. -/
def kopisEncodeCt (params : XiphosParams) (codec : KopisCodec params)
    (ct : VecR (ZMod params.p) params.n params.ℓ × PolyT params) : Bytes params.ctSize :=
  codec.serializeCt ⟨ct.1, ct.2⟩

/-- **`UnifiedConfig.encodePk_roundProd` bridge for Kopis (Option 2, no `invGenMat`).** Holds
definitionally for every `(s, rho)` and every `H.samplers.genMat`. -/
theorem kopisEncodePk_roundProd (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params)
    (keyDist encDist : PMF (VecR (ZMod params.q) params.n params.ℓ))
    (s : VecR (ZMod params.q) params.n params.ℓ) (rho : Bytes 32) :
    kopisEncodePk params codec rho
        ((kopisMKeyPkeScheme params keyDist encDist).keyCfg.roundProd (H.samplers.genMat rho) s) =
      (kopisXiphosPrimitives params codec H).derivePkFromRho s rho := rfl

/-- **`UnifiedConfig.encodeCt_encrypt` bridge for Kopis.** Encrypting via `kopisMKeyPkeScheme`
with `H.samplers.genMat rho` and `H.samplers.genSecret r` and serializing with `kopisEncodeCt`
matches `kopisXiphosPrimitives.pkeEncrypt` identically. -/
theorem kopisEncodeCt_encrypt (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params)
    (keyDist encDist : PMF (VecR (ZMod params.q) params.n params.ℓ))
    (s : VecR (ZMod params.q) params.n params.ℓ) (rho r m : Bytes 32) :
    kopisEncodeCt params codec
        ((kopisMKeyPkeScheme params keyDist encDist).encrypt
          (H.samplers.genMat rho)
          ((kopisMKeyPkeScheme params keyDist encDist).keyCfg.roundProd (H.samplers.genMat rho) s)
          (H.samplers.genSecret r) (codec.deserializeMsg m)) =
      (kopisXiphosPrimitives params codec H).pkeEncrypt r
        ((kopisXiphosPrimitives params codec H).derivePkFromRho s rho) m := by
  dsimp only [kopisEncodeCt, kopisXiphosPrimitives, kopisParamPrimitives,
    ParamPrimitives.toPrimitives, pkeDerivePublicKey, pkeKeyGenFromSamples, pkeEncrypt]
  rw [codec.deserializePk_serializePk]
  have hcm := kopisMKeyPkeScheme_encrypt_eq params keyDist encDist (H.samplers.genMat rho)
    (compressToR10 params (matVecMul (matTranspose (H.samplers.genMat rho)) s))
    (H.samplers.genSecret r) (codec.deserializeMsg m)
  exact congrArg codec.serializeCt hcm

/-- **End-to-end Kopis-wired Xiphos KEM correctness.** -/
theorem kopis_xiphosDecap_xiphosEncap_eq (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params) {T : Type}
    (sk : Bytes params.skSize) (d : Bytes params.divLen) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes params.divLen) T)
    (hnoise :
      let P := kopisXiphosPrimitives params codec H; let exp := XiphosExpandSecretKey P sk
      let rhoD := H.H_div exp.matSeed d; let pkD := XiphosSkToPk P sk d
      let r := (H.H_fo m (H.H_pk pkD)).pkeRand
      ∀ k : Fin params.n,
        -((params.p / 4 : ℕ) : ℤ) ≤
          (pkeNoiseP params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r) (codec.deserializeMsg m)).coeff k ∧
        (pkeNoiseP params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r) (codec.deserializeMsg m)).coeff k <
          ((params.p / 4 : ℕ) : ℤ))
    (hdec : let P := kopisXiphosPrimitives params codec H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopisXiphosPrimitives params codec H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v := by
  dsimp only
  apply xiphosDecap_xiphosEncap_eq (kopisXiphosPrimitives params codec H) sk d m v decrypt _ hdec
  dsimp only [kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives,
    XiphosEncap, XiphosSkToPk, XiphosDerivePublicKey, XiphosExpandSecretKey, pkeEncrypt, pkeDerivePublicKey]
  rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk]
  have hpke := pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds params _ _ _ _ hnoise
  dsimp only [kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives,
    XiphosEncap, XiphosSkToPk, XiphosDerivePublicKey, XiphosExpandSecretKey,
    pkeEncrypt, pkeDerivePublicKey, pkeKeyGenFromSamples] at hpke ⊢
  rw [hpke, codec.serializeMsg_deserializeMsg]

/-- **Xiphos-768 end-to-end correctness over Kopis-768 PKE and `Serialize`.** -/
theorem kopis768_xiphosDecap_xiphosEncap_eq (H : KopisHashOracles xiphos768Params) {T : Type}
    (sk : Bytes 32) (d : Bytes 11) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes 11) T)
    (hnoise :
      let P := kopis768XiphosPrimitives H; let exp := XiphosExpandSecretKey P sk
      let rhoD := H.H_div exp.matSeed d; let pkD := XiphosSkToPk P sk d
      let r := (H.H_fo m (H.H_pk pkD)).pkeRand
      ∀ k : Fin 256,
        -(256 : ℤ) ≤
          (pkeNoiseP xiphos768Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r) (deserializeElem1 m)).coeff k ∧
        (pkeNoiseP xiphos768Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r) (deserializeElem1 m)).coeff k < (256 : ℤ))
    (hdec : let P := kopis768XiphosPrimitives H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopis768XiphosPrimitives H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v :=
  kopis_xiphosDecap_xiphosEncap_eq xiphos768Params kopis768Codec H sk d m v decrypt hnoise hdec

/-- **Xiphos-1024 end-to-end correctness over Kopis-1024 PKE and `Serialize`.** -/
theorem kopis1024_xiphosDecap_xiphosEncap_eq (H : KopisHashOracles xiphos1024Params) {T : Type}
    (sk : Bytes 32) (d : Bytes 11) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes 11) T)
    (hnoise :
      let P := kopis1024XiphosPrimitives H; let exp := XiphosExpandSecretKey P sk
      let rhoD := H.H_div exp.matSeed d; let pkD := XiphosSkToPk P sk d
      let r := (H.H_fo m (H.H_pk pkD)).pkeRand
      ∀ k : Fin 256,
        -(256 : ℤ) ≤
          (pkeNoiseP xiphos1024Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r) (deserializeElem1 m)).coeff k ∧
        (pkeNoiseP xiphos1024Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r) (deserializeElem1 m)).coeff k < (256 : ℤ))
    (hdec : let P := kopis1024XiphosPrimitives H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopis1024XiphosPrimitives H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v :=
  kopis_xiphosDecap_xiphosEncap_eq xiphos1024Params kopis1024Codec H sk d m v decrypt hnoise hdec

/-- **Non-vacuity witness for serialized Xiphos correctness** with zero secrets. -/
theorem kopis_xiphosDecap_xiphosEncap_zero_secrets (params : XiphosParams)
    (codec : KopisCodec params) (H : KopisHashOracles params)
    (hzero : ∀ seed, H.samplers.genSecret seed = fun _ => 0) {T : Type}
    (sk : Bytes params.skSize) (d : Bytes params.divLen) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes params.divLen) T)
    (hdec : let P := kopisXiphosPrimitives params codec H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopisXiphosPrimitives params codec H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v := by
  dsimp only
  apply xiphosDecap_xiphosEncap_eq (kopisXiphosPrimitives params codec H) sk d m v decrypt _ hdec
  dsimp only [kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives,
    XiphosEncap, XiphosSkToPk, XiphosDerivePublicKey, XiphosExpandSecretKey, pkeEncrypt, pkeDerivePublicKey]
  rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk, hzero, hzero]
  dsimp only [pkeKeyGenFromSamples]
  rw [show pkeDecrypt params (fun _ => 0)
      (pkeEncryptFromNonce params
        { matA := H.samplers.genMat (H.H_div (H.H_kg sk).1 d),
          vecB := compressToR10 params
            (matVecMul (matTranspose (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))) (fun _ => 0)) }
        (codec.deserializeMsg m) (fun _ => 0)) = codec.deserializeMsg m from
    pkeDecrypt_pkeEncrypt_zero_secrets params _ _, codec.serializeMsg_deserializeMsg]

/-! ## Idealized `H_kg` key-expansion bridge and byte-level A4 spreadness bridge -/

open Xiphos.Oracle in
/-- Distribution over `(matSeed, s, z)` produced by deployed `H_kg` expansion when `H_kg` is
idealized as a uniform random oracle returning independent `(matSeed, secSeed, z)`.
Replacing deterministic deployed `H_kg(sk)` with this uniform distribution is an explicit
residual assumption (pseudorandomness of `H_kg` on secret `sk`). -/
noncomputable def kopisIdealHkgKeyDist (params : XiphosParams)
    (genSecret : Bytes 32 → VecR (ZMod params.q) params.n params.ℓ)
    [Fintype (Bytes 32)] [Nonempty (Bytes 32)] :
    PMF (Bytes 32 × VecR (ZMod params.q) params.n params.ℓ × Bytes 32) :=
  (uniform (Bytes 32 × Bytes 32 × Bytes 32)).map fun t => (t.1, genSecret t.2.1, t.2.2)

open Xiphos.Oracle in
/-- Independent `(matSeed, s, z)` key distribution used directly by the classical-ROM and QROM
security models (`s ← secretDist`, `matSeed ← U`, `z ← U`). -/
noncomputable def kopisModelKeyDist (params : XiphosParams)
    (secretDist : PMF (VecR (ZMod params.q) params.n params.ℓ))
    [Fintype (Bytes 32)] [Nonempty (Bytes 32)] :
    PMF (Bytes 32 × VecR (ZMod params.q) params.n params.ℓ × Bytes 32) :=
  (uniform (Bytes 32)).bind fun matSeed =>
    secretDist.bind fun s =>
      (uniform (Bytes 32)).map fun z => (matSeed, s, z)

open Xiphos.Oracle in
/-- **Idealized-`H_kg` expansion identity.** When `H_kg(sk)` is idealized as uniform on
`Bytes 32 × Bytes 32 × Bytes 32`, `kopisIdealHkgKeyDist` factors identically into independent
`matSeed ← U`, `s ← U.map genSecret`, and `z ← U`. -/
theorem kopisIdealHkgKeyDist_eq_indep (params : XiphosParams)
    (genSecret : Bytes 32 → VecR (ZMod params.q) params.n params.ℓ)
    [Fintype (Bytes 32)] [Nonempty (Bytes 32)] :
    kopisIdealHkgKeyDist params genSecret =
      kopisModelKeyDist params ((uniform (Bytes 32)).map genSecret) := by
  unfold kopisIdealHkgKeyDist kopisModelKeyDist
  rw [← uniform_prod_eq (α := Bytes 32) (β := Bytes 32 × Bytes 32),
    ← uniform_prod_eq (α := Bytes 32) (β := Bytes 32)]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]

open Xiphos.Oracle in
/-- **Deployed-`H_kg` to model key-distribution bridge (under idealized `H_kg`).**
For any distinguisher `D`, separating `kopisIdealHkgKeyDist` from `kopisModelKeyDist params cbdDist`
costs exactly `samplerDistAdvantage` between `genSecret` and `cbdDist` (replacing deployed
deterministic `H_kg(sk)` with uniform `(matSeed, secSeed, z)` remains an explicit residual
assumption). -/
theorem kopis_idealHkg_to_modelKeyDist_le (params : XiphosParams)
    (genSecret : Bytes 32 → VecR (ZMod params.q) params.n params.ℓ)
    (cbdDist : PMF (VecR (ZMod params.q) params.n params.ℓ))
    [Fintype (Bytes 32)] [Nonempty (Bytes 32)]
    (D : Bytes 32 × VecR (ZMod params.q) params.n params.ℓ × Bytes 32 → PMF Bool) :
    pmfDist ((kopisIdealHkgKeyDist params genSecret).bind D)
      ((kopisModelKeyDist params cbdDist).bind D) ≤
      samplerDistAdvantage genSecret cbdDist
        (fun s => (uniform (Bytes 32)).bind fun matSeed =>
          (uniform (Bytes 32)).bind fun z => D (matSeed, s, z)) := by
  rw [kopisIdealHkgKeyDist_eq_indep]
  have hswap (μ : PMF (VecR (ZMod params.q) params.n params.ℓ)) :
      (kopisModelKeyDist params μ).bind D =
        μ.bind fun s => (uniform (Bytes 32)).bind fun matSeed =>
          (uniform (Bytes 32)).bind fun z => D (matSeed, s, z) := by
    unfold kopisModelKeyDist
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hswap, hswap]
  exact le_rfl

/-- Canonical little-endian map from `BitVec 256` to `Bytes 32` (`Vector UInt8 32`). -/
def bitVec256ToBytes32 (b : BitVec 256) : Bytes 32 :=
  Vector.ofFn fun i : Fin 32 => UInt8.ofBitVec (b.extractLsb' (i.val * 8) 8)

open Xiphos.Oracle in
/-- **Byte-level bridge from repaired `AdmissibleKeySeededSpreadAssumptionA4` to `hSpread`.**
Given a bijection `e : BitVec 256 ≃ Bytes 32`, `AdmissibleKeySeededSpreadAssumptionA4` implies
the exact byte-level `hSpread` bound `(uniform (Bytes 32)).toOuterMeasure {r | enc r pkBytes m = ct} ≤ 2 ^ (-γ)`
for every byte-encoded public key whose decoded algebraic key satisfies `admissiblePk`.
Remains conditional on the unproved residual assumption `AdmissibleKeySeededSpreadAssumptionA4`. -/
theorem kopis_admissible_seeded_spread_to_byte_hSpread
    (params : XiphosParams) (codec : KopisCodec params) (H : KopisHashOracles params)
    (e : BitVec 256 ≃ Bytes 32)
    (admissiblePk : PkePublicKey params → Prop) {γ : ℕ}
    (hA4 : AdmissibleKeySeededSpreadAssumptionA4 params admissiblePk
      (fun r => H.samplers.genSecret (e r)) γ)
    [Fintype (Bytes 32)]
    (pkBytes : Bytes params.pkSize)
    (hadm : let u := codec.deserializePk pkBytes
      admissiblePk ⟨H.samplers.genMat u.2, u.1⟩)
    (mBytes : Bytes 32) (ctBytes : Bytes params.ctSize) :
    (uniform (Bytes 32)).toOuterMeasure
      {r | (kopisXiphosPrimitives params codec H).pkeEncrypt r pkBytes mBytes = ctBytes} ≤
      ((2 ^ γ : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Fintype (BitVec 256) := Fintype.ofEquiv (Bytes 32) e.symm
  have hunif : uniformBitVec256.map e = uniform (Bytes 32) := by
    rw [uniformBitVec256_eq_uniform]
    exact uniform_map_bijective e e.bijective
  rw [← hunif, PMF.toOuterMeasure_map_apply]
  have hsub : e ⁻¹' {r | (kopisXiphosPrimitives params codec H).pkeEncrypt r pkBytes mBytes = ctBytes} ⊆
      (fun r => pkeEncryptFromNonce params
        ⟨H.samplers.genMat (codec.deserializePk pkBytes).2, (codec.deserializePk pkBytes).1⟩
        (codec.deserializeMsg mBytes) (H.samplers.genSecret (e r))) ⁻¹' {codec.deserializeCt ctBytes} := by
    intro r hr
    change codec.serializeCt (pkeEncryptFromNonce params _ _ _) = ctBytes at hr
    change pkeEncryptFromNonce params _ _ _ = codec.deserializeCt ctBytes
    rw [← hr, codec.deserializeCt_serializeCt]
  refine (uniformBitVec256.toOuterMeasure.mono hsub).trans ?_
  change (uniformBitVec256.toOuterMeasure
    ((fun r => pkeEncryptFromNonce params
      ⟨H.samplers.genMat (codec.deserializePk pkBytes).2, (codec.deserializePk pkBytes).1⟩
      (codec.deserializeMsg mBytes) (H.samplers.genSecret (e r))) ⁻¹' {codec.deserializeCt ctBytes})) ≤ _
  rw [← PMF.toOuterMeasure_map_apply]
  simpa using hA4.hspread _ hadm (codec.deserializeMsg mBytes) (codec.deserializeCt ctBytes)

end Xiphos.Kopis
