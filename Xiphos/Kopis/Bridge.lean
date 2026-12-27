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

This module closes the model bridge between the algebraic Kopis PKE formalization
(`Xiphos.Kopis.PKE`, `Xiphos.Kopis.Ring`), exact little-endian byte serialization
(`Xiphos.Kopis.Serialize`), the abstract Xiphos KEM specification (`Xiphos.Spec`), and the
abstract `M`-key OW-CPA / Multi-Sample Decision-MLWR security framework (`Xiphos.Security.MLWR`).

## What is here

* **Exact ciphertext masking identity and bijectivity (`compressToRTCoeff_sub_encodeMsgCoeff`,
  `compressToRT_sub_encodeMsgPoly`, `kopisMaskMsg`, `kopis_maskMsg_bijective`)**: because
  `2 ^ (logP - 1) = 2 ^ (logT - 1) * 2 ^ (logP - logT)`, subtracting `m << (logP - 1)` before
  `CompressToRt` commutes identically with right-shifting by `logP - logT`, giving
  `CompressToRt(v' - (m << (logP - 1))) = CompressToRt(v') - (m << (logT - 1))` in `R_T`. Thus
  `mask ↦ mask - (m << (logT - 1))` is a bijection on `PolyT P` for every message `m`.
* **Concrete `MKeyPkeScheme` instantiation (`kopisMKeyPkeScheme`, `kopis768MKeyPkeScheme`,
  `kopis1024MKeyPkeScheme`)**: wires `Xiphos.Kopis.PKE` directly into
  `Xiphos.Security.MKeyPkeScheme` with proven encryption equivalence
  (`kopisMKeyPkeScheme_encrypt_eq`), yielding concrete Kopis instantiations of one-shot tight
  `M`-key key replacement (`kopis_mlwr_oneshot_replace_keys_prob_le`), `M`-key list-OW-CPA
  (`kopis_mKey_listOwCpa_prob_le`), and Kopis-768 / Kopis-1024 `M`-key OW-CPA
  (`kopis768_mKey_owCpa_prob_le`, `kopis1024_mKey_owCpa_prob_le`) with exact `2 ^ (-256)`
  information-theoretic residual.
* **Concrete `XiphosPrimitives` instantiation (`KopisCodec`, `KopisHashOracles`,
  `kopisParamPrimitives`, `kopisXiphosPrimitives`, `kopis768XiphosPrimitives`,
  `kopis1024XiphosPrimitives`)**: wires Kopis PKE and exact byte serialization directly into
  `Xiphos.Spec`, parameterized only over the hash/XOF oracles and `(GenMat, GenSecret)` samplers.
* **End-to-end serialized Xiphos correctness (`kopis_xiphosDecap_xiphosEncap_eq`,
  `kopis768_xiphosDecap_xiphosEncap_eq`, `kopis1024_xiphosDecap_xiphosEncap_eq`)**: whenever
  `pkeNoiseP` lies in `[-p/4, p/4)` and the enclosing closure returns `ok d v` on the honest
  provisional key, `XiphosDecap` on the serialized ciphertext returns `some v`, together with an
  unconditional zero-secret non-vacuity witness (`kopis768_xiphosDecap_xiphosEncap_zero_secrets`).
-/

namespace Xiphos.Kopis

open Xiphos.Security Xiphos.Spec
open scoped ENNReal

/-! ## Exact `CompressToRt` message-masking commutation and bijectivity -/

/-- Message encoding `(m as R_T) << (logT - 1)` on a single bit in `ZMod P.T`. -/
def encodeMsgTCoeff (P : XiphosParams) (m : ZMod 2) : ZMod P.T :=
  ((m.val * 2 ^ (P.logT - 1) : ℕ) : ZMod P.T)

/-- Message encoding `(m as R_T) << (logT - 1)` on a message polynomial `Poly2 P`. -/
def encodeMsgTPoly (P : XiphosParams) (m : Poly2 P) : PolyT P :=
  m.map (encodeMsgTCoeff P)

/-- Ciphertext masking map in `R_T`: `mask ↦ mask - (m << (logT - 1))`. -/
def kopisMaskMsg (P : XiphosParams) (mask : PolyT P) (m : Poly2 P) : PolyT P :=
  mask - encodeMsgTPoly P m

/-- Factorization `2 ^ (logP - 1) = 2 ^ (logT - 1) * 2 ^ shiftPT`, relating the `R_p` and `R_T`
message half-modulus shifts. -/
private theorem half_p_eq_half_T_mul_shiftPT (P : XiphosParams) :
    2 ^ (P.logP - 1) = 2 ^ (P.logT - 1) * 2 ^ P.shiftPT := by
  unfold XiphosParams.shiftPT
  rw [← Nat.pow_add]
  congr 1
  have := P.hlogT_pos
  have := P.hlogT_lt_logP
  omega

/-- Half-modulus factorization `P.T = 2 * 2 ^ (logT - 1)`. -/
private theorem T_eq_two_mul_half (P : XiphosParams) :
    P.T = 2 * 2 ^ (P.logT - 1) := by
  unfold XiphosParams.T
  have h : P.logT = (P.logT - 1) + 1 := by
    have := P.hlogT_pos
    omega
  conv_lhs => rw [h]
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Adding and subtracting the half-modulus `2 ^ (logT - 1)` coincide in `ZMod P.T`. -/
private theorem add_half_T_eq_sub (P : XiphosParams) (a : ZMod P.T) :
    a + ((2 ^ (P.logT - 1) : ℕ) : ZMod P.T) = a - ((2 ^ (P.logT - 1) : ℕ) : ZMod P.T) := by
  have htwo : ((2 ^ (P.logT - 1) : ℕ) : ZMod P.T) + ((2 ^ (P.logT - 1) : ℕ) : ZMod P.T) = 0 := by
    rw [← Nat.cast_add, ← Nat.two_mul, ← T_eq_two_mul_half P, ZMod.natCast_self]
  have hneg : -((2 ^ (P.logT - 1) : ℕ) : ZMod P.T) = ((2 ^ (P.logT - 1) : ℕ) : ZMod P.T) :=
    neg_eq_iff_add_eq_zero.mpr htwo
  rw [sub_eq_add_neg, hneg]

/-- **Exact coefficient-level commutation of `CompressToRt` with message subtraction.**
Shifting out `logP - logT` bits commutes identically with subtracting `m << (logP - 1)`:
`compressToRTCoeff P (r - encodeMsgCoeff P m) = compressToRTCoeff P r - encodeMsgTCoeff P m`. -/
theorem compressToRTCoeff_sub_encodeMsgCoeff (P : XiphosParams) (r : ZMod P.p) (m : ZMod 2) :
    compressToRTCoeff P (r - encodeMsgCoeff P m) =
      compressToRTCoeff P r - encodeMsgTCoeff P m := by
  have hm : m.val = 0 ∨ m.val = 1 := by
    have := m.val_lt
    omega
  rcases hm with hm0 | hm1
  · -- `m = 0`: both encodings vanish.
    have hm_eq : m = 0 := ZMod.val_injective 2 hm0
    subst hm_eq
    simp [encodeMsgCoeff, encodeMsgTCoeff]
  · -- `m = 1`: `encodeMsgCoeff P 1 = 2 ^ (logP - 1)` is a multiple of `2 ^ shiftPT`.
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hm_eq : m = 1 := ZMod.val_injective 2 (hm1.trans hv1.symm)
    subst hm_eq
    unfold compressToRTCoeff encodeMsgCoeff encodeMsgTCoeff
    simp only [hv1, one_mul]
    set z := (r + (P.h1 : ZMod P.p)).val with hz
    have hzlt : z < P.p := ZMod.val_lt _
    set H := 2 ^ (P.logP - 1) with hH
    set S := 2 ^ P.shiftPT with hS
    set HT := 2 ^ (P.logT - 1) with hHT
    have hSpos : 0 < S := Nat.two_pow_pos P.shiftPT
    have hp2H : P.p = 2 * H := P.p_eq_two_mul_half
    have hH_fac : H = HT * S := half_p_eq_half_T_mul_shiftPT P
    -- Rewrite `(r - H) + h1` as `(r + h1) + H` using `2 * H = P.p = 0` in `ZMod P.p`.
    have hnegH : -((H : ℕ) : ZMod P.p) = ((H : ℕ) : ZMod P.p) := by
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← Nat.cast_add, ← Nat.two_mul, ← hp2H, ZMod.natCast_self]
    have hrearr : r - ((H : ℕ) : ZMod P.p) + (P.h1 : ZMod P.p) =
        (r + (P.h1 : ZMod P.p)) + ((H : ℕ) : ZMod P.p) := by
      rw [sub_eq_add_neg, hnegH, add_right_comm]
    rw [hrearr]
    have hval_add : ((r + (P.h1 : ZMod P.p)) + ((H : ℕ) : ZMod P.p)).val = (z + H) % P.p := by
      rw [ZMod.val_add, ← hz, ZMod.val_natCast_of_lt (by omega : H < P.p)]
    rw [hval_add]
    by_cases hlt : z < H
    · -- Lower half `z < p / 2`: `(z + H) % p = z + H`, adding `HT` to the quotient.
      have hmod : (z + H) % P.p = z + H := Nat.mod_eq_of_lt (by omega)
      rw [hmod, hH_fac, Nat.add_mul_div_right _ _ hSpos, Nat.cast_add]
      exact add_half_T_eq_sub P _
    · -- Upper half `p / 2 ≤ z < p`: `(z + H) % p = z - H`, subtracting `HT` from the quotient.
      have hge : H ≤ z := Nat.le_of_not_lt hlt
      have hmod : (z + H) % P.p = z - H := by
        have hdecomp : z + H = (z - H) + P.p := by omega
        rw [hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdiv_sub : (z - H) / S + HT = z / S := by
        calc (z - H) / S + HT
            = (z - H + HT * S) / S := (Nat.add_mul_div_right (z - H) HT hSpos).symm
          _ = z / S := by congr 1; omega
      rw [hmod]
      have hcast := congrArg (fun n : ℕ => (n : ZMod P.T)) hdiv_sub
      rw [Nat.cast_add] at hcast
      exact eq_sub_of_add_eq hcast

/-- **Exact polynomial-level commutation of `CompressToRt` with message subtraction:**
`compressToRT P (v' - encodeMsgPoly P m) = compressToRT P v' - encodeMsgTPoly P m`. -/
theorem compressToRT_sub_encodeMsgPoly (P : XiphosParams) (v' : PolyP P) (m : Poly2 P) :
    compressToRT P (v' - encodeMsgPoly P m) =
      kopisMaskMsg P (compressToRT P v') m := by
  ext k
  exact compressToRTCoeff_sub_encodeMsgCoeff P (v'.coeff k) (m.coeff k)

/-- **Kopis ciphertext masking bijectivity.** For every fixed message `m : Poly2 P`, the masking
map `mask ↦ kopisMaskMsg P mask m = mask - (m << (logT - 1))` is a bijection on `PolyT P`. -/
theorem kopis_maskMsg_bijective (P : XiphosParams) (m : Poly2 P) :
    Function.Bijective (fun mask => kopisMaskMsg P mask m) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun cm => cm + encodeMsgTPoly P m,
     fun mask => sub_add_cancel mask (encodeMsgTPoly P m),
     fun cm => add_sub_cancel_right cm (encodeMsgTPoly P m)⟩

/-- Direct bridge identity: the `cm` component of `pkeEncryptFromNonce` equals `kopisMaskMsg`
applied to the unmasked compressed inner product `compressToRT (b ⋅ s')`. -/
theorem pkeEncryptFromNonce_cm_eq_kopisMaskMsg (P : XiphosParams) (pk : PkePublicKey P)
    (m : Poly2 P) (s' : VecR (ZMod P.q) P.n P.ℓ) :
    (pkeEncryptFromNonce P pk m s').cm =
      kopisMaskMsg P (compressToRT P (vecDot pk.vecB (vecMap (castQP P) s'))) m :=
  compressToRT_sub_encodeMsgPoly P (vecDot pk.vecB (vecMap (castQP P) s')) m

/-! ## Concrete `MKeyPkeScheme` instantiation from Kopis PKE -/

/-- Key-generation Multi-Sample Decision-MLWR configuration for Kopis: one shared secret vector
`s ← keySecretDist` evaluated against `M` public matrices via `CompressToR10(Aᵀ * s)`. -/
def kopisKeyMlwrConfig (P : XiphosParams)
    (keySecretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MLWRConfig (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) where
  secretDist := keySecretDist
  roundProd := fun A s => compressToR10 P (matVecMul (matTranspose A) s)

/-- Concrete `Xiphos.Security.MKeyPkeScheme` constructed directly from `Xiphos.Kopis.PKE`,
discharging `maskMsg_bijective` via `kopis_maskMsg_bijective`. -/
def kopisMKeyPkeScheme (P : XiphosParams)
    (keySecretDist encSecretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) :
    MKeyPkeScheme
      (VecR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.q) P.n P.ℓ)
      (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P)
      (PolyT P)
      (Poly2 P) where
  keyCfg := kopisKeyMlwrConfig P keySecretDist
  encSecretDist := encSecretDist
  encU := fun A s' => compressToR10 P (matVecMul A s')
  encMask := fun b s' => compressToRT P (vecDot b (vecMap (castQP P) s'))
  maskMsg := kopisMaskMsg P
  maskMsg_bijective := kopis_maskMsg_bijective P

/-- Concrete Kopis-768 `MKeyPkeScheme` using exact i.i.d. `CBD_8` secret sampling
(`cbdSecretPMF xiphos768Params`). -/
noncomputable def kopis768MKeyPkeScheme :=
  kopisMKeyPkeScheme xiphos768Params
    (cbdSecretPMF xiphos768Params) (cbdSecretPMF xiphos768Params)

/-- Concrete Kopis-1024 `MKeyPkeScheme` using exact i.i.d. `CBD_6` secret sampling
(`cbdSecretPMF xiphos1024Params`). -/
noncomputable def kopis1024MKeyPkeScheme :=
  kopisMKeyPkeScheme xiphos1024Params
    (cbdSecretPMF xiphos1024Params) (cbdSecretPMF xiphos1024Params)

/-- **Exact encryption correspondence between `kopisMKeyPkeScheme` and `pkeEncryptFromNonce`.**
For every matrix `A`, public vector `b`, ephemeral secret `s'`, and message `m`, the ciphertext
tuple produced by `(kopisMKeyPkeScheme P keyDist encDist).encrypt A b s' m` agrees identically
with `pkeEncryptFromNonce P ⟨A, b⟩ m s'`. -/
theorem kopisMKeyPkeScheme_encrypt_eq (P : XiphosParams)
    (keyDist encDist : PMF (VecR (ZMod P.q) P.n P.ℓ))
    (A : MatR (ZMod P.q) P.n P.ℓ) (b : VecR (ZMod P.p) P.n P.ℓ)
    (s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    let ct := (kopisMKeyPkeScheme P keyDist encDist).encrypt A b s' m
    PkeCiphertext.mk ct.1 ct.2 = pkeEncryptFromNonce P ⟨A, b⟩ m s' := by
  dsimp only [MKeyPkeScheme.encrypt, kopisMKeyPkeScheme]
  exact congrArg (PkeCiphertext.mk _)
    (pkeEncryptFromNonce_cm_eq_kopisMaskMsg P ⟨A, b⟩ m s').symm

/-- **One-shot tight `M`-diversifier key replacement instantiated on Kopis PKE.** Replacing all
`M` Kopis public vectors `b_j = CompressToR10(A_jᵀ * s)` simultaneously with independent uniform
vectors costs one `M`-block Decision-MLWR hop with zero factor-of-`M` hybrid loss. -/
theorem kopis_mlwr_oneshot_replace_keys_prob_le (P : XiphosParams)
    (keyDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) (M : ℕ)
    (D : MLWRDistinguisher (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) M) :
    ((mlwrRealDist (kopisKeyMlwrConfig P keyDist) M).bind D.run) true ≤
      ((mlwrUniformDist (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) M).bind D.run) true +
        mlwrAdvantage (kopisKeyMlwrConfig P keyDist) M D :=
  mlwr_oneshot_replace_keys_prob_le (kopisKeyMlwrConfig P keyDist) M D

/-- **One-shot tight `M`-key list-OW-CPA instantiated directly on Kopis PKE.** Any `q`-guess
adversary against `M` diversified Kopis public keys sharing one secret `s` recovers `m* ∈ R_2`
with probability at most one `M`-block MLWR hop plus one `1`-block ciphertext MLWR hop plus
`A.maxGuesses / 2 ^ P.n`. -/
theorem kopis_mKey_listOwCpa_prob_le (P : XiphosParams)
    (keyDist encDist : PMF (VecR (ZMod P.q) P.n P.ℓ)) {M : ℕ}
    (A : MKeyListOwCpaAdversary (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (PolyT P) (Poly2 P) M) :
    (mKeyListOwCpaGame (kopisMKeyPkeScheme P keyDist encDist) A) true ≤
      mlwrAdvantage (kopisKeyMlwrConfig P keyDist) M
        (mKeyKeysDistinguisher (kopisMKeyPkeScheme P keyDist encDist) A) +
      mlwrAdvantage (kopisMKeyPkeScheme P keyDist encDist).encMlwrConfig 1
        (mKeyCtDistinguisher (kopisMKeyPkeScheme P keyDist encDist) A) +
      (A.maxGuesses : ℝ≥0∞) / ((2 ^ P.n : ℕ) : ℝ≥0∞) := by
  have h := mKey_listOwCpa_prob_le (kopisMKeyPkeScheme P keyDist encDist) A
  rwa [card_poly2 P] at h

/-- **Concrete Kopis-768 `M`-key OW-CPA security (deployed literal `2 ^ (-256)`).** Instantiates
`mKey_owCpa_prob_le` directly on `kopis768MKeyPkeScheme` with `CBD_8` secrets and exact
`2 ^ 256`-message space. -/
theorem kopis768_mKey_owCpa_prob_le {M : ℕ}
    (A : MKeyOwCpaAdversary
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (Poly2 xiphos768Params) M) :
    (mKeyOwCpaGame kopis768MKeyPkeScheme A) true ≤
      mlwrAdvantage kopis768MKeyPkeScheme.keyCfg M
        (mKeyKeysDistinguisher kopis768MKeyPkeScheme A.toListAdversary) +
      mlwrAdvantage kopis768MKeyPkeScheme.encMlwrConfig 1
        (mKeyCtDistinguisher kopis768MKeyPkeScheme A.toListAdversary) +
      ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := mKey_owCpa_prob_le kopis768MKeyPkeScheme A
  have hcard : Fintype.card (Poly2 xiphos768Params) = 2 ^ 256 := by
    rw [card_poly2]; congr 1
  rwa [hcard] at h

/-- **Concrete Kopis-1024 `M`-key OW-CPA security (deployed literal `2 ^ (-256)`).** Instantiates
`mKey_owCpa_prob_le` directly on `kopis1024MKeyPkeScheme` with `CBD_6` secrets and exact
`2 ^ 256`-message space. -/
theorem kopis1024_mKey_owCpa_prob_le {M : ℕ}
    (A : MKeyOwCpaAdversary
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (Poly2 xiphos1024Params) M) :
    (mKeyOwCpaGame kopis1024MKeyPkeScheme A) true ≤
      mlwrAdvantage kopis1024MKeyPkeScheme.keyCfg M
        (mKeyKeysDistinguisher kopis1024MKeyPkeScheme A.toListAdversary) +
      mlwrAdvantage kopis1024MKeyPkeScheme.encMlwrConfig 1
        (mKeyCtDistinguisher kopis1024MKeyPkeScheme A.toListAdversary) +
      ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := mKey_owCpa_prob_le kopis1024MKeyPkeScheme A
  have hcard : Fintype.card (Poly2 xiphos1024Params) = 2 ^ 256 := by
    rw [card_poly2]; congr 1
  rwa [hcard] at h

/-! ## Concrete `XiphosPrimitives` instantiation from Kopis PKE and `Serialize` -/

/-- Exact bijective byte-serialization codec bundle for a Kopis parameter set `params`. -/
structure KopisCodec (params : XiphosParams) where
  /-- Serialize `(vecB, matSeed)` into `Bytes params.pkSize`. -/
  serializePk : VecR (ZMod params.p) params.n params.ℓ × Bytes 32 → Bytes params.pkSize
  /-- Deserialize `Bytes params.pkSize` into `(vecB, matSeed)`. -/
  deserializePk : Bytes params.pkSize → VecR (ZMod params.p) params.n params.ℓ × Bytes 32
  /-- Round-trip: `deserializePk (serializePk x) = x`. -/
  deserializePk_serializePk : ∀ x, deserializePk (serializePk x) = x
  /-- Round-trip: `serializePk (deserializePk b) = b`. -/
  serializePk_deserializePk : ∀ b, serializePk (deserializePk b) = b
  /-- Serialize `PkeCiphertext params` into `Bytes params.ctSize`. -/
  serializeCt : PkeCiphertext params → Bytes params.ctSize
  /-- Deserialize `Bytes params.ctSize` into `PkeCiphertext params`. -/
  deserializeCt : Bytes params.ctSize → PkeCiphertext params
  /-- Round-trip: `deserializeCt (serializeCt c) = c`. -/
  deserializeCt_serializeCt : ∀ c, deserializeCt (serializeCt c) = c
  /-- Round-trip: `serializeCt (deserializeCt b) = b`. -/
  serializeCt_deserializeCt : ∀ b, serializeCt (deserializeCt b) = b
  /-- Serialize message polynomial `Poly2 params` into `Bytes 32`. -/
  serializeMsg : Poly2 params → Bytes 32
  /-- Deserialize `Bytes 32` into message polynomial `Poly2 params`. -/
  deserializeMsg : Bytes 32 → Poly2 params
  /-- Round-trip: `deserializeMsg (serializeMsg m) = m`. -/
  deserializeMsg_serializeMsg : ∀ m, deserializeMsg (serializeMsg m) = m
  /-- Round-trip: `serializeMsg (deserializeMsg b) = b`. -/
  serializeMsg_deserializeMsg : ∀ b, serializeMsg (deserializeMsg b) = b

/-- Concrete Kopis-768 serialization codec from `Xiphos.Kopis.Serialize`. -/
def kopis768Codec : KopisCodec xiphos768Params where
  serializePk := serializePk768
  deserializePk := deserializePk768
  deserializePk_serializePk := deserializePk768_serializePk768
  serializePk_deserializePk := serializePk768_deserializePk768
  serializeCt := serializeCt768
  deserializeCt := deserializeCt768
  deserializeCt_serializeCt := deserializeCt768_serializeCt768
  serializeCt_deserializeCt := serializeCt768_deserializeCt768
  serializeMsg := serializeElem1
  deserializeMsg := deserializeElem1
  deserializeMsg_serializeMsg := deserializeElem1_serializeElem1
  serializeMsg_deserializeMsg := serializeElem1_deserializeElem1

/-- Concrete Kopis-1024 serialization codec from `Xiphos.Kopis.Serialize`. -/
def kopis1024Codec : KopisCodec xiphos1024Params where
  serializePk := serializePk1024
  deserializePk := deserializePk1024
  deserializePk_serializePk := deserializePk1024_serializePk1024
  serializePk_deserializePk := serializePk1024_deserializePk1024
  serializeCt := serializeCt1024
  deserializeCt := deserializeCt1024
  deserializeCt_serializeCt := deserializeCt1024_serializeCt1024
  serializeCt_deserializeCt := serializeCt1024_deserializeCt1024
  serializeMsg := serializeElem1
  deserializeMsg := deserializeElem1
  deserializeMsg_serializeMsg := deserializeElem1_serializeElem1
  serializeMsg_deserializeMsg := serializeElem1_deserializeElem1

/-- External hash/XOF oracles and `(GenMat, GenSecret)` samplers needed to instantiate Xiphos
over concrete Kopis PKE and exact byte serialization. -/
structure KopisHashOracles (params : XiphosParams) where
  /-- Key-expansion XOF `TurboSHAKE256(sk || ℓ, 96, DOMSEP_KGEXPAND)` split into
  `(mat_seed, secret_seed, z)`. -/
  H_kg : Bytes params.skSize → Bytes 32 × Bytes 32 × Bytes 32
  /-- Diversified matrix-seed XOF `TurboSHAKE256(mat_seed || d, 32, DOMSEP_DIVERSIFY)`. -/
  H_div : Bytes 32 → Bytes params.divLen → Bytes 32
  /-- Public-key hash `TurboSHAKE256(pk_d, 32, DOMSEP_PKHASH)`. -/
  H_pk : Bytes params.pkSize → Bytes 32
  /-- Fujisaki–Okamoto hash `TurboSHAKE256(randomness || pkh_d, 64, DOMSEP_FO)`. -/
  H_fo : Bytes 32 → Bytes 32 → FoOutput (Bytes 32) (Bytes 32)
  /-- Ciphertext hash `TurboSHAKE256(ct, 32, DOMSEP_CTHASH)`. -/
  H_ct : Bytes params.ctSize → Bytes 32
  /-- Provisional shared-secret hash `TurboSHAKE256(randomness || cth, 32, DOMSEP_SHAREDSECRET)`. -/
  H_ss : Bytes 32 → Bytes 32 → Bytes 32
  /-- Fallback matrix-seed hash `TurboSHAKE256(z || cth, 32, DOMSEP_FALLBACK)`. -/
  H_fb : Bytes 32 → Bytes 32 → Bytes 32
  /-- Matrix and secret-vector samplers `(GenMat, GenSecret)` over 32-byte seeds. -/
  samplers : KopisSamplers params (Bytes 32)

/-- Parameter-indexed `ParamPrimitives` constructed directly from `Xiphos.Kopis.PKE`,
`KopisCodec`, and `KopisHashOracles`. -/
def kopisParamPrimitives (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params) : ParamPrimitives params where
  SecVec := VecR (ZMod params.q) params.n params.ℓ
  expandSk sk :=
    let triple := H.H_kg sk
    let matSeed := triple.1
    let secretSeed := triple.2.1
    let z := triple.2.2
    { s := H.samplers.genSecret secretSeed, z := z, matSeed := matSeed }
  H_div := H.H_div
  H_pk := H.H_pk
  H_fo := H.H_fo
  H_ct := H.H_ct
  H_ss := H.H_ss
  H_fb := H.H_fb
  derivePkFromRho s rho :=
    let pk := pkeDerivePublicKey params H.samplers s rho
    codec.serializePk (pk.vecB, rho)
  pkeEncrypt r pkBytes msgBytes :=
    let unpacked := codec.deserializePk pkBytes
    let matA := H.samplers.genMat unpacked.2
    let mPoly := codec.deserializeMsg msgBytes
    let ct := pkeEncrypt params H.samplers ⟨matA, unpacked.1⟩ mPoly r
    codec.serializeCt ct
  pkeDecrypt s ctBytes :=
    let ct := codec.deserializeCt ctBytes
    let mPoly := pkeDecrypt params s ct
    codec.serializeMsg mPoly

/-- Concrete `XiphosPrimitives` built from Kopis PKE and exact byte serialization. -/
def kopisXiphosPrimitives (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params) : XiphosPrimitives :=
  (kopisParamPrimitives params codec H).toPrimitives

/-- Concrete Xiphos-768 `XiphosPrimitives` wired to `Xiphos.Kopis.PKE` and `kopis768Codec`. -/
def kopis768XiphosPrimitives (H : KopisHashOracles xiphos768Params) : XiphosPrimitives :=
  kopisXiphosPrimitives xiphos768Params kopis768Codec H

/-- Concrete Xiphos-1024 `XiphosPrimitives` wired to `Xiphos.Kopis.PKE` and `kopis1024Codec`. -/
def kopis1024XiphosPrimitives (H : KopisHashOracles xiphos1024Params) : XiphosPrimitives :=
  kopisXiphosPrimitives xiphos1024Params kopis1024Codec H

/-- **End-to-end Kopis-wired Xiphos KEM correctness.** For any Kopis parameter set `params`,
bijective codec `codec`, and hash/sampler bundle `H`, whenever every coefficient of `pkeNoiseP`
for the honest encapsulation lies in `[-p/4, p/4)` and the enclosing closure returns `ok d v` on
the honest provisional key, `XiphosDecap` returns `some v`. -/
theorem kopis_xiphosDecap_xiphosEncap_eq (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params) {T : Type}
    (sk : Bytes params.skSize) (d : Bytes params.divLen) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes params.divLen) T)
    (hnoise :
      let P := kopisXiphosPrimitives params codec H
      let exp := XiphosExpandSecretKey P sk
      let rhoD := H.H_div exp.matSeed d
      let pkD := XiphosSkToPk P sk d
      let r := (H.H_fo m (H.H_pk pkD)).pkeRand
      ∀ k : Fin params.n,
        -((params.p / 4 : ℕ) : ℤ) ≤
          (pkeNoiseP params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r)
            (codec.deserializeMsg m)).coeff k ∧
        (pkeNoiseP params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r)
            (codec.deserializeMsg m)).coeff k < ((params.p / 4 : ℕ) : ℤ))
    (hdec :
      let P := kopisXiphosPrimitives params codec H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopisXiphosPrimitives params codec H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v := by
  dsimp only
  let P := kopisXiphosPrimitives params codec H
  apply xiphosDecap_xiphosEncap_eq P sk d m v decrypt _ hdec
  -- Unpack byte serialization round-trips and discharge PKE recovery via `pkeNoiseP` bounds.
  dsimp only [P, kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives,
    XiphosEncap, XiphosSkToPk, XiphosDerivePublicKey, XiphosExpandSecretKey]
  rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk]
  dsimp only [pkeEncrypt, pkeDerivePublicKey]
  have hpke :
      pkeDecrypt params (H.samplers.genSecret (H.H_kg sk).2.1)
        (pkeEncryptFromNonce params
          (pkeKeyGenFromSamples params
            (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))
            (H.samplers.genSecret (H.H_kg sk).2.1))
          (codec.deserializeMsg m)
          (H.samplers.genSecret
            (H.H_fo m
              (H.H_pk
                (codec.serializePk
                  ((pkeKeyGenFromSamples params
                      (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))
                      (H.samplers.genSecret (H.H_kg sk).2.1)).vecB,
                    H.H_div (H.H_kg sk).1 d)))).pkeRand)) =
      codec.deserializeMsg m :=
    pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds params _ _ _ _ hnoise
  have hpk_eq :
      ({ matA := H.samplers.genMat (H.H_div (H.H_kg sk).1 d),
         vecB := (pkeKeyGenFromSamples params
           (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))
           (H.samplers.genSecret (H.H_kg sk).2.1)).vecB } : PkePublicKey params) =
      pkeKeyGenFromSamples params
        (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))
        (H.samplers.genSecret (H.H_kg sk).2.1) := rfl
  rw [hpk_eq, hpke, codec.serializeMsg_deserializeMsg]

/-- **Xiphos-768 end-to-end correctness over concrete Kopis-768 PKE and `Serialize`.**
Specialization of `kopis_xiphosDecap_xiphosEncap_eq` to `kopis768XiphosPrimitives`. -/
theorem kopis768_xiphosDecap_xiphosEncap_eq (H : KopisHashOracles xiphos768Params) {T : Type}
    (sk : Bytes 32) (d : Bytes 11) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes 11) T)
    (hnoise :
      let P := kopis768XiphosPrimitives H
      let exp := XiphosExpandSecretKey P sk
      let rhoD := H.H_div exp.matSeed d
      let pkD := XiphosSkToPk P sk d
      let r := (H.H_fo m (H.H_pk pkD)).pkeRand
      ∀ k : Fin 256,
        -(256 : ℤ) ≤
          (pkeNoiseP xiphos768Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r)
            (deserializeElem1 m)).coeff k ∧
        (pkeNoiseP xiphos768Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r)
            (deserializeElem1 m)).coeff k < (256 : ℤ))
    (hdec :
      let P := kopis768XiphosPrimitives H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopis768XiphosPrimitives H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v :=
  kopis_xiphosDecap_xiphosEncap_eq xiphos768Params kopis768Codec H sk d m v decrypt hnoise hdec

/-- **Xiphos-1024 end-to-end correctness over concrete Kopis-1024 PKE and `Serialize`.**
Specialization of `kopis_xiphosDecap_xiphosEncap_eq` to `kopis1024XiphosPrimitives`. -/
theorem kopis1024_xiphosDecap_xiphosEncap_eq (H : KopisHashOracles xiphos1024Params) {T : Type}
    (sk : Bytes 32) (d : Bytes 11) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes 11) T)
    (hnoise :
      let P := kopis1024XiphosPrimitives H
      let exp := XiphosExpandSecretKey P sk
      let rhoD := H.H_div exp.matSeed d
      let pkD := XiphosSkToPk P sk d
      let r := (H.H_fo m (H.H_pk pkD)).pkeRand
      ∀ k : Fin 256,
        -(256 : ℤ) ≤
          (pkeNoiseP xiphos1024Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r)
            (deserializeElem1 m)).coeff k ∧
        (pkeNoiseP xiphos1024Params (H.samplers.genMat rhoD) exp.s (H.samplers.genSecret r)
            (deserializeElem1 m)).coeff k < (256 : ℤ))
    (hdec :
      let P := kopis1024XiphosPrimitives H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopis1024XiphosPrimitives H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v :=
  kopis_xiphosDecap_xiphosEncap_eq xiphos1024Params kopis1024Codec H sk d m v decrypt hnoise hdec

/-- **Non-vacuity witness for serialized Xiphos correctness.** When `H.samplers.genSecret`
returns the zero secret vector, `XiphosDecap` succeeds unconditionally without any noise
hypothesis, for every Kopis parameter set, bijective codec, hash oracle bundle, matrix sampler,
message, and accepting closure. -/
theorem kopis_xiphosDecap_xiphosEncap_zero_secrets (params : XiphosParams)
    (codec : KopisCodec params) (H : KopisHashOracles params)
    (hzero : ∀ seed, H.samplers.genSecret seed = fun _ => 0) {T : Type}
    (sk : Bytes params.skSize) (d : Bytes params.divLen) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes params.divLen) T)
    (hdec :
      let P := kopisXiphosPrimitives params codec H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopisXiphosPrimitives params codec H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v := by
  dsimp only
  let P := kopisXiphosPrimitives params codec H
  apply xiphosDecap_xiphosEncap_eq P sk d m v decrypt _ hdec
  dsimp only [P, kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives,
    XiphosEncap, XiphosSkToPk, XiphosDerivePublicKey, XiphosExpandSecretKey]
  rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk]
  dsimp only [pkeEncrypt, pkeDerivePublicKey]
  have hpk_eq :
      ({ matA := H.samplers.genMat (H.H_div (H.H_kg sk).1 d),
         vecB := (pkeKeyGenFromSamples params
           (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))
           (H.samplers.genSecret (H.H_kg sk).2.1)).vecB } : PkePublicKey params) =
      pkeKeyGenFromSamples params
        (H.samplers.genMat (H.H_div (H.H_kg sk).1 d))
        (H.samplers.genSecret (H.H_kg sk).2.1) := rfl
  rw [hpk_eq, hzero, hzero, pkeDecrypt_pkeEncrypt_zero_secrets, codec.serializeMsg_deserializeMsg]

/-- **Non-vacuity witness for serialized Xiphos-768 correctness.** Specialization of
`kopis_xiphosDecap_xiphosEncap_zero_secrets` to `kopis768XiphosPrimitives`. -/
theorem kopis768_xiphosDecap_xiphosEncap_zero_secrets (H : KopisHashOracles xiphos768Params)
    (hzero : ∀ seed, H.samplers.genSecret seed = fun _ => 0) {T : Type}
    (sk : Bytes 32) (d : Bytes 11) (m : Bytes 32) (v : T)
    (decrypt : Bytes 32 → ClosureResult (Bytes 11) T)
    (hdec :
      let P := kopis768XiphosPrimitives H
      decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    let P := kopis768XiphosPrimitives H
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v :=
  kopis_xiphosDecap_xiphosEncap_zero_secrets xiphos768Params kopis768Codec H hzero sk d m v
    decrypt hdec

end Xiphos.Kopis
