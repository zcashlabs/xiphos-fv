module

public import Mathlib.Tactic.NormNum
public import Xiphos.Capstones
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Spread
public import Xiphos.Kopis.SpreadBridge
public import Xiphos.Params
public import Xiphos.QROM.Capstones
public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.InteractiveQROM
public import Xiphos.QROM.LiveCapstone
public import Xiphos.Security.MLWR
public import Xiphos.Security.Model
public import Xiphos.Security.UnifiedROM
public import Xiphos.Spec

@[expose] public section

/-!
# Concrete exported configurations for Xiphos-768 and Xiphos-1024

Exports closed, named parameter-set configurations for both proposed Kopis-based Xiphos suites
(`ConcreteXiphos768MlwrCfg`, `ConcreteXiphos1024MlwrCfg`, `ConcreteXiphos768ByteCodecs`,
`ConcreteXiphos1024ByteCodecs`) and environment builders parameterized only over external
unformalized symmetric primitives (`H_kg`, `H_*`, `genMat`, `genSecret`, classical key agreement,
and AEAD): `ConcreteXiphos768EnvSpec`, `ConcreteXiphos1024EnvSpec`,
`ConcreteXiphos768UnlinkEnv`, and `ConcreteXiphos1024UnlinkEnv`.

## What this module establishes

- **Pinned secret distributions.** Both `keyCfg.secretDist` and `encSecretDist` (on `pke`,
  `bytePke`, and `encMlwrConfig`) are fixed to `cbdSecretPMF xiphos768Params` (`CBD_8`) and
  `cbdSecretPMF xiphos1024Params` (`CBD_6`), closing the free ephemeral-secret distribution gap
  in the abstract classical specialization. `MLWRConfig` has no `errDist` field because LWR error
  is deterministic rounding; `concrete_xiphos{768,1024}_dist_eq` therefore proves the exact
  `CBD` peak mass and the deterministic noise scaling `pkeNoiseQ = 8 * pkeNoiseP`.
- **Full public-key and ciphertext codecs.** Both public-key coordinates (`matSeed` and `vecB`)
  and both ciphertext coordinates (`vecBPrime` and `cm`) satisfy exact round-trip and bijectivity
  equations at specified wire lengths `992`/`1088` bytes (768) and `1312`/`1472` bytes (1024),
  reusing `Xiphos.Kopis.Serialize`. `ConcreteKopisFullQromWiring` records both ciphertext
  coordinates and projects onto `KopisQromWiring`.
- **Sampler, encryption, and decryption equations.** `genMat` and `genSecret` bind verbatim to
  `H.samplers`, `samplerDistAdvantage` binds its ideal target to `cbdSecretPMF`, wire-byte
  `pkeEncrypt` and `pkeDecrypt` match `Xiphos.Kopis.PKE`, and both the classical-ROM and QROM
  unlinkability capstones (the latter inheriting equal-seed cutoff and fixed `baseTables` /
  `sched`) specialize directly onto the exported configs.
- **Sample-count equations tied to config fields.** `mlwrScalarSamples` evaluates directly on
  `numDiversifiers` (`10 ^ 6`) and `numDiversifiers + 1` to `768000000`, `768000768`,
  `1024000000`, and `1024001024`.
- **Non-vacuity.** Replacing `encSecretDist` with any point mass `PMF.pure s₀` or with `uniform`
  strictly violates the pinned distribution equation for both parameter sets.

## Remaining external primitives and assumptions

`H_kg`, `H_div`, `H_pk`, `H_fo`, `H_ct`, `H_ss`, `H_fb`, `genMat`, `genSecret`, classical key
agreement, AEAD, `extractDiv`, and `checkNote` stay explicit inputs because the symmetric
primitives and Zcash note-plaintext layer are not formalized in Lean. All security-assumption
caveats of `Xiphos.Capstones` and `Xiphos.QROM.Capstones` (key-averaged DFR, seed-visible MLWR,
`genSecret` sampling advantage, AEAD IND-CPA/INT-CTXT, selective challenge, equal-seed cutoff in
QROM unlinkability) continue to apply unchanged.
-/

namespace Xiphos.Kopis.ConcreteConfigs

open Xiphos Xiphos.Capstones Xiphos.Kopis Xiphos.Oracle Xiphos.QROM
open Xiphos.QROM.Capstones Xiphos.Security Xiphos.Spec
open scoped ENNReal

/-! ## Finite-type instances and byte/bit-vector equivalence -/

/-- Exact equivalence between `Bytes n` and `Fin n → Fin 256`. -/
def bytesEquivFun (n : ℕ) : Bytes n ≃ (Fin n → Fin 256) where
  toFun v i := (v[i.val]).toBitVec.toFin
  invFun f := Vector.ofFn fun i => UInt8.ofBitVec (BitVec.ofFin (f i))
  left_inv v := Vector.ext fun i hi => by simp
  right_inv f := funext fun i => by simp

/-- Scoped finite-type instance on fixed-length byte arrays `Bytes n`. -/
scoped instance instFintypeBytesConcrete (n : ℕ) : Fintype (Bytes n) :=
  Fintype.ofEquiv (Fin n → Fin 256) (bytesEquivFun n).symm

/-- Scoped nonempty instance on fixed-length byte arrays `Bytes n`. -/
scoped instance instNonemptyBytesConcrete (n : ℕ) : Nonempty (Bytes n) :=
  ⟨(bytesEquivFun n).symm fun _ => 0⟩

/-- Scoped finite-type instance on Kopis matrices `MatR R n ℓ`. -/
scoped instance instFintypeMatRConcrete {R : Type*} {n ℓ : ℕ} [Fintype R] :
    Fintype (MatR R n ℓ) :=
  letI : Fintype (Poly R n) := Poly.instFintype
  letI : Fintype (VecR R n ℓ) := Pi.instFintype
  Pi.instFintype

/-- Scoped nonempty instance on Kopis matrices `MatR R n ℓ`. -/
scoped instance instNonemptyMatRConcrete {R : Type*} {n ℓ : ℕ} [Zero R] :
    Nonempty (MatR R n ℓ) :=
  ⟨fun _ _ => 0⟩

/-- Recursive little-endian packing of `n` bytes into a natural number. -/
def packBytesLE : (n : ℕ) → (Fin n → UInt8) → ℕ
  | 0, _ => 0
  | n + 1, f => (f 0).toNat + 256 * packBytesLE n (fun i => f i.succ)

/-- Recursive little-endian unpacking of a natural number into `n` bytes. -/
def unpackBytesLE : (n : ℕ) → ℕ → (Fin n → UInt8)
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cons (UInt8.ofNat (x % 256)) (unpackBytesLE n (x / 256))

/-- Little-endian packing of `n` bytes is strictly below `256 ^ n`. -/
private theorem packBytesLE_lt : ∀ (n : ℕ) (f : Fin n → UInt8), packBytesLE n f < 256 ^ n
  | 0, _ => by simp [packBytesLE]
  | n + 1, f => by
    have h0 : (f 0).toNat < 256 := (f 0).toFin.isLt
    have hih := packBytesLE_lt n (fun i => f i.succ)
    change (f 0).toNat + 256 * packBytesLE n (fun i => f i.succ) < 256 ^ n * 256
    omega

/-- Packing after unpacking restores every natural number below `256 ^ n`. -/
private theorem packBytesLE_unpackBytesLE : ∀ (n x : ℕ), x < 256 ^ n →
    packBytesLE n (unpackBytesLE n x) = x
  | 0, x, hx => by simp at hx; simp [packBytesLE, hx]
  | n + 1, x, hx => by
    have hdiv : x / 256 < 256 ^ n := by rw [pow_succ] at hx; omega
    simp only [packBytesLE, unpackBytesLE, Fin.cons_zero, Fin.cons_succ]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt x (by norm_num : 0 < 256))
    rw [hmod, packBytesLE_unpackBytesLE n (x / 256) hdiv]
    omega

/-- Unpacking after packing restores every `n`-byte tuple. -/
private theorem unpackBytesLE_packBytesLE : ∀ (n : ℕ) (f : Fin n → UInt8),
    unpackBytesLE n (packBytesLE n f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | n + 1, f => by
    have h0 : (f 0).toNat < 256 := (f 0).toFin.isLt
    have hmod : packBytesLE (n + 1) f % 256 = (f 0).toNat := by simp only [packBytesLE]; omega
    have hdiv : packBytesLE (n + 1) f / 256 = packBytesLE n (fun i => f i.succ) := by
      simp only [packBytesLE]; omega
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [unpackBytesLE, Fin.cons_zero, hmod]
      exact UInt8.ofNat_toNat
    · intro j
      simp only [unpackBytesLE, Fin.cons_succ, hdiv]
      exact congrFun (unpackBytesLE_packBytesLE n (fun k => f k.succ)) j

/-- Pointwise formula identifying `unpackBytesLE` with division by `256 ^ i`. -/
private theorem unpackBytesLE_apply : ∀ (n x : ℕ) (i : Fin n),
    unpackBytesLE n x i = UInt8.ofNat ((x / 256 ^ i.val) % 256)
  | 0, _, i => Fin.elim0 i
  | n + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp [unpackBytesLE]
    · intro j
      simp only [unpackBytesLE, Fin.cons_succ, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      exact unpackBytesLE_apply n (x / 256) j

/-- Canonical little-endian bijection between `BitVec (8 * n)` and `Bytes n`, kept parametric in
`n` so the proofs never unfold `n` recursive steps during type checking. -/
def bitVecEquivBytes (n : ℕ) : BitVec (8 * n) ≃ Bytes n where
  toFun b := Vector.ofFn (unpackBytesLE n b.toNat)
  invFun v := BitVec.ofNat (8 * n) (packBytesLE n fun i => v[i.val])
  left_inv b := by
    apply BitVec.eq_of_toNat_eq
    have hpow : 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    have hlt : b.toNat < 256 ^ n := hpow ▸ b.isLt
    have hget : (fun i : Fin n => (Vector.ofFn (unpackBytesLE n b.toNat))[i.val]) =
        unpackBytesLE n b.toNat := funext fun i => Vector.getElem_ofFn i.isLt
    rw [BitVec.toNat_ofNat, hget, packBytesLE_unpackBytesLE n b.toNat hlt]
    exact Nat.mod_eq_of_lt b.isLt
  right_inv v := by
    apply Vector.ext; intro i hi
    have hpow : 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    have hlt : packBytesLE n (fun j : Fin n => v[j.val]) < 2 ^ (8 * n) :=
      hpow ▸ packBytesLE_lt n (fun j : Fin n => v[j.val])
    rw [Vector.getElem_ofFn hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact congrFun (unpackBytesLE_packBytesLE n (fun j : Fin n => v[j.val])) ⟨i, hi⟩

/-- Canonical little-endian bijection between `BitVec 256` and `Bytes 32`. -/
def bitVec256EquivBytes32 : BitVec 256 ≃ Bytes 32 :=
  bitVecEquivBytes 32

/-- `bitVec256EquivBytes32` agrees pointwise with `Xiphos.Kopis.bitVec256ToBytes32`. -/
theorem bitVec256EquivBytes32_eq_bitVec256ToBytes32 (b : BitVec 256) :
    bitVec256EquivBytes32 b = bitVec256ToBytes32 b := by
  apply Vector.ext; intro i hi
  simp only [bitVec256EquivBytes32, bitVecEquivBytes, Equiv.coe_fn_mk, bitVec256ToBytes32,
    Vector.getElem_ofFn hi]
  rw [unpackBytesLE_apply 32 b.toNat ⟨i, hi⟩]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (i * 8) = 256 ^ i := by
    rw [Nat.mul_comm, pow_mul]; norm_num
  rw [hpow, show 2 ^ 8 = 256 by norm_num]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by norm_num : 0 < 256))

/-! ## Concrete `XiphosTypes` and external hybrid-operation bundles -/

/-- Concrete `XiphosTypes` bundle for Kopis with deployed byte widths and `Bytes 32` oracle
ranges, parameterized only by external hybrid note-encryption carrier types. -/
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
  fintypeSeed := instFintypeBytesConcrete 32
  fintypeMsg := instFintypeBytesConcrete 32
  fintypeCtHash := instFintypeBytesConcrete 32
  fintypePkHash := instFintypeBytesConcrete 32
  fintypeSharedSecret := instFintypeBytesConcrete 32
  fintypeFoRand := instFintypeBytesConcrete 32
  fintypeAeadKey := instFintypeBytesConcrete 32
  nonemptySeed := instNonemptyBytesConcrete 32
  nonemptyMsg := instNonemptyBytesConcrete 32
  nonemptyCtHash := instNonemptyBytesConcrete 32
  nonemptyPkHash := instNonemptyBytesConcrete 32
  nonemptySharedSecret := instNonemptyBytesConcrete 32
  nonemptyFoRand := instNonemptyBytesConcrete 32
  nonemptyAeadKey := instNonemptyBytesConcrete 32

/-- External hybrid note-encryption operations paired with a Kopis parameter set. -/
structure KopisHybridOps (params : XiphosParams)
    (Ivk Css Epk AeadCt Plaintext Note : Type) where
  /-- Classical key agreement `KA.Agree(ivk_c, epk)`. -/
  kaAgree : Ivk → Epk → Css
  /-- Enclosing AEAD encryption. -/
  aeadEncrypt : Bytes 32 → Plaintext → AeadCt
  /-- Enclosing AEAD decryption. -/
  aeadDecrypt : Bytes 32 → AeadCt → Option Plaintext
  /-- Diversifier extraction from a decrypted note plaintext. -/
  extractDiv : Plaintext → Bytes params.divLen
  /-- Stage-2 note check depending only on classical `ivk_c`, `epk`, and plaintext. -/
  checkNote : Ivk → Epk → Plaintext → Option Note

/-- Concrete `XiphosAlg` assembled directly from `kopisXiphosPrimitives` and external hybrid
operations without `cast` wrappers. -/
def kopisXiphosAlg (params : XiphosParams) (codec : KopisCodec params)
    (H : KopisHashOracles params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps params Ivk Css Epk AeadCt Plaintext Note) :
    XiphosAlg (kopisXiphosTypes params Ivk Css Epk AeadCt Plaintext Note) :=
  let prim := kopisXiphosPrimitives params codec H
  { derivePk := prim.derivePkFromRho
    pkSeed := fun pk => (codec.deserializePk pk).2
    pkSeed_derivePk := fun _ _ => by
      dsimp only [prim, kopisXiphosPrimitives, kopisParamPrimitives, ParamPrimitives.toPrimitives]
      exact congrArg Prod.snd (codec.deserializePk_serializePk _)
    pkeEncrypt := prim.pkeEncrypt
    pkeDecrypt := prim.pkeDecrypt
    kaAgree := hyb.kaAgree
    aeadEncrypt := hyb.aeadEncrypt
    aeadDecrypt := hyb.aeadDecrypt
    extractDiv := hyb.extractDiv
    checkNote := hyb.checkNote
    zeroDiv := prim.zeroDiv }

/-- Concrete bijective `HonestOracleCodec` at `m = 256` for `kopisXiphosTypes`. -/
def kopisOracleCodec256 (params : XiphosParams)
    (Ivk Css Epk AeadCt Plaintext Note : Type)
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note] :
    HonestOracleCodec (kopisXiphosTypes params Ivk Css Epk AeadCt Plaintext Note) 256 where
  toSeedEquiv := bitVec256EquivBytes32
  toCtHashEquiv := bitVec256EquivBytes32
  toSharedSecretEquiv := bitVec256EquivBytes32
  toPkHashEquiv := bitVec256EquivBytes32
  toFoRandEquiv := bitVec256EquivBytes32
  toAeadKeyEquiv := bitVec256EquivBytes32

/-! ## Concrete MLWR configurations and byte codecs -/

/-- Closed MLWR and multi-key PKE configuration for a Kopis parameter set at `M = 10 ^ 6`
diversifiers, pinning both key and ephemeral secret distributions to `cbdSecretPMF P`. -/
structure ConcreteKopisMlwrCfg (P : XiphosParams) (codec : KopisCodec P) where
  /-- Number of diversified public keys per secret key (`10 ^ 6`). -/
  numDiversifiers : ℕ
  /-- Key-generation secret distribution, pinned to `cbdSecretPMF P`. -/
  keySecretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)
  /-- Ideal ephemeral encryption secret distribution, pinned to `cbdSecretPMF P`. -/
  encSecretDist : PMF (VecR (ZMod P.q) P.n P.ℓ)
  /-- Multi-sample Decision-MLWR configuration for diversified public keys. -/
  keyCfg : MLWRConfig (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
    (VecR (ZMod P.p) P.n P.ℓ)
  /-- Polynomial-message `MKeyPkeScheme` over `Poly2 P`. -/
  pke : MKeyPkeScheme (VecR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.q) P.n P.ℓ)
    (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
    (PolyT P) (PolyT P) (Poly2 P)
  /-- Byte-message `MKeyPkeScheme` over `Bytes 32`. -/
  bytePke : MKeyPkeScheme (VecR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.q) P.n P.ℓ)
    (MatR (ZMod P.q) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
    (PolyT P) (PolyT P) (Bytes 32)
  /-- Single-block encryption MLWR configuration `(A, b) ↦ (encU A s', encMask b s')`. -/
  encCfg : MLWRConfig (VecR (ZMod P.q) P.n P.ℓ)
    (MatR (ZMod P.q) P.n P.ℓ × VecR (ZMod P.p) P.n P.ℓ)
    (VecR (ZMod P.p) P.n P.ℓ × PolyT P)
  /-- `numDiversifiers` equals `10 ^ 6`. -/
  numDiversifiers_eq : numDiversifiers = 10 ^ 6
  /-- `keySecretDist` equals `cbdSecretPMF P`. -/
  keySecretDist_eq : keySecretDist = cbdSecretPMF P
  /-- `encSecretDist` equals `cbdSecretPMF P`. -/
  encSecretDist_eq : encSecretDist = cbdSecretPMF P
  /-- `keyCfg` equals `kopisKeyMlwrConfig P (cbdSecretPMF P)`. -/
  keyCfg_eq : keyCfg = kopisKeyMlwrConfig P (cbdSecretPMF P)
  /-- `pke` equals `kopisMKeyPkeScheme P (cbdSecretPMF P) (cbdSecretPMF P)`. -/
  pke_eq : pke = kopisMKeyPkeScheme P (cbdSecretPMF P) (cbdSecretPMF P)
  /-- `bytePke` equals `kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)`. -/
  bytePke_eq : bytePke = kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)
  /-- `encCfg` equals `pke.encMlwrConfig`. -/
  encCfg_eq : encCfg = pke.encMlwrConfig

/-- Build a closed `ConcreteKopisMlwrCfg` for `(P, codec)` with `M = 10 ^ 6` and
`cbdSecretPMF P`. -/
noncomputable def mkConcreteKopisMlwrCfg (P : XiphosParams) (codec : KopisCodec P) :
    ConcreteKopisMlwrCfg P codec where
  numDiversifiers := 10 ^ 6
  keySecretDist := cbdSecretPMF P
  encSecretDist := cbdSecretPMF P
  keyCfg := kopisKeyMlwrConfig P (cbdSecretPMF P)
  pke := kopisMKeyPkeScheme P (cbdSecretPMF P) (cbdSecretPMF P)
  bytePke := kopisByteMKeyPkeScheme P codec (cbdSecretPMF P) (cbdSecretPMF P)
  encCfg := (kopisMKeyPkeScheme P (cbdSecretPMF P) (cbdSecretPMF P)).encMlwrConfig
  numDiversifiers_eq := rfl
  keySecretDist_eq := rfl
  encSecretDist_eq := rfl
  keyCfg_eq := rfl
  pke_eq := rfl
  bytePke_eq := rfl
  encCfg_eq := rfl

/-- Closed concrete MLWR and PKE configuration for **Xiphos-768** (`CBD_8`, `M = 10 ^ 6`). -/
noncomputable def ConcreteXiphos768MlwrCfg :
    ConcreteKopisMlwrCfg xiphos768Params kopis768Codec :=
  mkConcreteKopisMlwrCfg xiphos768Params kopis768Codec

/-- Closed concrete MLWR and PKE configuration for **Xiphos-1024** (`CBD_6`, `M = 10 ^ 6`). -/
noncomputable def ConcreteXiphos1024MlwrCfg :
    ConcreteKopisMlwrCfg xiphos1024Params kopis1024Codec :=
  mkConcreteKopisMlwrCfg xiphos1024Params kopis1024Codec

/-- Closed wire-byte codec bundle exposing both public-key coordinates (`matSeed`, `vecB`), both
ciphertext coordinates (`vecBPrime`, `cm`), message coding, and the `BitVec 256 ≃ Bytes 32`
oracle bijection. -/
structure ConcreteKopisByteCodecs (P : XiphosParams) where
  /-- Underlying `KopisCodec` from `Xiphos.Kopis.Serialize`. -/
  codec : KopisCodec P
  /-- Wire byte length of a diversified public key. -/
  pkLen : ℕ
  /-- Wire byte length of a ciphertext. -/
  ctLen : ℕ
  /-- Wire byte length of an encapsulation message. -/
  msgLen : ℕ
  /-- Wire byte length of a diversifier. -/
  divLen : ℕ
  /-- Wire byte length of a secret-key seed. -/
  skLen : ℕ
  /-- Public-key encoder `(rho, vecB) ↦ bytes`. -/
  encodePk : Bytes 32 → VecR (ZMod P.p) P.n P.ℓ → Bytes P.pkSize
  /-- Public-key decoder `bytes ↦ (rho, vecB)`. -/
  decodePk : Bytes P.pkSize → Bytes 32 × VecR (ZMod P.p) P.n P.ℓ
  /-- Extract the embedded matrix seed `rho` from an encoded public key. -/
  pkMatSeed : Bytes P.pkSize → Bytes 32
  /-- Extract the compressed vector `vecB` from an encoded public key. -/
  pkVecB : Bytes P.pkSize → VecR (ZMod P.p) P.n P.ℓ
  /-- Ciphertext encoder `(vecBPrime, cm) ↦ bytes`. -/
  encodeCt : VecR (ZMod P.p) P.n P.ℓ × PolyT P → Bytes P.ctSize
  /-- Ciphertext decoder `bytes ↦ (vecBPrime, cm)`. -/
  decodeCt : Bytes P.ctSize → VecR (ZMod P.p) P.n P.ℓ × PolyT P
  /-- Extract the compressed vector `vecBPrime` from an encoded ciphertext. -/
  ctVecBPrime : Bytes P.ctSize → VecR (ZMod P.p) P.n P.ℓ
  /-- Extract the compressed message polynomial `cm` from an encoded ciphertext. -/
  ctCm : Bytes P.ctSize → PolyT P
  /-- Message encoder `Poly2 P ↦ Bytes 32`. -/
  encodeMsg : Poly2 P → Bytes 32
  /-- Message decoder `Bytes 32 ↦ Poly2 P`. -/
  decodeMsg : Bytes 32 → Poly2 P
  /-- Bijection between 256-bit oracle outputs and `Bytes 32`. -/
  bitVec256EquivSeed : BitVec 256 ≃ Bytes 32

/-- Build a closed `ConcreteKopisByteCodecs` bundle from `(P, codec)`. -/
def mkConcreteKopisByteCodecs (P : XiphosParams) (codec : KopisCodec P) :
    ConcreteKopisByteCodecs P where
  codec := codec
  pkLen := P.pkSize
  ctLen := P.ctSize
  msgLen := 32
  divLen := P.divLen
  skLen := P.skSize
  encodePk := kopisEncodePk P codec
  decodePk bs := let p := codec.deserializePk bs; (p.2, p.1)
  pkMatSeed bs := (codec.deserializePk bs).2
  pkVecB bs := (codec.deserializePk bs).1
  encodeCt := kopisEncodeCt P codec
  decodeCt bs := let ct := codec.deserializeCt bs; (ct.vecBPrime, ct.cm)
  ctVecBPrime bs := (codec.deserializeCt bs).vecBPrime
  ctCm bs := (codec.deserializeCt bs).cm
  encodeMsg := codec.serializeMsg
  decodeMsg := codec.deserializeMsg
  bitVec256EquivSeed := bitVec256EquivBytes32

/-- Closed concrete wire-byte codecs for **Xiphos-768** (`992` B pk, `1088` B ct, `32` B msg). -/
def ConcreteXiphos768ByteCodecs : ConcreteKopisByteCodecs xiphos768Params :=
  mkConcreteKopisByteCodecs xiphos768Params kopis768Codec

/-- Closed concrete wire-byte codecs for **Xiphos-1024** (`1312` B pk, `1472` B ct, `32` B msg). -/
def ConcreteXiphos1024ByteCodecs : ConcreteKopisByteCodecs xiphos1024Params :=
  mkConcreteKopisByteCodecs xiphos1024Params kopis1024Codec

/-! ## Full QROM ciphertext and public-key wiring -/

/-- Full QROM wiring bundle extracting both public-key coordinates (`pkMatSeed`, `pkVecB`) and both
ciphertext coordinates (`ctVecBPrime`, `ctCm`), strengthening `KopisQromWiring` which projects only
`ctVecBPrime`. -/
structure ConcreteKopisFullQromWiring {T : XiphosTypes} {M m : ℕ}
    {Secret Sample CtU CtMask CtTag : Type}
    (P : XiphosParams) (codec : KopisCodec P) (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (decodeMsg : T.Msg → Poly2 P) where
  /-- Convert the bridge secret type back to `VecR (ZMod P.q) P.n P.ℓ`. -/
  secretOf : T.SecretVec → VecR (ZMod P.q) P.n P.ℓ
  /-- Extract `matSeed` from an encoded public key. -/
  pkMatSeed : T.Pk → T.Seed
  /-- Extract `vecB` from an encoded public key. -/
  pkVecB : T.Pk → VecR (ZMod P.p) P.n P.ℓ
  /-- Extract `vecBPrime` from an encoded ciphertext. -/
  ctVecBPrime : T.Ct → VecR (ZMod P.p) P.n P.ℓ
  /-- Extract `cm` from an encoded ciphertext. -/
  ctCm : T.Ct → PolyT P
  /-- Derived public keys expose their matrix seed verbatim. -/
  pkMatSeed_derivePk : ∀ (s : T.SecretVec) (rho : T.Seed),
    pkMatSeed (cfg.alg.derivePk s rho) = rho
  /-- Derived public keys carry `compressToR10 (Aᵀ * s)`. -/
  pkVecB_derivePk : ∀ (s : T.SecretVec) (rho : T.Seed),
    pkVecB (cfg.alg.derivePk s rho) =
      compressToR10 P (matVecMul (matTranspose (br.genMat rho)) (secretOf s))
  /-- Honest ciphertexts carry `compressToR10 (A * s')` in `vecBPrime`. -/
  ctVecBPrime_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (msg : T.Msg),
    ctVecBPrime (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg) =
      compressToR10 P (matVecMul (br.genMat rho) (br.genSecret r))
  /-- Honest ciphertexts carry `compressToRT (b ⋅ s' - encodeMsgPoly m)` in `cm`. -/
  ctCm_encrypt : ∀ (s : T.SecretVec) (rho : T.Seed) (r : T.FoRand) (msg : T.Msg),
    ctCm (cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg) =
      compressToRT P
        (vecDot (compressToR10 P (matVecMul (matTranspose (br.genMat rho)) (secretOf s)))
          (vecMap (castQP P) (br.genSecret r)) - encodeMsgPoly P (decodeMsg msg))

/-- Forget `pkMatSeed`, `pkVecB`, and `ctCm` to obtain
`Xiphos.Kopis.SpreadBridge.KopisQromWiring`. -/
def ConcreteKopisFullQromWiring.toKopisQromWiring {T : XiphosTypes} {M m : ℕ}
    {Secret Sample CtU CtMask CtTag : Type}
    {P : XiphosParams} {codec : KopisCodec P} {cfg : HonestQromConfig T M m}
    {br : HonestMlwrBridge (Secret := Secret)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg}
    {decodeMsg : T.Msg → Poly2 P}
    (w : ConcreteKopisFullQromWiring P codec cfg br decodeMsg) :
    Xiphos.Kopis.SpreadBridge.KopisQromWiring P cfg br where
  ctVecBPrime := w.ctVecBPrime
  ctVecBPrime_encrypt := w.ctVecBPrime_encrypt

/-! ## Concrete environment specs parameterized only over external primitives -/

/-- Build a `UnifiedConfig` from a closed `ConcreteKopisMlwrCfg` and external symmetric
primitives. -/
noncomputable def mkConcreteUnifiedConfig (P : XiphosParams) (codec : KopisCodec P)
    (H : KopisHashOracles P)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps P Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes P.divLen) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    UnifiedConfig (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
      (PolyT P) (PolyT P) (10 ^ 6) :=
  let mlwr := mkConcreteKopisMlwrCfg P codec
  let codecs := mkConcreteKopisByteCodecs P codec
  { cfg :=
      { alg := kopisXiphosAlg P codec H hyb
        pke := mlwr.bytePke
        genMat := H.samplers.genMat
        genSecret := H.samplers.genSecret
        encodePk := codecs.encodePk
        encodeCt := codecs.encodeCt
        diversifiers := divs
        challengeIdx := jStar
        ivkC := ivkC
        epkStar := epkStar
        pt0 := pt0
        pt1 := pt1 }
    encodePk_roundProd := fun _ _ => rfl
    encodeCt_encrypt := fun s rho r m =>
      kopisEncodeCt_encrypt P codec H (cbdSecretPMF P) (cbdSecretPMF P) s rho r m
    diversifiers_injective := hdivs }

/-- Build an `HonestMlwrBridge` wired directly to `mkConcreteKopisMlwrCfg`,
`mkConcreteKopisByteCodecs`, and `H.samplers`. -/
noncomputable def mkConcreteHonestMlwrBridge (P : XiphosParams) (codec : KopisCodec P)
    (H : KopisHashOracles P)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps P Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes P.divLen) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    let ucfg := mkConcreteUnifiedConfig P codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let qcfg := HonestQromConfig.ofUnifiedConfig ucfg
      (kopisOracleCodec256 P Ivk Css Epk AeadCt Plaintext Note) epkStar pt0 pt1
    HonestMlwrBridge
      (Secret := VecR (ZMod P.q) P.n P.ℓ)
      (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
      (Matrix := MatR (ZMod P.q) P.n P.ℓ)
      (Sample := VecR (ZMod P.p) P.n P.ℓ)
      (CtU := VecR (ZMod P.p) P.n P.ℓ)
      (CtMask := PolyT P) (CtTag := PolyT P) qcfg :=
  let mlwr := mkConcreteKopisMlwrCfg P codec
  let codecs := mkConcreteKopisByteCodecs P codec
  { pke := mlwr.bytePke
    genMat := H.samplers.genMat
    genSecret := H.samplers.genSecret
    encodePk := codecs.encodePk
    encodeCt := codecs.encodeCt
    secretEquiv := Equiv.refl _
    secretDist_eq := (PMF.map_id _).symm
    derivePk_eq_encodePk := fun _ _ => rfl
    encrypt_eq_pkeEncrypt := fun s rho r m =>
      (kopisEncodeCt_encrypt P codec H (cbdSecretPMF P) (cbdSecretPMF P) s rho r m).symm }

/-- Construct an `InteractiveSeededUnlinkEnv` bound directly to `ConcreteKopisMlwrCfg.keyCfg`,
`ConcreteKopisByteCodecs.bitVec256EquivSeed`, and `H.samplers.genMat`. -/
noncomputable def mkConcreteUnlinkEnv (P : XiphosParams) (codec : KopisCodec P)
    (H : KopisHashOracles P)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css]
    (udivs : UnlinkabilityDiversifiers (Bytes P.divLen) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note)) (fun _ => 256)) :
    InteractiveSeededUnlinkEnv (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
      (VecR (ZMod P.p) P.n P.ℓ) (10 ^ 6) 256 :=
  let mlwr := mkConcreteKopisMlwrCfg P codec
  let codecs := mkConcreteKopisByteCodecs P codec
  { cfg := mlwr.keyCfg
    divs := udivs
    genMat := H.samplers.genMat
    toSeedEquiv := codecs.bitVec256EquivSeed
    baseTables := baseTables }

/-- Complete concrete environment specification bundling the closed MLWR config, byte codecs,
`XiphosPrimitives`, `XiphosAlg`, `UnifiedConfig`, `HonestQromConfig`, `HonestMlwrBridge`, and
full two-coordinate QROM wiring for `(P, codec)`. -/
structure ConcreteKopisEnvSpec (P : XiphosParams) (codec : KopisCodec P)
    (H : KopisHashOracles P)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps P Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes P.divLen) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) where
  /-- Closed MLWR and multi-key PKE configuration. -/
  mlwr : ConcreteKopisMlwrCfg P codec
  /-- Closed wire-byte codec bundle. -/
  codecs : ConcreteKopisByteCodecs P
  /-- Concrete `XiphosPrimitives` wired to `codec` and `H`. -/
  primitives : XiphosPrimitives
  /-- Concrete `XiphosAlg` wired to `primitives` and `hyb`. -/
  alg : XiphosAlg (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note)
  /-- Bijective 256-bit oracle codec. -/
  oracleCodec : HonestOracleCodec (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note) 256
  /-- Classical-ROM `UnifiedConfig` with pinned `cbdSecretPMF P`. -/
  unifiedCfg : UnifiedConfig (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note)
    (VecR (ZMod P.q) P.n P.ℓ) (MatR (ZMod P.q) P.n P.ℓ)
    (VecR (ZMod P.p) P.n P.ℓ) (VecR (ZMod P.p) P.n P.ℓ)
    (PolyT P) (PolyT P) (10 ^ 6)
  /-- QROM `HonestQromConfig` derived from `unifiedCfg` and `oracleCodec`. -/
  honestQromCfg : HonestQromConfig (kopisXiphosTypes P Ivk Css Epk AeadCt Plaintext Note)
    (10 ^ 6) 256
  /-- QROM `HonestMlwrBridge` wired directly to `mlwr.bytePke`, `codecs`, and `H.samplers`. -/
  honestMlwrBridge : HonestMlwrBridge
    (Secret := VecR (ZMod P.q) P.n P.ℓ) (EncSecret := VecR (ZMod P.q) P.n P.ℓ)
    (Matrix := MatR (ZMod P.q) P.n P.ℓ) (Sample := VecR (ZMod P.p) P.n P.ℓ)
    (CtU := VecR (ZMod P.p) P.n P.ℓ) (CtMask := PolyT P) (CtTag := PolyT P)
    honestQromCfg
  /-- Full public-key and ciphertext QROM wiring (extracting both `vecBPrime` and `cm`). -/
  fullQromWiring : ConcreteKopisFullQromWiring P codec honestQromCfg honestMlwrBridge
    codecs.decodeMsg
  /-- `mlwr` matches `mkConcreteKopisMlwrCfg P codec`. -/
  mlwr_eq : mlwr = mkConcreteKopisMlwrCfg P codec
  /-- `codecs` matches `mkConcreteKopisByteCodecs P codec`. -/
  codecs_eq : codecs = mkConcreteKopisByteCodecs P codec
  /-- `primitives` matches `kopisXiphosPrimitives P codec H`. -/
  primitives_eq : primitives = kopisXiphosPrimitives P codec H
  /-- `alg` matches `kopisXiphosAlg P codec H hyb`. -/
  alg_eq : alg = kopisXiphosAlg P codec H hyb
  /-- `unifiedCfg` matches `mkConcreteUnifiedConfig`. -/
  unifiedCfg_eq : unifiedCfg =
    mkConcreteUnifiedConfig P codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1

/-- Construct a `ConcreteKopisEnvSpec` for `(P, codec)` from external primitives and challenge
parameters. -/
noncomputable def mkConcreteKopisEnvSpec (P : XiphosParams) (codec : KopisCodec P)
    (H : KopisHashOracles P)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps P Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes P.divLen) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    ConcreteKopisEnvSpec P codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1 :=
  let mlwr := mkConcreteKopisMlwrCfg P codec
  let codecs := mkConcreteKopisByteCodecs P codec
  let ucfg := mkConcreteUnifiedConfig P codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
  let ocodec := kopisOracleCodec256 P Ivk Css Epk AeadCt Plaintext Note
  let qcfg := HonestQromConfig.ofUnifiedConfig ucfg ocodec epkStar pt0 pt1
  let br := mkConcreteHonestMlwrBridge P codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
  let wiring : ConcreteKopisFullQromWiring P codec qcfg br codecs.decodeMsg :=
    { secretOf := id
      pkMatSeed := codecs.pkMatSeed
      pkVecB := codecs.pkVecB
      ctVecBPrime := codecs.ctVecBPrime
      ctCm := codecs.ctCm
      pkMatSeed_derivePk := fun _ _ => by
        dsimp only [qcfg, HonestQromConfig.ofUnifiedConfig, ucfg, mkConcreteUnifiedConfig,
          kopisXiphosAlg, kopisXiphosPrimitives, kopisParamPrimitives,
          ParamPrimitives.toPrimitives, codecs, mkConcreteKopisByteCodecs]
        exact congrArg Prod.snd (codec.deserializePk_serializePk _)
      pkVecB_derivePk := fun _ _ => by
        dsimp only [qcfg, HonestQromConfig.ofUnifiedConfig, ucfg, mkConcreteUnifiedConfig,
          kopisXiphosAlg, kopisXiphosPrimitives, kopisParamPrimitives,
          ParamPrimitives.toPrimitives, codecs, mkConcreteKopisByteCodecs, br,
          mkConcreteHonestMlwrBridge, Equiv.refl_apply, id_eq]
        exact congrArg Prod.fst (codec.deserializePk_serializePk _)
      ctVecBPrime_encrypt := fun _ _ _ _ => by
        dsimp only [qcfg, HonestQromConfig.ofUnifiedConfig, ucfg, mkConcreteUnifiedConfig,
          kopisXiphosAlg, kopisXiphosPrimitives, kopisParamPrimitives,
          ParamPrimitives.toPrimitives, codecs, mkConcreteKopisByteCodecs, br,
          mkConcreteHonestMlwrBridge, pkeEncrypt, pkeDerivePublicKey, pkeKeyGenFromSamples]
        rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk]
        rfl
      ctCm_encrypt := fun _ _ _ _ => by
        dsimp only [qcfg, HonestQromConfig.ofUnifiedConfig, ucfg, mkConcreteUnifiedConfig,
          kopisXiphosAlg, kopisXiphosPrimitives, kopisParamPrimitives,
          ParamPrimitives.toPrimitives, codecs, mkConcreteKopisByteCodecs, br,
          mkConcreteHonestMlwrBridge, pkeEncrypt, pkeDerivePublicKey, pkeKeyGenFromSamples,
          Equiv.refl_apply, id_eq]
        rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk]
        rfl }
  { mlwr := mlwr
    codecs := codecs
    primitives := kopisXiphosPrimitives P codec H
    alg := kopisXiphosAlg P codec H hyb
    oracleCodec := ocodec
    unifiedCfg := ucfg
    honestQromCfg := qcfg
    honestMlwrBridge := br
    fullQromWiring := wiring
    mlwr_eq := rfl
    codecs_eq := rfl
    primitives_eq := rfl
    alg_eq := rfl
    unifiedCfg_eq := rfl }

/-- Concrete **Xiphos-768** environment specification parameterized only over external symmetric
primitives, diversifiers, and selective challenge inputs. -/
noncomputable def ConcreteXiphos768EnvSpec (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    ConcreteKopisEnvSpec xiphos768Params kopis768Codec H hyb divs hdivs jStar ivkC epkStar
      pt0 pt1 :=
  mkConcreteKopisEnvSpec xiphos768Params kopis768Codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1

/-- Concrete **Xiphos-1024** environment specification parameterized only over external symmetric
primitives, diversifiers, and selective challenge inputs. -/
noncomputable def ConcreteXiphos1024EnvSpec (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    ConcreteKopisEnvSpec xiphos1024Params kopis1024Codec H hyb divs hdivs jStar ivkC epkStar
      pt0 pt1 :=
  mkConcreteKopisEnvSpec xiphos1024Params kopis1024Codec H hyb divs hdivs jStar ivkC epkStar
    pt0 pt1

/-- Concrete **Xiphos-768** `InteractiveSeededUnlinkEnv` bound directly to
`ConcreteXiphos768MlwrCfg`, `ConcreteXiphos768ByteCodecs`, and `H.samplers.genMat`. -/
noncomputable def ConcreteXiphos768UnlinkEnv (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css]
    (udivs : UnlinkabilityDiversifiers (Bytes 11) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note))
      (fun _ => 256)) :
    InteractiveSeededUnlinkEnv
      (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) (10 ^ 6) 256 :=
  mkConcreteUnlinkEnv xiphos768Params kopis768Codec H udivs baseTables

/-- Concrete **Xiphos-1024** `InteractiveSeededUnlinkEnv` bound directly to
`ConcreteXiphos1024MlwrCfg`, `ConcreteXiphos1024ByteCodecs`, and `H.samplers.genMat`. -/
noncomputable def ConcreteXiphos1024UnlinkEnv (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css]
    (udivs : UnlinkabilityDiversifiers (Bytes 11) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note))
      (fun _ => 256)) :
    InteractiveSeededUnlinkEnv
      (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) (10 ^ 6) 256 :=
  mkConcreteUnlinkEnv xiphos1024Params kopis1024Codec H udivs baseTables

/-! ## Distribution equations -/

/-- **Xiphos-768 distribution equations.** Pins `keyCfg.secretDist`, `pke.encSecretDist`,
`bytePke.encSecretDist`, and both `encMlwrConfig.secretDist` fields to
`cbdSecretPMF xiphos768Params` (`CBD_8`, peak `70 / 256`, min-entropy `> 1436` bits). `MLWRConfig`
carries no `errDist` field; the final conjunct records the deterministic rounding-noise scaling
`pkeNoiseQ = 8 * pkeNoiseP`. -/
theorem concrete_xiphos768_dist_eq :
    ConcreteXiphos768MlwrCfg.keyCfg.secretDist = cbdSecretPMF xiphos768Params ∧
      ConcreteXiphos768MlwrCfg.pke.encSecretDist = cbdSecretPMF xiphos768Params ∧
      ConcreteXiphos768MlwrCfg.bytePke.encSecretDist = cbdSecretPMF xiphos768Params ∧
      ConcreteXiphos768MlwrCfg.pke.encMlwrConfig.secretDist = cbdSecretPMF xiphos768Params ∧
      ConcreteXiphos768MlwrCfg.bytePke.encMlwrConfig.secretDist = cbdSecretPMF xiphos768Params ∧
      ConcreteXiphos768MlwrCfg.encCfg.secretDist = cbdSecretPMF xiphos768Params ∧
      (∀ k : Fin 9, cbdPMF xiphos768Params.μ k ≤ (70 : ℝ≥0∞) / (256 : ℝ≥0∞)) ∧
      cbdPMF xiphos768Params.μ ⟨4, by decide⟩ = (70 : ℝ≥0∞) / (256 : ℝ≥0∞) ∧
      (∀ s, cbdSecretPMF xiphos768Params s ≤ ((2 ^ 1436 : ℕ) : ℝ≥0∞)⁻¹) ∧
      (∀ A s s' m (k : Fin 256),
        (pkeNoiseQ xiphos768Params A s s' m).coeff k =
          8 * (pkeNoiseP xiphos768Params A s s' m).coeff k) := by
  have hmax := cbdPMF_max_prob_eq 8
  have hval : (Nat.choose 8 (8 / 2) : ℝ≥0∞) / (2 ^ 8 : ℝ≥0∞) = (70 : ℝ≥0∞) / (256 : ℝ≥0∞) := by
    rw [show Nat.choose 8 (8 / 2) = 70 from rfl]; norm_num
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    fun k => (hmax.1 k).trans_eq hval, hmax.2.trans hval,
    kopis768_ephemeral_min_entropy_error_bound.2.2,
    fun A s s' m k => by
      simpa [show ((2 ^ xiphos768Params.shiftQP : ℕ) : ℤ) = 8 from rfl] using
        pkeNoiseQ_eq_shift_mul_pkeNoiseP xiphos768Params A s s' m k⟩

/-- **Xiphos-1024 distribution equations.** Pins `keyCfg.secretDist`, `pke.encSecretDist`,
`bytePke.encSecretDist`, and both `encMlwrConfig.secretDist` fields to
`cbdSecretPMF xiphos1024Params` (`CBD_6`, peak `20 / 64`, min-entropy `> 1718` bits). `MLWRConfig`
carries no `errDist` field; the final conjunct records the deterministic rounding-noise scaling
`pkeNoiseQ = 8 * pkeNoiseP`. -/
theorem concrete_xiphos1024_dist_eq :
    ConcreteXiphos1024MlwrCfg.keyCfg.secretDist = cbdSecretPMF xiphos1024Params ∧
      ConcreteXiphos1024MlwrCfg.pke.encSecretDist = cbdSecretPMF xiphos1024Params ∧
      ConcreteXiphos1024MlwrCfg.bytePke.encSecretDist = cbdSecretPMF xiphos1024Params ∧
      ConcreteXiphos1024MlwrCfg.pke.encMlwrConfig.secretDist = cbdSecretPMF xiphos1024Params ∧
      ConcreteXiphos1024MlwrCfg.bytePke.encMlwrConfig.secretDist = cbdSecretPMF xiphos1024Params ∧
      ConcreteXiphos1024MlwrCfg.encCfg.secretDist = cbdSecretPMF xiphos1024Params ∧
      (∀ k : Fin 7, cbdPMF xiphos1024Params.μ k ≤ (20 : ℝ≥0∞) / (64 : ℝ≥0∞)) ∧
      cbdPMF xiphos1024Params.μ ⟨3, by decide⟩ = (20 : ℝ≥0∞) / (64 : ℝ≥0∞) ∧
      (∀ s, cbdSecretPMF xiphos1024Params s ≤ ((2 ^ 1718 : ℕ) : ℝ≥0∞)⁻¹) ∧
      (∀ A s s' m (k : Fin 256),
        (pkeNoiseQ xiphos1024Params A s s' m).coeff k =
          8 * (pkeNoiseP xiphos1024Params A s s' m).coeff k) := by
  have hmax := cbdPMF_max_prob_eq 6
  have hval : (Nat.choose 6 (6 / 2) : ℝ≥0∞) / (2 ^ 6 : ℝ≥0∞) = (20 : ℝ≥0∞) / (64 : ℝ≥0∞) := by
    rw [show Nat.choose 6 (6 / 2) = 20 from rfl]; norm_num
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    fun k => (hmax.1 k).trans_eq hval, hmax.2.trans hval,
    kopis1024_ephemeral_min_entropy_error_bound.2.2,
    fun A s s' m k => by
      simpa [show ((2 ^ xiphos1024Params.shiftQP : ℕ) : ℤ) = 8 from rfl] using
        pkeNoiseQ_eq_shift_mul_pkeNoiseP xiphos1024Params A s s' m k⟩

/-! ## Full public-key, ciphertext, and message codec equations -/

/-- Generic round-trip and bijectivity proof for `ConcreteKopisByteCodecs.encodePk`. -/
private theorem concrete_pk_codec_laws (P : XiphosParams) (codec : KopisCodec P) :
    let c := mkConcreteKopisByteCodecs P codec
    (∀ rho b, c.decodePk (c.encodePk rho b) = (rho, b)) ∧
      (∀ bs, c.encodePk (c.decodePk bs).1 (c.decodePk bs).2 = bs) ∧
      (∀ rho b, c.pkMatSeed (c.encodePk rho b) = rho) ∧
      (∀ rho b, c.pkVecB (c.encodePk rho b) = b) ∧
      (∀ bs, c.encodePk (c.pkMatSeed bs) (c.pkVecB bs) = bs) ∧
      Function.Bijective (fun p : Bytes 32 × VecR (ZMod P.p) P.n P.ℓ => c.encodePk p.1 p.2) := by
  intro c
  have hlr : ∀ p : Bytes 32 × VecR (ZMod P.p) P.n P.ℓ, c.decodePk (c.encodePk p.1 p.2) = p :=
    fun ⟨rho, b⟩ => by
      change (let u := codec.deserializePk (codec.serializePk (b, rho)); (u.2, u.1)) = (rho, b)
      rw [codec.deserializePk_serializePk]
  have hrl : ∀ bs, c.encodePk (c.decodePk bs).1 (c.decodePk bs).2 = bs := fun bs => by
    change codec.serializePk ((codec.deserializePk bs).1, (codec.deserializePk bs).2) = bs
    exact codec.serializePk_deserializePk bs
  exact ⟨fun rho b => hlr (rho, b), hrl,
    fun rho b => congrArg Prod.fst (hlr (rho, b)),
    fun rho b => congrArg Prod.snd (hlr (rho, b)),
    hrl,
    Function.bijective_iff_has_inverse.mpr ⟨c.decodePk, hlr, hrl⟩⟩

/-- Generic round-trip and bijectivity proof for `ConcreteKopisByteCodecs.encodeCt`. -/
private theorem concrete_ct_codec_laws (P : XiphosParams) (codec : KopisCodec P) :
    let c := mkConcreteKopisByteCodecs P codec
    (∀ b' cm, c.decodeCt (c.encodeCt (b', cm)) = (b', cm)) ∧
      (∀ bs, c.encodeCt (c.decodeCt bs) = bs) ∧
      (∀ b' cm, c.ctVecBPrime (c.encodeCt (b', cm)) = b') ∧
      (∀ b' cm, c.ctCm (c.encodeCt (b', cm)) = cm) ∧
      (∀ bs, c.encodeCt (c.ctVecBPrime bs, c.ctCm bs) = bs) ∧
      Function.Bijective c.encodeCt := by
  intro c
  have hlr : ∀ p : VecR (ZMod P.p) P.n P.ℓ × PolyT P, c.decodeCt (c.encodeCt p) = p :=
    fun ⟨b', cm⟩ => by
      change (let ct := codec.deserializeCt (codec.serializeCt ⟨b', cm⟩); (ct.vecBPrime, ct.cm)) =
        (b', cm)
      rw [codec.deserializeCt_serializeCt]
  have hrl : ∀ bs, c.encodeCt (c.decodeCt bs) = bs := fun bs => by
    change codec.serializeCt ⟨(codec.deserializeCt bs).vecBPrime, (codec.deserializeCt bs).cm⟩ = bs
    exact codec.serializeCt_deserializeCt bs
  exact ⟨fun b' cm => hlr (b', cm), hrl,
    fun b' cm => congrArg Prod.fst (hlr (b', cm)),
    fun b' cm => congrArg Prod.snd (hlr (b', cm)),
    hrl,
    Function.bijective_iff_has_inverse.mpr ⟨c.decodeCt, hlr, hrl⟩⟩

/-- **Xiphos-768 full public-key, ciphertext, and message codec equations** (`992` B pk with both
`matSeed` and `vecB`, `1088` B ct with both `vecBPrime` and `cm`, and `32` B msg), reusing
`Xiphos.Kopis.Serialize`. -/
theorem concrete_xiphos768_codec_eq :
    let c := ConcreteXiphos768ByteCodecs
    c.pkLen = 992 ∧ c.ctLen = 1088 ∧ c.msgLen = 32 ∧ c.divLen = 11 ∧ c.skLen = 32 ∧
      (∀ rho b, c.decodePk (c.encodePk rho b) = (rho, b)) ∧
      (∀ bs, c.encodePk (c.pkMatSeed bs) (c.pkVecB bs) = bs) ∧
      (∀ rho b, c.pkMatSeed (c.encodePk rho b) = rho ∧ c.pkVecB (c.encodePk rho b) = b) ∧
      Function.Bijective serializePk768 ∧
      (∀ bs : ByteArr 992, serializePk768 (deserializePk768 bs) = bs) ∧
      (∀ b' cm, c.decodeCt (c.encodeCt (b', cm)) = (b', cm)) ∧
      (∀ bs, c.encodeCt (c.ctVecBPrime bs, c.ctCm bs) = bs) ∧
      (∀ b' cm, c.ctVecBPrime (c.encodeCt (b', cm)) = b' ∧ c.ctCm (c.encodeCt (b', cm)) = cm) ∧
      Function.Bijective serializeCt768 ∧
      Function.Bijective c.encodeCt ∧
      (∀ m, c.decodeMsg (c.encodeMsg m) = m) ∧
      (∀ bs, c.encodeMsg (c.decodeMsg bs) = bs) ∧
      Function.Bijective c.encodeMsg := by
  have hpk := concrete_pk_codec_laws xiphos768Params kopis768Codec
  have hct := concrete_ct_codec_laws xiphos768Params kopis768Codec
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    hpk.1, hpk.2.2.2.2.1, fun rho b => ⟨hpk.2.2.1 rho b, hpk.2.2.2.1 rho b⟩,
    kopis768_every_992_byte_pk_valid.1, kopis768_every_992_byte_pk_valid.2,
    hct.1, hct.2.2.2.2.1, fun b' cm => ⟨hct.2.2.1 b' cm, hct.2.2.2.1 b' cm⟩,
    serializeCt768_bijective, hct.2.2.2.2.2,
    deserializeElem1_serializeElem1, serializeElem1_deserializeElem1, serializeElem1_bijective⟩

/-- **Xiphos-1024 full public-key, ciphertext, and message codec equations** (`1312` B pk with both
`matSeed` and `vecB`, `1472` B ct with both `vecBPrime` and `cm`, and `32` B msg), reusing
`Xiphos.Kopis.Serialize`. -/
theorem concrete_xiphos1024_codec_eq :
    let c := ConcreteXiphos1024ByteCodecs
    c.pkLen = 1312 ∧ c.ctLen = 1472 ∧ c.msgLen = 32 ∧ c.divLen = 11 ∧ c.skLen = 32 ∧
      (∀ rho b, c.decodePk (c.encodePk rho b) = (rho, b)) ∧
      (∀ bs, c.encodePk (c.pkMatSeed bs) (c.pkVecB bs) = bs) ∧
      (∀ rho b, c.pkMatSeed (c.encodePk rho b) = rho ∧ c.pkVecB (c.encodePk rho b) = b) ∧
      Function.Bijective serializePk1024 ∧
      (∀ bs : ByteArr 1312, serializePk1024 (deserializePk1024 bs) = bs) ∧
      (∀ b' cm, c.decodeCt (c.encodeCt (b', cm)) = (b', cm)) ∧
      (∀ bs, c.encodeCt (c.ctVecBPrime bs, c.ctCm bs) = bs) ∧
      (∀ b' cm, c.ctVecBPrime (c.encodeCt (b', cm)) = b' ∧ c.ctCm (c.encodeCt (b', cm)) = cm) ∧
      Function.Bijective serializeCt1024 ∧
      Function.Bijective c.encodeCt ∧
      (∀ m, c.decodeMsg (c.encodeMsg m) = m) ∧
      (∀ bs, c.encodeMsg (c.decodeMsg bs) = bs) ∧
      Function.Bijective c.encodeMsg := by
  have hpk := concrete_pk_codec_laws xiphos1024Params kopis1024Codec
  have hct := concrete_ct_codec_laws xiphos1024Params kopis1024Codec
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    hpk.1, hpk.2.2.2.2.1, fun rho b => ⟨hpk.2.2.1 rho b, hpk.2.2.2.1 rho b⟩,
    kopis1024_every_1312_byte_pk_valid.1, kopis1024_every_1312_byte_pk_valid.2,
    hct.1, hct.2.2.2.2.1, fun b' cm => ⟨hct.2.2.1 b' cm, hct.2.2.2.1 b' cm⟩,
    serializeCt1024_bijective, hct.2.2.2.2.2,
    deserializeElem1_serializeElem1, serializeElem1_deserializeElem1, serializeElem1_bijective⟩

/-! ## Scalar sample-count equations tied to concrete config fields -/

/-- **Xiphos-768 scalar sample-count equations** tied directly to `xiphos768Params` and
`ConcreteXiphos768MlwrCfg.numDiversifiers` (`768 * 10 ^ 6 = 768000000` and
`768 * (10 ^ 6 + 1) = 768000768`). -/
theorem concrete_xiphos768_sample_counts :
    xiphos768Params.ℓ * xiphos768Params.n = 768 ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n
        ConcreteXiphos768MlwrCfg.numDiversifiers = 768 * 10 ^ 6 ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n
        ConcreteXiphos768MlwrCfg.numDiversifiers = 768000000 ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n
        (ConcreteXiphos768MlwrCfg.numDiversifiers + 1) = 768 * (10 ^ 6 + 1) ∧
      768 * (10 ^ 6 + 1) = 768000768 :=
  ⟨rfl, rfl, xiphos768_samples_eq, rfl, rfl⟩

/-- **Xiphos-1024 scalar sample-count equations** tied directly to `xiphos1024Params` and
`ConcreteXiphos1024MlwrCfg.numDiversifiers` (`1024 * 10 ^ 6 = 1024000000` and
`1024 * (10 ^ 6 + 1) = 1024001024`). -/
theorem concrete_xiphos1024_sample_counts :
    xiphos1024Params.ℓ * xiphos1024Params.n = 1024 ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n
        ConcreteXiphos1024MlwrCfg.numDiversifiers = 1024 * 10 ^ 6 ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n
        ConcreteXiphos1024MlwrCfg.numDiversifiers = 1024000000 ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n
        (ConcreteXiphos1024MlwrCfg.numDiversifiers + 1) = 1024 * (10 ^ 6 + 1) ∧
      1024 * (10 ^ 6 + 1) = 1024001024 :=
  ⟨rfl, rfl, xiphos1024_samples_eq, rfl, rfl⟩

/-! ## Encryption, decryption, sampler, and wire-codec equations -/

/-- Generic encryption, decryption, sampler, and full-codec equations for
`mkConcreteKopisEnvSpec`. -/
private theorem concrete_env_equations_aux (P : XiphosParams) (codec : KopisCodec P)
    (H : KopisHashOracles P)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps P Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes P.divLen) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    let env := mkConcreteKopisEnvSpec P codec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    env.unifiedCfg.cfg.pke.keyCfg.secretDist = cbdSecretPMF P ∧
      env.unifiedCfg.cfg.pke.encSecretDist = cbdSecretPMF P ∧
      env.unifiedCfg.cfg.genMat = H.samplers.genMat ∧
      env.unifiedCfg.cfg.genSecret = H.samplers.genSecret ∧
      env.honestMlwrBridge.genMat = H.samplers.genMat ∧
      env.honestMlwrBridge.genSecret = H.samplers.genSecret ∧
      env.honestMlwrBridge.pke.encSecretDist = cbdSecretPMF P ∧
      (∀ D, samplerDistAdvantage env.honestMlwrBridge.genSecret
          env.honestMlwrBridge.pke.encSecretDist D =
        samplerDistAdvantage H.samplers.genSecret (cbdSecretPMF P) D) ∧
      (∀ s rho r m,
        env.codecs.decodeCt (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m) =
          env.mlwr.bytePke.encrypt (H.samplers.genMat rho)
            (env.mlwr.keyCfg.roundProd (H.samplers.genMat rho) s) (H.samplers.genSecret r) m) ∧
      (∀ s rho r m,
        let ct := pkeEncrypt P H.samplers
          (pkeDerivePublicKey P H.samplers s rho) (env.codecs.decodeMsg m) r
        env.alg.pkeEncrypt r (env.alg.derivePk s rho) m =
          env.codecs.encodeCt (ct.vecBPrime, ct.cm)) ∧
      (∀ s rho r m,
        (env.fullQromWiring.ctVecBPrime (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m),
         env.fullQromWiring.ctCm (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m)) =
          let ct := pkeEncrypt P H.samplers
            (pkeDerivePublicKey P H.samplers s rho) (env.codecs.decodeMsg m) r
          (ct.vecBPrime, ct.cm)) ∧
      (∀ s ctBytes,
        env.alg.pkeDecrypt s ctBytes =
          env.codecs.encodeMsg (pkeDecrypt P s (codec.deserializeCt ctBytes))) ∧
      (∀ s rho r m,
        (∀ k : Fin P.n,
          -((P.p / 4 : ℕ) : ℤ) ≤
            (pkeNoiseP P (H.samplers.genMat rho) s (H.samplers.genSecret r)
              (env.codecs.decodeMsg m)).coeff k ∧
          (pkeNoiseP P (H.samplers.genMat rho) s (H.samplers.genSecret r)
              (env.codecs.decodeMsg m)).coeff k < ((P.p / 4 : ℕ) : ℤ)) →
        env.alg.pkeDecrypt s (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m) = m) := by
  intro env
  have hct_laws := concrete_ct_codec_laws P codec
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro s rho r m
    have henc := kopisEncodeCt_encrypt P codec H (cbdSecretPMF P) (cbdSecretPMF P) s rho r m
    change env.codecs.decodeCt ((kopisXiphosPrimitives P codec H).pkeEncrypt r
        ((kopisXiphosPrimitives P codec H).derivePkFromRho s rho) m) = _
    rw [← henc]
    exact hct_laws.1 _ _
  · intro s rho r m
    change codec.serializeCt (pkeEncrypt P H.samplers
      ⟨H.samplers.genMat (codec.deserializePk (codec.serializePk _)).2,
       (codec.deserializePk (codec.serializePk _)).1⟩ (codec.deserializeMsg m) r) = _
    rw [codec.deserializePk_serializePk]; rfl
  · intro s rho r m
    exact Prod.ext
      (env.fullQromWiring.ctVecBPrime_encrypt s rho r m)
      (env.fullQromWiring.ctCm_encrypt s rho r m)
  · intro s rho r m hnoise
    change codec.serializeMsg (pkeDecrypt P s (codec.deserializeCt (codec.serializeCt
      (pkeEncrypt P H.samplers
        ⟨H.samplers.genMat (codec.deserializePk (codec.serializePk _)).2,
         (codec.deserializePk (codec.serializePk _)).1⟩ (codec.deserializeMsg m) r)))) = m
    rw [codec.deserializeCt_serializeCt, codec.deserializePk_serializePk]
    have hpke := pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds P
      (H.samplers.genMat rho) s (H.samplers.genSecret r) (codec.deserializeMsg m) hnoise
    exact (congrArg codec.serializeMsg hpke).trans (codec.serializeMsg_deserializeMsg m)

/-- **Xiphos-768 sampler, encryption, full ciphertext, and decryption equations.** Ties
`ConcreteXiphos768EnvSpec` directly to `cbdSecretPMF xiphos768Params`, `H.samplers`,
`ConcreteXiphos768ByteCodecs`, `ConcreteXiphos768MlwrCfg`, and `Xiphos.Kopis.PKE`. -/
theorem concrete_xiphos768_env_equations (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    let env := ConcreteXiphos768EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    env.unifiedCfg.cfg.pke.keyCfg.secretDist = cbdSecretPMF xiphos768Params ∧
      env.unifiedCfg.cfg.pke.encSecretDist = cbdSecretPMF xiphos768Params ∧
      env.unifiedCfg.cfg.genMat = H.samplers.genMat ∧
      env.unifiedCfg.cfg.genSecret = H.samplers.genSecret ∧
      env.honestMlwrBridge.genMat = H.samplers.genMat ∧
      env.honestMlwrBridge.genSecret = H.samplers.genSecret ∧
      env.honestMlwrBridge.pke.encSecretDist = cbdSecretPMF xiphos768Params ∧
      (∀ D, samplerDistAdvantage env.honestMlwrBridge.genSecret
          env.honestMlwrBridge.pke.encSecretDist D =
        samplerDistAdvantage H.samplers.genSecret (cbdSecretPMF xiphos768Params) D) ∧
      (∀ s rho r m,
        env.codecs.decodeCt (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m) =
          env.mlwr.bytePke.encrypt (H.samplers.genMat rho)
            (env.mlwr.keyCfg.roundProd (H.samplers.genMat rho) s) (H.samplers.genSecret r) m) ∧
      (∀ s rho r m,
        let ct := pkeEncrypt xiphos768Params H.samplers
          (pkeDerivePublicKey xiphos768Params H.samplers s rho) (env.codecs.decodeMsg m) r
        env.alg.pkeEncrypt r (env.alg.derivePk s rho) m =
          env.codecs.encodeCt (ct.vecBPrime, ct.cm)) ∧
      (∀ s rho r m,
        (env.fullQromWiring.ctVecBPrime (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m),
         env.fullQromWiring.ctCm (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m)) =
          let ct := pkeEncrypt xiphos768Params H.samplers
            (pkeDerivePublicKey xiphos768Params H.samplers s rho) (env.codecs.decodeMsg m) r
          (ct.vecBPrime, ct.cm)) ∧
      (∀ s ctBytes,
        env.alg.pkeDecrypt s ctBytes =
          env.codecs.encodeMsg
            (pkeDecrypt xiphos768Params s (kopis768Codec.deserializeCt ctBytes))) ∧
      (∀ s rho r m,
        (∀ k : Fin 256,
          -(256 : ℤ) ≤
            (pkeNoiseP xiphos768Params (H.samplers.genMat rho) s (H.samplers.genSecret r)
              (env.codecs.decodeMsg m)).coeff k ∧
          (pkeNoiseP xiphos768Params (H.samplers.genMat rho) s (H.samplers.genSecret r)
              (env.codecs.decodeMsg m)).coeff k < (256 : ℤ)) →
        env.alg.pkeDecrypt s (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m) = m) :=
  concrete_env_equations_aux xiphos768Params kopis768Codec H hyb divs hdivs jStar ivkC epkStar
    pt0 pt1

/-- **Xiphos-1024 sampler, encryption, full ciphertext, and decryption equations.** Ties
`ConcreteXiphos1024EnvSpec` directly to `cbdSecretPMF xiphos1024Params`, `H.samplers`,
`ConcreteXiphos1024ByteCodecs`, `ConcreteXiphos1024MlwrCfg`, and `Xiphos.Kopis.PKE`. -/
theorem concrete_xiphos1024_env_equations (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext) :
    let env := ConcreteXiphos1024EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    env.unifiedCfg.cfg.pke.keyCfg.secretDist = cbdSecretPMF xiphos1024Params ∧
      env.unifiedCfg.cfg.pke.encSecretDist = cbdSecretPMF xiphos1024Params ∧
      env.unifiedCfg.cfg.genMat = H.samplers.genMat ∧
      env.unifiedCfg.cfg.genSecret = H.samplers.genSecret ∧
      env.honestMlwrBridge.genMat = H.samplers.genMat ∧
      env.honestMlwrBridge.genSecret = H.samplers.genSecret ∧
      env.honestMlwrBridge.pke.encSecretDist = cbdSecretPMF xiphos1024Params ∧
      (∀ D, samplerDistAdvantage env.honestMlwrBridge.genSecret
          env.honestMlwrBridge.pke.encSecretDist D =
        samplerDistAdvantage H.samplers.genSecret (cbdSecretPMF xiphos1024Params) D) ∧
      (∀ s rho r m,
        env.codecs.decodeCt (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m) =
          env.mlwr.bytePke.encrypt (H.samplers.genMat rho)
            (env.mlwr.keyCfg.roundProd (H.samplers.genMat rho) s) (H.samplers.genSecret r) m) ∧
      (∀ s rho r m,
        let ct := pkeEncrypt xiphos1024Params H.samplers
          (pkeDerivePublicKey xiphos1024Params H.samplers s rho) (env.codecs.decodeMsg m) r
        env.alg.pkeEncrypt r (env.alg.derivePk s rho) m =
          env.codecs.encodeCt (ct.vecBPrime, ct.cm)) ∧
      (∀ s rho r m,
        (env.fullQromWiring.ctVecBPrime (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m),
         env.fullQromWiring.ctCm (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m)) =
          let ct := pkeEncrypt xiphos1024Params H.samplers
            (pkeDerivePublicKey xiphos1024Params H.samplers s rho) (env.codecs.decodeMsg m) r
          (ct.vecBPrime, ct.cm)) ∧
      (∀ s ctBytes,
        env.alg.pkeDecrypt s ctBytes =
          env.codecs.encodeMsg
            (pkeDecrypt xiphos1024Params s (kopis1024Codec.deserializeCt ctBytes))) ∧
      (∀ s rho r m,
        (∀ k : Fin 256,
          -(256 : ℤ) ≤
            (pkeNoiseP xiphos1024Params (H.samplers.genMat rho) s (H.samplers.genSecret r)
              (env.codecs.decodeMsg m)).coeff k ∧
          (pkeNoiseP xiphos1024Params (H.samplers.genMat rho) s (H.samplers.genSecret r)
              (env.codecs.decodeMsg m)).coeff k < (256 : ℤ)) →
        env.alg.pkeDecrypt s (env.alg.pkeEncrypt r (env.alg.derivePk s rho) m) = m) :=
  concrete_env_equations_aux xiphos1024Params kopis1024Codec H hyb divs hdivs jStar ivkC epkStar
    pt0 pt1

/-- **Xiphos-768 idealized-`H_kg` bridge specialized to `ConcreteXiphos768MlwrCfg`.** -/
theorem concrete_xiphos768_idealHkg_to_modelKeyDist_le
    (genSecret : Bytes 32 →
      VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
    (D : Bytes 32 × VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ ×
      Bytes 32 → PMF Bool) :
    pmfDist ((kopisIdealHkgKeyDist xiphos768Params genSecret).bind D)
      ((kopisModelKeyDist xiphos768Params ConcreteXiphos768MlwrCfg.keyCfg.secretDist).bind D) ≤
      samplerDistAdvantage genSecret (cbdSecretPMF xiphos768Params)
        (fun s => (uniform (Bytes 32)).bind fun matSeed =>
          (uniform (Bytes 32)).bind fun z => D (matSeed, s, z)) :=
  kopis_idealHkg_to_modelKeyDist_le xiphos768Params genSecret (cbdSecretPMF xiphos768Params) D

/-- **Xiphos-1024 idealized-`H_kg` bridge specialized to `ConcreteXiphos1024MlwrCfg`.** -/
theorem concrete_xiphos1024_idealHkg_to_modelKeyDist_le
    (genSecret : Bytes 32 →
      VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
    (D : Bytes 32 × VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ ×
      Bytes 32 → PMF Bool) :
    pmfDist ((kopisIdealHkgKeyDist xiphos1024Params genSecret).bind D)
      ((kopisModelKeyDist xiphos1024Params ConcreteXiphos1024MlwrCfg.keyCfg.secretDist).bind D) ≤
      samplerDistAdvantage genSecret (cbdSecretPMF xiphos1024Params)
        (fun s => (uniform (Bytes 32)).bind fun matSeed =>
          (uniform (Bytes 32)).bind fun z => D (matSeed, s, z)) :=
  kopis_idealHkg_to_modelKeyDist_le xiphos1024Params genSecret (cbdSecretPMF xiphos1024Params) D

/-! ## Concrete unlinkability wrapper and capstone instantiations -/

/-- **Xiphos-768 concrete unlinkability environment equations.** Ties `ConcreteXiphos768UnlinkEnv`
to `ConcreteXiphos768MlwrCfg.keyCfg`, `cbdSecretPMF xiphos768Params`, `H.samplers.genMat`,
`ConcreteXiphos768ByteCodecs.bitVec256EquivSeed`, and `768000768` scalar samples per key. -/
theorem concrete_xiphos768_unlink_env_eq (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (udivs : UnlinkabilityDiversifiers (Bytes 11) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note))
      (fun _ => 256)) :
    let E := ConcreteXiphos768UnlinkEnv H udivs baseTables
    E.cfg = ConcreteXiphos768MlwrCfg.keyCfg ∧
      E.cfg.secretDist = cbdSecretPMF xiphos768Params ∧
      E.genMat = H.samplers.genMat ∧
      E.toSeedEquiv = ConcreteXiphos768ByteCodecs.bitVec256EquivSeed ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n
        (ConcreteXiphos768MlwrCfg.numDiversifiers + 1) = 768000768 ∧
      (∀ s rho,
        ConcreteXiphos768ByteCodecs.encodePk rho (E.cfg.roundProd (E.genMat rho) s) =
          (kopisXiphosAlg xiphos768Params kopis768Codec H hyb).derivePk s rho) :=
  ⟨rfl, rfl, rfl, rfl, xiphos768_unlink_samples_eq, fun _ _ => rfl⟩

/-- **Xiphos-1024 concrete unlinkability environment equations.** Ties
`ConcreteXiphos1024UnlinkEnv` to `ConcreteXiphos1024MlwrCfg.keyCfg`,
`cbdSecretPMF xiphos1024Params`, `H.samplers.genMat`,
`ConcreteXiphos1024ByteCodecs.bitVec256EquivSeed`, and `1024001024` scalar samples per key. -/
theorem concrete_xiphos1024_unlink_env_eq (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (udivs : UnlinkabilityDiversifiers (Bytes 11) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note))
      (fun _ => 256)) :
    let E := ConcreteXiphos1024UnlinkEnv H udivs baseTables
    E.cfg = ConcreteXiphos1024MlwrCfg.keyCfg ∧
      E.cfg.secretDist = cbdSecretPMF xiphos1024Params ∧
      E.genMat = H.samplers.genMat ∧
      E.toSeedEquiv = ConcreteXiphos1024ByteCodecs.bitVec256EquivSeed ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n
        (ConcreteXiphos1024MlwrCfg.numDiversifiers + 1) = 1024001024 ∧
      (∀ s rho,
        ConcreteXiphos1024ByteCodecs.encodePk rho (E.cfg.roundProd (E.genMat rho) s) =
          (kopisXiphosAlg xiphos1024Params kopis1024Codec H hyb).derivePk s rho) :=
  ⟨rfl, rfl, rfl, rfl, xiphos1024_unlink_samples_eq, fun _ _ => rfl⟩

/-- **Concrete Xiphos-768 QROM unlinkability capstone** specialized directly to
`ConcreteXiphos768UnlinkEnv`, discharging `|Seed| = 2 ^ 256` and recording the pinned
`CBD_8` distribution and `768000768` scalar sample count. Same equal-seed cutoff and fixed
schedule caveats as `xiphos768_qrom_unlinkability_capstone`. -/
theorem concrete_xiphos768_qrom_unlinkability_capstone (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note W : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css] [Fintype W] [DecidableEq W]
    (udivs : UnlinkabilityDiversifiers (Bytes 11) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note))
      (fun _ => 256))
    (A : InteractiveSeededUnlinkQAdv
      (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ) (10 ^ 6) 256 W) :
    let E := ConcreteXiphos768UnlinkEnv H udivs baseTables
    E.cfg.secretDist = cbdSecretPMF xiphos768Params ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n
        (ConcreteXiphos768MlwrCfg.numDiversifiers + 1) = 768000768 ∧
      E.probQromGuessNoColl A ≤
        (1 / 2 : ℝ) + (2 ^ 256 : ℝ)⁻¹ +
          4 * (totalQueryCount A.sched .H_div : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist1 (Bytes 32)
              (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
              (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal := by
  intro E
  have h := xiphos768_qrom_unlinkability_capstone E A card_bytes32
  exact ⟨rfl, h.1, h.2⟩

/-- **Concrete Xiphos-1024 QROM unlinkability capstone** specialized directly to
`ConcreteXiphos1024UnlinkEnv`, discharging `|Seed| = 2 ^ 256` and recording the pinned
`CBD_6` distribution and `1024001024` scalar sample count. Same equal-seed cutoff and fixed
schedule caveats as `xiphos1024_qrom_unlinkability_capstone`. -/
theorem concrete_xiphos1024_qrom_unlinkability_capstone (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note W : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Epk] [Fintype AeadCt] [Fintype Css] [Fintype W] [DecidableEq W]
    (udivs : UnlinkabilityDiversifiers (Bytes 11) (10 ^ 6))
    (baseTables : MultiTables XiphosOracleId
      (xiphosQDom (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note))
      (fun _ => 256))
    (A : InteractiveSeededUnlinkQAdv
      (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ) (10 ^ 6) 256 W) :
    let E := ConcreteXiphos1024UnlinkEnv H udivs baseTables
    E.cfg.secretDist = cbdSecretPMF xiphos1024Params ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n
        (ConcreteXiphos1024MlwrCfg.numDiversifiers + 1) = 1024001024 ∧
      E.probQromGuessNoColl A ≤
        (1 / 2 : ℝ) + (2 ^ 256 : ℝ)⁻¹ +
          4 * (totalQueryCount A.sched .H_div : ℝ) / (2 ^ 128 : ℝ) +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist0 (E.cfg.ofSeeded E.genMat) (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal +
          (mlwrAdvantage (E.cfg.ofSeeded E.genMat) (10 ^ 6 + 1)
            (unlinkDist1 (Bytes 32)
              (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
              (10 ^ 6) (unlinkSeededMlwrAdv E A))).toReal := by
  intro E
  have h := xiphos1024_qrom_unlinkability_capstone E A card_bytes32
  exact ⟨rfl, h.1, h.2⟩

/-- **Concrete Xiphos-768 selective hybrid confidentiality + experimental U-12 capstone**
specialized to `ConcreteXiphos768EnvSpec`, discharging structural key, encoding, and distribution
hypotheses with pinned `encSecretDist = cbdSecretPMF xiphos768Params`. External `hDFR`, `hSpread`,
and `hAead` stay explicit. -/
theorem concrete_xiphos768_unified_rom_capstone_of_dfr (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hDFR :
      let env := ConcreteXiphos768EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∑' s, cbdSecretPMF xiphos768Params s *
        ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
          pkeMaxKeyDfr env.alg s
            (fun j => (env.unifiedCfg.cfg.diversifiers j, env.alg.derivePk s (rho j))) ≤
        ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread :
      let env := ConcreteXiphos768EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ (pk : Bytes xiphos768Params.pkSize) (m' : Bytes 32)
        (ct : Bytes xiphos768Params.ctSize),
        (uniform (Bytes 32)).toOuterMeasure {r | env.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead :
      let env := ConcreteXiphos768EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ (c : AeadCt),
        (uniform (Bytes 32)).toOuterMeasure {k | (env.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary
      (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note) (10 ^ 6))
    {qH qD : ℕ} (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let env := ConcreteXiphos768EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let totalBound : ℝ≥0∞ := unifiedCapTotal env.unifiedCfg A qH qD dfrExp γ ε_aead
    env.unifiedCfg.cfg.pke.encSecretDist = cbdSecretPMF xiphos768Params ∧
      mlwrScalarSamples xiphos768Params.ℓ xiphos768Params.n
        ConcreteXiphos768MlwrCfg.numDiversifiers = 768000000 ∧
      pmfDist (unifiedGame0Dist env.unifiedCfg A false)
        (unifiedGame0Dist env.unifiedCfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist env.unifiedCfg A)) true ≤
        (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound := by
  intro env totalBound
  have hbase := xiphos768_unified_rom_capstone_of_dfr
    (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    env.unifiedCfg
    (fun _ _ => by simp only [cast_eq]; rfl)
    (fun _ => by simp only [cast_eq]; rfl)
    (fun _ _ _ _ => by simp only [cast_eq]; rfl)
    (fun _ _ => by simp only [cast_eq]; rfl)
    (fun _ => by simp only [cast_eq]; rfl)
    hDFR hSpread hAead A hqRO hqD
  exact ⟨rfl, hbase.1, hbase.2.1, hbase.2.2.1⟩

/-- **Concrete Xiphos-1024 selective hybrid confidentiality + experimental U-12 capstone**
specialized to `ConcreteXiphos1024EnvSpec`, discharging structural key, encoding, and distribution
hypotheses with pinned `encSecretDist = cbdSecretPMF xiphos1024Params`. External `hDFR`, `hSpread`,
and `hAead` stay explicit. -/
theorem concrete_xiphos1024_unified_rom_capstone_of_dfr (H : KopisHashOracles xiphos1024Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    (hyb : KopisHybridOps xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {dfrExp : ℕ} {γ ε_aead : ℝ≥0∞}
    (hDFR :
      let env := ConcreteXiphos1024EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∑' s, cbdSecretPMF xiphos1024Params s *
        ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
          pkeMaxKeyDfr env.alg s
            (fun j => (env.unifiedCfg.cfg.diversifiers j, env.alg.derivePk s (rho j))) ≤
        ((2 : ℝ≥0∞) ^ dfrExp)⁻¹)
    (hSpread :
      let env := ConcreteXiphos1024EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ (pk : Bytes xiphos1024Params.pkSize) (m' : Bytes 32)
        (ct : Bytes xiphos1024Params.ctSize),
        (uniform (Bytes 32)).toOuterMeasure {r | env.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead :
      let env := ConcreteXiphos1024EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
      ∀ (c : AeadCt),
        (uniform (Bytes 32)).toOuterMeasure {k | (env.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (A : UnifiedCcaAdversary
      (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note) (10 ^ 6))
    {qH qD : ℕ} (hqRO : ∀ i, A.qRO i ≤ qH) (hqD : A.qD ≤ qD) :
    let env := ConcreteXiphos1024EnvSpec H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let totalBound : ℝ≥0∞ := unifiedCapTotal env.unifiedCfg A qH qD dfrExp γ ε_aead
    env.unifiedCfg.cfg.pke.encSecretDist = cbdSecretPMF xiphos1024Params ∧
      mlwrScalarSamples xiphos1024Params.ℓ xiphos1024Params.n
        ConcreteXiphos1024MlwrCfg.numDiversifiers = 1024000000 ∧
      pmfDist (unifiedGame0Dist env.unifiedCfg A false)
        (unifiedGame0Dist env.unifiedCfg A true) ≤ totalBound ∧
      (guessBitGame (unifiedGame0Dist env.unifiedCfg A)) true ≤
        (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * totalBound := by
  intro env totalBound
  have hbase := xiphos1024_unified_rom_capstone_of_dfr
    (kopisXiphosTypes xiphos1024Params Ivk Css Epk AeadCt Plaintext Note)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    env.unifiedCfg
    (fun _ _ => by simp only [cast_eq]; rfl)
    (fun _ => by simp only [cast_eq]; rfl)
    (fun _ _ _ _ => by simp only [cast_eq]; rfl)
    (fun _ _ => by simp only [cast_eq]; rfl)
    (fun _ => by simp only [cast_eq]; rfl)
    hDFR hSpread hAead A hqRO hqD
  exact ⟨rfl, hbase.1, hbase.2.1, hbase.2.2.1⟩

/-! ## Non-vacuity checks against silent distribution mutation -/

/-- Any distribution whose point masses are bounded by `2 ^ (-k)` for `k ≥ 1` differs from every
point mass `PMF.pure s₀`. -/
private theorem pmf_ne_pure_of_le_inv_two_pow {α : Type*} {μ : PMF α} {k : ℕ} (hk : 0 < k)
    (hbound : ∀ a, μ a ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) (s₀ : α) :
    μ ≠ PMF.pure s₀ := by
  intro heq
  have h1 : μ s₀ = 1 := by rw [heq, PMF.pure_apply_self]
  have hle := hbound s₀
  rw [h1] at hle
  have hlt : ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast Nat.one_lt_two_pow (by omega : k ≠ 0))
  exact not_le_of_gt hlt hle

/-- Every vector in the support of `cbdSecretPMF P` has coefficient `(u 0).coeff 0` equal to some
centered `CBD_μ` image `cbdCoeffQ P k`. -/
private theorem cbdSecretPMF_eq_zero_of_out_of_range (P : XiphosParams)
    (u : VecR (ZMod P.q) P.n P.ℓ)
    (hmiss : ∀ k : Fin (P.μ + 1), (u ⟨0, P.hℓ⟩).coeff ⟨0, P.hn⟩ ≠ cbdCoeffQ P k) :
    cbdSecretPMF P u = 0 := by
  unfold cbdSecretPMF
  rw [PMF.map_apply]
  refine ENNReal.tsum_eq_zero.mpr fun v => ?_
  have hne : u ≠ cbdFlatToSecretVec P v := fun heq => by
    have hcoeff := congrArg (fun w : VecR (ZMod P.q) P.n P.ℓ =>
      (w ⟨0, P.hℓ⟩).coeff ⟨0, P.hn⟩) heq
    exact hmiss _ hcoeff
  simp [hne]

/-- **Non-vacuity (Xiphos-768 vs point mass).** `cbdSecretPMF xiphos768Params` differs from
every point mass `PMF.pure s₀`. -/
theorem cbdSecretPMF_xiphos768_ne_pure
    (s₀ : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ) :
    ConcreteXiphos768MlwrCfg.encSecretDist ≠ PMF.pure s₀ :=
  pmf_ne_pure_of_le_inv_two_pow (by omega) kopis768_ephemeral_min_entropy_error_bound.2.2 s₀

/-- **Non-vacuity (Xiphos-1024 vs point mass).** `cbdSecretPMF xiphos1024Params` differs from
every point mass `PMF.pure s₀`. -/
theorem cbdSecretPMF_xiphos1024_ne_pure
    (s₀ : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ) :
    ConcreteXiphos1024MlwrCfg.encSecretDist ≠ PMF.pure s₀ :=
  pmf_ne_pure_of_le_inv_two_pow (by omega) kopis1024_ephemeral_min_entropy_error_bound.2.2 s₀

/-- **Non-vacuity (Xiphos-768 vs uniform).** The constant-`100` vector has mass `0` under `CBD_8`
(support lies in `[-4, 4]`) and strictly positive mass under `uniform`. -/
theorem cbdSecretPMF_xiphos768_ne_uniform :
    ConcreteXiphos768MlwrCfg.encSecretDist ≠
      uniform (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ) := by
  let u : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ :=
    fun _ => ⟨fun _ => (100 : ZMod xiphos768Params.q)⟩
  intro heq
  have hzero : cbdSecretPMF xiphos768Params u = 0 :=
    cbdSecretPMF_eq_zero_of_out_of_range xiphos768Params u fun k hk => by
      fin_cases k <;> simp [u, cbdCoeffQ, cbdVal] at hk <;>
        exact absurd hk (by decide)
  have hpos :
      uniform (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ) u ≠ 0 := by
    rw [uniform_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact hpos (by rw [← heq]; exact hzero)

/-- **Non-vacuity (Xiphos-1024 vs uniform).** The constant-`100` vector has mass `0` under `CBD_6`
(support lies in `[-3, 3]`) and strictly positive mass under `uniform`. -/
theorem cbdSecretPMF_xiphos1024_ne_uniform :
    ConcreteXiphos1024MlwrCfg.encSecretDist ≠
      uniform (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ) := by
  let u : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ :=
    fun _ => ⟨fun _ => (100 : ZMod xiphos1024Params.q)⟩
  intro heq
  have hzero : cbdSecretPMF xiphos1024Params u = 0 :=
    cbdSecretPMF_eq_zero_of_out_of_range xiphos1024Params u fun k hk => by
      fin_cases k <;> simp [u, cbdCoeffQ, cbdVal] at hk <;>
        exact absurd hk (by decide)
  have hpos :
      uniform (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ) u ≠ 0 := by
    rw [uniform_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact hpos (by rw [← heq]; exact hzero)

/-- **Mutation kill check (Xiphos-768).** Silently swapping `encSecretDist` to `PMF.pure 0` or
`uniform` breaks the concrete distribution equation
`encSecretDist = cbdSecretPMF xiphos768Params`. -/
theorem mutated_xiphos768_encSecretDist_ne :
    (kopisByteMKeyPkeScheme xiphos768Params kopis768Codec
        (cbdSecretPMF xiphos768Params) (PMF.pure 0)).encSecretDist ≠
      ConcreteXiphos768MlwrCfg.encSecretDist ∧
    (kopisByteMKeyPkeScheme xiphos768Params kopis768Codec
        (cbdSecretPMF xiphos768Params)
        (uniform
          (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ))).encSecretDist ≠
      ConcreteXiphos768MlwrCfg.encSecretDist :=
  ⟨fun h => cbdSecretPMF_xiphos768_ne_pure 0 h.symm,
   fun h => cbdSecretPMF_xiphos768_ne_uniform h.symm⟩

/-- **Mutation kill check (Xiphos-1024).** Silently swapping `encSecretDist` to `PMF.pure 0` or
`uniform` breaks the concrete distribution equation
`encSecretDist = cbdSecretPMF xiphos1024Params`. -/
theorem mutated_xiphos1024_encSecretDist_ne :
    (kopisByteMKeyPkeScheme xiphos1024Params kopis1024Codec
        (cbdSecretPMF xiphos1024Params) (PMF.pure 0)).encSecretDist ≠
      ConcreteXiphos1024MlwrCfg.encSecretDist ∧
    (kopisByteMKeyPkeScheme xiphos1024Params kopis1024Codec
        (cbdSecretPMF xiphos1024Params)
        (uniform
          (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ))).encSecretDist ≠
      ConcreteXiphos1024MlwrCfg.encSecretDist :=
  ⟨fun h => cbdSecretPMF_xiphos1024_ne_pure 0 h.symm,
   fun h => cbdSecretPMF_xiphos1024_ne_uniform h.symm⟩

end Xiphos.Kopis.ConcreteConfigs
