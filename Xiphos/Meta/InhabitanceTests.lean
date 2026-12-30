module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.Capstones
public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.DFR
public import Xiphos.Kopis.DFRBridge
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Serialize
public import Xiphos.Kopis.Spread
public import Xiphos.Kopis.SpreadBridge
public import Xiphos.Leakage.ConstantTime
public import Xiphos.Leakage.SideChannelBridge
public import Xiphos.Leakage.Stage1CT
public import Xiphos.Params
public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.KopisTight
public import Xiphos.QROM.LiveCapstone
public import Xiphos.Security.Game12
public import Xiphos.Security.Game234
public import Xiphos.Security.MLWR
public import Xiphos.Security.Model
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Machine-Checked Inhabitance, Structural Smoke Tests & Regression Suite

Kernel-checked witnesses covering the Xiphos formalization theorems, with honest scoping of what
each test actually proves:

1. **Concrete Kopis-768 and Kopis-1024 configurations** (`kopis768UnifiedConfig`,
   `kopis1024UnifiedConfig`, `kopis768HonestQromConfig`, `kopis1024HonestQromConfig`,
   `kopis768HonestMlwrBridge`, `kopis1024HonestMlwrBridge`) and direct instantiations of
   `xiphos_unified_rom_ind_cca2_u12_prob_le`, `xiphos{768,1024}_unified_rom_capstone`, and
   `honest_live_qrom_ind_cca2_u12_prob_le`.
2. **`c1` (`M = 1, qD = 0`) structural smoke test — NOT a non-degenerate `qD ≥ 1` witness**:
   `Seed = BitVec 1`, adversary accepting iff `pkSeed (pk_0) = 1#1` (`probHonestGame0 = 1 / 2`).
   Instantiates `LiveHop12Witness` (with `ffpGame` pinned to `canonicalMFfpNgGameOfCfg c1Config`
   and unreduced `εTable13 = εTable32 = 0`), `live_hop12_conditional_prob_le`, and
   `honest_live_qrom_ind_cca2_u12_prob_le`, using `qD = 0`, scalar gadgets (`‖·‖² = 1 / 2`,
   sub-normalized `1 / √2` states), and `εFresh := 1`. No non-degenerate `qD ≥ 1`
   `LiveHop12Witness` is constructed in this suite (and `c1_ffpGame_pinned_eq` checks the Wave 10
   pinning of `ffpGame` to `canonicalMFfpNgGameOfCfg`). See `LiveCapstone.lean` for mechanized
   negative theorems against the legacy witness (`legacy_liveHop12_kdf_mismatch_unsat`,
   `legacy_liveHop12_coll_drop_unsat`, `legacy_liveHop12_c2_gap_unsat`).
3. **C-2 (`M = 1, m = 1, q_KDF = 0, q_D = 1`) Game 2.5 vs. 2.75 regression**: proves the exact
   distinguishing gap `probHonestGame25 - probHonestGame275 = 3 / 4 - 1 / 2 = 1 / 4` at `b = true`
   despite `q_KDF = 0`, and instantiates `live_game25_to_game275_prob_le`,
   `live_game275_to_game3_prob_le`, and `probHonestGame3_eq_game3Gen` with `matchCap = 1`.
   Note: `c2Adv.sched _ := []` (`qFO = qss = 0`), so it does not satisfy `0 < qFO + qss` for the
   full `honest_live_qrom_ind_cca2_u12_prob_le` theorem.
4. **Classical ROM single-`matSeed` weak-key vs. key-averaged DFR regression**: proves worst-case-
   over-keys DFR `≤ 1 / 2` is **false** (`romWeak_worstCase_dfr_false`) while HHK17 key-averaged
   DFR `≤ 1 / 2` is **true** (`romWeak_keyAveraged_dfr_le_half`). `romWeak_unified_rom_inst` is a
   **structural wiring check only** (its RHS is `≥ 1` on the 1-bit alphabet with `δ_DFR = 1 / 2`,
   `γ = 1`, `ε_aead = 1`, not a non-trivial security bound).
5. **Stage-1 CT**: non-trivial value equivalence checks on real returned loop accumulators
   (`polyMapCT`, `polyMulCT`, `compressToR10CT`) on non-zero inputs, plus concrete
   `Stage1LeafCTContracts` witnesses wired directly to `(stage1U12CT (kopisStage1CTOps ...) ...).2`
   and instantiated into `leakage_augmented_rom_ind_cca2_prob_le`.
6. **Non-degenerate `qD = 1` component-level `RecordedHybridChain` + `CanonicalMFfpNgGame` test**:
   `canonicalWeakFfp_recorded_hybrid_q1_inst` builds a `qD = 1` chain with `roundFailProb 0 = 1 / 2`,
   `hybridProb 0 = 1 / 2 ≠ 0 = hybridProb (Fin.last 1)`, and exact independent-key failure
   probability `δInd = 1 / 2`.
7. **Wave 13 joint non-vacuity witnesses (`MED-N3`, Kopis-768/1024, `M = 10 ^ 6, m = 256`)**:
   directly instantiate `kopis{768,1024}_implicit_hq_tight_spread_dfr_discharged_prob_le` and
   `kopis{768,1024}_unified_rom_spread_discharged_242` with `scaledIdMat`, raw-bit `genSecret`,
   `kopisDivs1M`, `Unit` AEAD (`aeadDecrypt := none`), and `LinearMap.id` blocks/projectors.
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

/-- Recursive little-endian packing of `n` bytes into a natural number. -/
def packBytes : (n : ℕ) → (Fin n → UInt8) → ℕ
  | 0, _ => 0
  | n + 1, f => (f 0).toNat + 256 * packBytes n (fun i => f i.succ)

/-- Recursive little-endian unpacking of a natural number into `n` bytes. -/
def unpackBytes : (n : ℕ) → ℕ → (Fin n → UInt8)
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cons (UInt8.ofNat (x % 256)) (unpackBytes n (x / 256))

private theorem packBytes_lt : ∀ (n : ℕ) (f : Fin n → UInt8), packBytes n f < 256 ^ n
  | 0, _ => by simp [packBytes]
  | n + 1, f => by
    have h0 : (f 0).toNat < 256 := (f 0).toFin.isLt
    have hih := packBytes_lt n (fun i => f i.succ)
    change (f 0).toNat + 256 * packBytes n (fun i => f i.succ) < 256 ^ n * 256
    omega

private theorem packBytes_unpackBytes : ∀ (n x : ℕ), x < 256 ^ n →
    packBytes n (unpackBytes n x) = x
  | 0, x, hx => by simp at hx; simp [packBytes, hx]
  | n + 1, x, hx => by
    have hdiv : x / 256 < 256 ^ n := by
      rw [pow_succ] at hx; omega
    simp only [packBytes, unpackBytes, Fin.cons_zero, Fin.cons_succ]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt x (by norm_num : 0 < 256))
    rw [hmod, packBytes_unpackBytes n (x / 256) hdiv]
    omega

private theorem unpackBytes_packBytes : ∀ (n : ℕ) (f : Fin n → UInt8),
    unpackBytes n (packBytes n f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | n + 1, f => by
    have h0 : (f 0).toNat < 256 := (f 0).toFin.isLt
    have hmod : packBytes (n + 1) f % 256 = (f 0).toNat := by
      simp only [packBytes]; omega
    have hdiv : packBytes (n + 1) f / 256 = packBytes n (fun i => f i.succ) := by
      simp only [packBytes]; omega
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [unpackBytes, Fin.cons_zero, hmod]
      exact UInt8.ofNat_toNat
    · intro j
      simp only [unpackBytes, Fin.cons_succ, hdiv]
      exact congrFun (unpackBytes_packBytes n (fun k => f k.succ)) j

/-- Explicit computable canonical little-endian bijection between `BitVec (8 * n)` and
`Bytes n`. -/
def bitVecEquivBytes (n : ℕ) : BitVec (8 * n) ≃ Bytes n where
  toFun b := Vector.ofFn (unpackBytes n b.toNat)
  invFun v := BitVec.ofNat (8 * n) (packBytes n fun i => v[i.val])
  left_inv b := by
    apply BitVec.eq_of_toNat_eq
    have hpow : 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    have hlt : b.toNat < 256 ^ n := hpow ▸ b.isLt
    have hget : (fun i : Fin n => (Vector.ofFn (unpackBytes n b.toNat))[i.val]) =
        unpackBytes n b.toNat := funext fun i => Vector.getElem_ofFn i.isLt
    rw [BitVec.toNat_ofNat, hget, packBytes_unpackBytes n b.toNat hlt]
    exact Nat.mod_eq_of_lt b.isLt
  right_inv v := by
    apply Vector.ext; intro i hi
    have hpow : 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    have hlt : packBytes n (fun j : Fin n => v[j.val]) < 2 ^ (8 * n) :=
      hpow ▸ packBytes_lt n (fun j : Fin n => v[j.val])
    rw [Vector.getElem_ofFn hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact congrFun (unpackBytes_packBytes n (fun j : Fin n => v[j.val])) ⟨i, hi⟩

/-- Explicit computable canonical little-endian bijection between `BitVec 256` and `Bytes 32`. -/
def bitVec256EquivBytes32 : BitVec 256 ≃ Bytes 32 :=
  bitVecEquivBytes 32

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
`kopis768HonestQromConfig` and `kopis768HonestMlwrBridge`. Conditional on `W12` and `hMatchCap`;
holds for any fixed `msgEnum : List (Bytes 32)` (unused `hMsgComplete` removed in Wave 10). -/
theorem kopis768_honest_live_qrom_inst (H : KopisHashOracles xiphos768Params)
    {Ivk Css Epk AeadCt Plaintext Note : Type}
    [DecidableEq Css] [DecidableEq Epk] [DecidableEq AeadCt] [DecidableEq Note]
    [Fintype Css] [Fintype Epk] [Fintype AeadCt] [Fintype Note]
    (hyb : KopisHybridOps xiphos768Params Ivk Css Epk AeadCt Plaintext Note)
    (divs : Fin (10 ^ 6) → Bytes 11) (hdivs : Function.Injective divs)
    (jStar : Fin (10 ^ 6)) (ivkC : Ivk) (epkStar : Epk) (pt0 pt1 : Plaintext)
    {qD γ : ℕ} {W X_ext Z_ext α_ext State_ffp Z_int : Type}
    [Fintype W] [DecidableEq W] [Fintype X_ext] [DecidableEq X_ext]
    [Fintype Z_ext] [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp] [Fintype Z_int]
    (A : InteractiveXiphosQAdv
      (kopisXiphosTypes xiphos768Params Ivk Css Epk AeadCt Plaintext Note) (10 ^ 6) 256 qD W)
    (msgEnum : List (Bytes 32))
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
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
      (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) (kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1) A msgEnum b) :
    let cfg := kopis768HonestQromConfig H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let br := kopis768HonestMlwrBridge H hyb divs hdivs jStar ivkC epkStar pt0 pt1
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := γ) cfg A.qRO (cfg.challengePt b)
        (W12 b).intCtxtAdv (W12 b).εFresh (W12 b).ffpGame.toGame (W12 b).ffpAdv (W12 b).δInd
        (W12 b).εTable13 (W12 b).εTable32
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
    A msgEnum hqOwPos matchCap hMatchCap W12

/-! ## Section 2: `c1` (`M = 1, qD = 0`) Structural Smoke Test (Not a `qD ≥ 1` Witness) -/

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

private theorem c1_pkHashNoColl (smp : HonestSample c1Types 1) (hPk : c1Types.Pk → BitVec 1) :
    pkHashNoColl c1Config smp hPk :=
  fun i j _ => Subsingleton.elim i j

private theorem c1_ssKdf_bernoulli_eq_ite (ctx : HonestCtxNoSsKdf c1Types 1) :
    (((((uniform c1Types.SharedSecret).bind fun ss =>
        (uniform (LiveKdfTbl c1Types 1)).map fun hKdf =>
          (ctx.withSsKdf (c1Config.codec.toSharedSecretEquiv.symm ss) hKdf,
            ctx.hCt, ctx.hPk, ctx.hFO))).bind fun p =>
        bernoulliPMF (if p.1.rhoOf () = 1#1 then (1 : ℝ) else 0)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal =
      if ctx.rhoOf () = 1#1 then (1 : ℝ) else 0 := by
  have hdrop : ((((uniform c1Types.SharedSecret).bind fun ss =>
        (uniform (LiveKdfTbl c1Types 1)).map fun hKdf =>
          (ctx.withSsKdf (c1Config.codec.toSharedSecretEquiv.symm ss) hKdf,
            ctx.hCt, ctx.hPk, ctx.hFO))).bind fun p =>
        bernoulliPMF (if p.1.rhoOf () = 1#1 then (1 : ℝ) else 0)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) =
      bernoulliPMF (if ctx.rhoOf () = 1#1 then (1 : ℝ) else 0)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := by
    rw [PMF.bind_bind]
    simp_rw [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
    change ((uniform c1Types.SharedSecret).bind fun _ =>
      (uniform (LiveKdfTbl c1Types 1)).bind fun _ =>
        bernoulliPMF (if ctx.rhoOf () = 1#1 then (1 : ℝ) else 0)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) = _
    simp only [pmf_bind_drop]
  rw [hdrop, bernoulliPMF_true_toReal]

/-- Structural smoke-test `LiveHop12Witness` for `c1` (`M = 1, qD = 0`).
Uses scalar gadgets (`‖·‖² = 1 / 2`, sub-normalized `1 / √2` states), `εTable13 = εTable32 = 0`,
and `εFresh := 1`, with `ffpGame` pinned to `canonicalMFfpNgGameOfCfg c1Config` (whose `failCheck`
is identically `false` because `c1Alg` decrypts every ciphertext exactly). This does **not**
establish non-degenerate inhabitance for `qD ≥ 1`. -/
noncomputable def c1Hop12Witness (b : Bool) :
    LiveHop12Witness (X_ext := Unit) (Z_ext := Unit) (α_ext := Unit)
      (State_ffp := Bool) (Z_int := Unit)
      (γ := 1) c1Config c1Adv [0#1, 1#1] b where
  probNoUnpub := probHonestGame1NoColl c1Config c1Adv b
  probKdfGuard := probHonestGame1NoColl c1Config c1Adv b
  probSameStart := probHonestGame1NoColl c1Config c1Adv b
  εTable13 := 0
  hεTable13 := le_rfl
  hTable13 := by simp
  probSameGuard := probHonestGame1NoColl c1Config c1Adv b
  probGuarded := probHonestGame1NoColl c1Config c1Adv b
  probExtracted := probHonestGame1NoColl c1Config c1Adv b
  probFfpEnd := probHonestGame1NoColl c1Config c1Adv b
  εTable32 := 0
  hεTable32 := le_rfl
  hTable32 := by
    have hno : probHonestGame2NoColl c1Config c1Adv [0#1, 1#1] b =
        probHonestGame2 c1Config c1Adv [0#1, 1#1] b := by
      unfold probHonestGame2NoColl probHonestGame2 honestFullAvg honestSampleAvg
      refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c1Config smp).toReal * ·) ?_)
      unfold avgCtPkFo
      refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
        Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
      dsimp only
      exact ite_eq_left (c1_pkHashNoColl smp hPk)
    rw [hno, ← honest_live_qrom_zero_rounds_eq c1Config c1Adv [0#1, 1#1] b,
      c1_probHonestGame1NoColl_eq_Game1, sub_self, abs_zero]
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
    have hnorm : ‖runQAlgBitVec c1KdfAlg ctx.hKdf‖ = 1 :=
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
        rw [ite_eq_left (c1_pkHashNoColl _ _), c1Adv_interactiveProb_eq_pv]; rfl)).trans (avg_const_eq _)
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
        rw [ite_eq_left (c1_pkHashNoColl _ _), c1Adv_interactiveProb_eq_pv]; rfl)).trans (avg_const_eq _)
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
  diffRealDecap := fun _ _ _ _ => .botStage1
  hDiffAgree := fun ctx ss hKdf q _ => by
    unfold guardDiffEpkOracle
    by_cases h : isDiffEpkForgery
        (honestView c1Config (ctx.withSsKdf (c1Config.codec.toSharedSecretEquiv.symm ss) hKdf) b).challenge q
    · exact (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  hDiffStart := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoSsKdfDist c1Config) _
        (honestFullDist_eq_ctxNoSsKdf_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoSsKdfDist c1Config ctx).toReal * ·) ?_)
    have hinner : ∀ ss : c1Types.SharedSecret,
        (∑ hKdf : LiveKdfTbl c1Types 1,
          let smp := ctx.withSsKdf (c1Config.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl c1Config smp ctx.hPk then
            interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ _ => (.botStage1 : U12Outcome c1Types.Note))
          else 0) =
        (Fintype.card (LiveKdfTbl c1Types 1) : ℝ) * (if ctx.rhoOf () = 1#1 then (1 : ℝ) else 0) :=
      fun ss => by
        refine (Finset.sum_congr rfl fun hKdf _ => ?_).trans (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        dsimp only
        rw [ite_eq_left (c1_pkHashNoColl _ _), c1Adv_interactiveProb_eq]; rfl
    rw [c1_ssKdf_bernoulli_eq_ite ctx]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos1 : (0 : ℝ) < Fintype.card c1Types.SharedSecret := Nat.cast_pos.mpr Fintype.card_pos
    have hpos2 : (0 : ℝ) < Fintype.card (LiveKdfTbl c1Types 1) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hpos1.ne', hpos2.ne']
  hDiffEnd := by
    let F (smp : HonestSample c1Types 1) (_ : c1Types.Ct → BitVec 1)
        (_ : c1Types.Pk → BitVec 1) (_ : LiveFoTbl c1Types 1) : ℝ :=
      if smp.rhoOf () = 1#1 then 1 else 0
    have hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F]; split_ifs <;> norm_num
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_fullAvg_ind,
      honestFullAvg_eq_bind_bernoulli c1Config F hF (honestCtxNoSsKdfDist c1Config) _
        (honestFullDist_eq_ctxNoSsKdf_bind c1Config)]
    refine congrArg tsum (funext fun ctx => congrArg ((honestCtxNoSsKdfDist c1Config ctx).toReal * ·) ?_)
    have hinner : ∀ ss : c1Types.SharedSecret,
        (∑ hKdf : LiveKdfTbl c1Types 1,
          let smp := ctx.withSsKdf (c1Config.codec.toSharedSecretEquiv.symm ss) hKdf
          if pkHashNoColl c1Config smp ctx.hPk then
            interactiveProb (c1Adv.toInteractiveQAlg (honestView c1Config smp b))
              (smp.honestGame3Tables ctx.hCt ctx.hPk ctx.hFO)
              (fun _ => guardDiffEpkOracle (honestView c1Config smp b).challenge (fun _ => .botStage1))
          else 0) =
        (Fintype.card (LiveKdfTbl c1Types 1) : ℝ) * (if ctx.rhoOf () = 1#1 then (1 : ℝ) else 0) :=
      fun ss => by
        refine (Finset.sum_congr rfl fun hKdf _ => ?_).trans (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        dsimp only
        rw [ite_eq_left (c1_pkHashNoColl _ _), c1Adv_interactiveProb_eq]; rfl
    rw [c1_ssKdf_bernoulli_eq_ite ctx]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos1 : (0 : ℝ) < Fintype.card c1Types.SharedSecret := Nat.cast_pos.mpr Fintype.card_pos
    have hpos2 : (0 : ℝ) < Fintype.card (LiveKdfTbl c1Types 1) := Nat.cast_pos.mpr Fintype.card_pos
    field_simp [hpos1.ne', hpos2.ne']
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
        have hc : mFfpNgCheckProj (canonicalMFfpNgGameOfCfg c1Config).toGame
            (fun _ => none) ps.1 ps.2 (QState.basis true) = 0 := by
          ext s; simp [mFfpNgCheckProj, coordProj_apply, mFfpNgFailOpt]
        change (canonicalMFfpNgGameOfCfg c1Config).toGame.corrDist.w ps *
          measProb (mFfpNgCheckProj _ (fun _ => none) ps.1 ps.2) (QState.basis true) = 0
        simp [measProb, hc] }
  δInd := 0
  hFfpInd := by
    unfold mFfpNgGameIndProb mFfpNgStopProbAt FinDist.expect
    rw [Fin.sum_univ_one]
    have hzero : ∀ ps : (Fin 1 → c1Types.Pk) × (c1Types.SecretVec × (Fin 1 → c1Types.Seed)),
        measProb (mFfpNgCheckProj (canonicalMFfpNgGameOfCfg c1Config).toGame
          (fun _ => none) ps.1 ps.2) (QState.basis true) = 0 := fun ps => by
      unfold mFfpNgCheckProj measProb
      have hc : coordProj {s : Bool | mFfpNgFailOpt
          (canonicalMFfpNgGameOfCfg c1Config).toGame
          ps.1 ps.2 none = true} (QState.basis true) = 0 := by
        ext s; simp [coordProj_apply, mFfpNgFailOpt]
      rw [hc, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < (0 : ℕ) + 1)).mpr ?_
    rw [zero_mul]
    exact le_of_eq (by
      refine Finset.sum_eq_zero fun x _ => ?_
      change (canonicalMFfpNgGameOfCfg c1Config).toGame.indDist.w x *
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
    rw [c1_probHonestGame1NoColl_eq_Game1, c1_probHonestGame1_eq_half]
    simp only [RecordedHybridChain.hybridProb, RecordedHybridChain.hybridStateAt,
      RecordedHybridChain.realTailFrom, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte,
      RecordedHybridChain.simStateBeforeAux, LinearMap.id_apply, measProb,
      EuclideanSpace.norm_sq_eq, Fintype.sum_bool, coordProj_apply, QState.basis]
    norm_num

/-- **Regression check (`ffpGame` pinned to `canonicalMFfpNgGameOfCfg`):** verifies that
`LiveHop12Witness.ffpGame` cannot be chosen independently of `cfg`, and on `c1Hop12Witness`
evaluates to `canonicalMFfpNgGameOfCfg c1Config` with `alg = c1Alg`. -/
theorem c1_ffpGame_pinned_eq (b : Bool) :
    (c1Hop12Witness b).ffpGame = canonicalMFfpNgGameOfCfg c1Config ∧
      (c1Hop12Witness b).ffpGame.alg = c1Alg :=
  ⟨rfl, rfl⟩

/-- **Structural smoke test (`qD = 0`):** direct instantiation of
`live_hop12_conditional_prob_le` on `c1Adv` (`M = 1, qD = 0, Seed = BitVec 1`, scalar gadgets,
`εTable13 = εTable32 = 0`, `εFresh := 1`, `ffpGame` pinned to `canonicalMFfpNgGameOfCfg c1Config`).
Not a non-degenerate `qD ≥ 1` inhabitance proof. -/
theorem c1_live_hop12_inst (b : Bool) :
    |probHonestGame1 c1Config c1Adv b - probHonestGame2 c1Config c1Adv [0#1, 1#1] b| ≤
      liveHop12Bound (γ := 1) c1Config c1Adv.qRO (c1Config.challengePt b)
        (c1Hop12Witness b).intCtxtAdv (c1Hop12Witness b).εFresh
        (c1Hop12Witness b).ffpGame.toGame (c1Hop12Witness b).ffpAdv (c1Hop12Witness b).δInd
        (c1Hop12Witness b).εTable13 (c1Hop12Witness b).εTable32 :=
  live_hop12_conditional_prob_le c1Config c1Adv [0#1, 1#1] b (c1Hop12Witness b)

/-- **Structural smoke test (`qD = 0`):** direct instantiation of
`honest_live_qrom_ind_cca2_u12_prob_le` on `c1Adv` (`M = 1, qD = 0`, scalar gadgets,
`εTable13 = εTable32 = 0`, `εFresh := 1`, `ffpGame` pinned to `canonicalMFfpNgGameOfCfg c1Config`).
Not a non-degenerate `qD ≥ 1` inhabitance proof. -/
theorem c1_honest_live_qrom_inst :
    let cfg := c1Config
    let br := c1MlwrBridge
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := 1) cfg c1Adv.qRO (cfg.challengePt b)
        (c1Hop12Witness b).intCtxtAdv (c1Hop12Witness b).εFresh
        (c1Hop12Witness b).ffpGame.toGame (c1Hop12Witness b).ffpAdv (c1Hop12Witness b).δInd
        (c1Hop12Witness b).εTable13 (c1Hop12Witness b).εTable32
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
iff `liveSimOracleFull` returns `.note true`.

Note: because `sched _ := []`, this adversary has `qFO = qss = 0` and therefore does not satisfy
the `0 < qFO + qss` hypothesis of `honest_live_qrom_ind_cca2_u12_prob_le`; it is a targeted
regression for Hop `2.5 → 2.75 → 3`. -/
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

private theorem c2Adv_interactiveProb_eq (pv : PublicView c2Types 1)
    (tbl : LiveTables c2Types 1) (O : Fin 1 → DecapQuery c2Types → U12Outcome Bool) :
    interactiveProb (c2Adv.toInteractiveQAlg pv) tbl O =
      if O ⟨0, Nat.zero_lt_one⟩ ⟨(), pv.challenge.aeadCt, pv.challenge.ctX ^^^ 1#1⟩ = .note true
      then (1 : ℝ) else 0 := by
  let q0 : DecapQuery c2Types := ⟨(), pv.challenge.aeadCt, pv.challenge.ctX ^^^ 1#1⟩
  have hnorm0 : ‖branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 0 (Nat.zero_le 1)
      (fun i => Fin.elim0 i)‖ = 1 := by
    have hsq := sum_norm_sq_branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 0 (Nat.zero_le 1)
    rw [Finset.sum_eq_single (fun i => Fin.elim0 i)] at hsq
    · nlinarith [norm_nonneg (branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 0 (Nat.zero_le 1)
        (fun i => Fin.elim0 i))]
    · intro qs _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbranch : ∀ qs : Fin 1 → DecapQuery c2Types,
      ‖branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs‖ ^ 2 =
        if qs = fun _ => q0 then 1 else 0 := by
    intro qs
    let ψ0 : QState (MultiReg (xiphosQDom c2Types) (fun _ => 1) Unit) :=
      branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 0 (Nat.zero_le 1) (fun i => Fin.elim0 i)
    change ‖coordProj {w : MultiReg (xiphosQDom c2Types) (fun _ => 1) Unit |
        q0 = qs ⟨0, Nat.zero_lt_one⟩} ψ0‖ ^ 2 = _
    by_cases hq : qs = fun _ => q0
    · subst hq
      have hfix : coordProj {w : MultiReg (xiphosQDom c2Types) (fun _ => 1) Unit | q0 = q0} ψ0 =
          ψ0 := by
        ext w; simp [coordProj_apply]
      rw [hfix, hnorm0, one_pow, ite_eq_left rfl]
    · have hne : q0 ≠ qs ⟨0, Nat.zero_lt_one⟩ := fun heq =>
        hq (funext fun i => by fin_cases i; exact heq.symm)
      have hz : coordProj {w : MultiReg (xiphosQDom c2Types) (fun _ => 1) Unit |
            q0 = qs ⟨0, Nat.zero_lt_one⟩} ψ0 = 0 := by
        ext w; change (if q0 = qs ⟨0, Nat.zero_lt_one⟩ then ψ0 w else 0) = 0
        exact ite_eq_right hne
      rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), ite_eq_right hq]
  unfold interactiveProb runInteractiveQAlg
  rw [Finset.sum_eq_single (fun _ => q0)]
  · change measProb (if O ⟨0, Nat.zero_lt_one⟩ q0 = .note true then LinearMap.id else 0)
        (branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) (fun _ => q0)) =
      if O ⟨0, Nat.zero_lt_one⟩ q0 = .note true then (1 : ℝ) else 0
    by_cases h : O ⟨0, Nat.zero_lt_one⟩ q0 = .note true
    · simp only [h, ↓reduceIte, measProb, LinearMap.id_apply, hbranch (fun _ => q0)]
    · simp only [h, ↓reduceIte, measProb, LinearMap.zero_apply,
        norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  · intro qs _ hne
    have h0 : branchStateAux (c2Adv.toInteractiveQAlg pv) tbl O 1 (le_refl 1) qs = 0 := by
      have hb := hbranch qs
      rw [ite_eq_right hne] at hb
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)
    simp only [measProb, h0, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem c2_liveSimOracleFull_true_iff (smp : HonestSample c2Types 1)
    (hCt : c2Types.Ct → BitVec 1) (hPk : c2Types.Pk → BitVec 1) (hFO : LiveFoTbl c2Types 1)
    (hKdf' : LiveKdfTbl c2Types 1) :
    liveSimOracleFull c2Config (fun j => (smp.pubKeys c2Config j).2) (smp.challengeCt c2Config)
      smp.hDiv hCt smp.hSs smp.hFb hPk hFO hKdf' [0#1, 1#1]
      ⟨(), (smp.kStarBits, true), smp.mStar ^^^ 1#1⟩ = .note true ↔
    hKdf' ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits := by
  have hne : smp.mStar ^^^ 1#1 ≠ smp.mStar := by
    cases h : smp.mStar.toFin with
    | mk val isLt =>
      rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
      · have hm : smp.mStar = 0#1 := BitVec.eq_of_toFin_eq (by simpa using h)
        rw [hm]; decide
      · have hm : smp.mStar = 1#1 := BitVec.eq_of_toFin_eq (by simpa using h)
        rw [hm]; decide
  have hmcases : smp.mStar = 0#1 ∨ smp.mStar = 1#1 := by
    cases h : smp.mStar.toFin with
    | mk val isLt =>
      rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
      · left; exact BitVec.eq_of_toFin_eq (by simpa using h)
      · right; exact BitVec.eq_of_toFin_eq (by simpa using h)
  have hct_eq : smp.challengeCt c2Config = smp.mStar := rfl
  have h01 : (0#1 : BitVec 1) ^^^ 1#1 = 1#1 := by decide
  have h11 : (1#1 : BitVec 1) ^^^ 1#1 = 0#1 := by decide
  have h0ne1 : (0#1 : BitVec 1) ≠ 1#1 := by decide
  have h1ne0 : (1#1 : BitVec 1) ≠ 0#1 := by decide
  unfold liveSimOracleFull simDecapU12FromDB findDbCandidate? findDbCandidateAux?
  rw [hct_eq, ite_eq_right hne]
  rcases hmcases with hm | hm
  · simp only [hm, h01, List.finRange_succ, List.finRange_zero, matchDbMsg?, c2Config, c2Alg, c2Codec,
      HonestOracleCodec.toTables, HonestOracleCodec.toCodec, XiphosOracleCodec.toTables,
      mkLiveTables, Equiv.refl_apply, h0ne1, ↓reduceIte]
    by_cases hk : hKdf' ((), (), smp.hSs (1#1, hCt 1#1)) = smp.kStarBits <;>
      simp [hk, findDbCandidateAux?]
  · simp only [hm, h11, List.finRange_succ, List.finRange_zero, matchDbMsg?, c2Config, c2Alg, c2Codec,
      HonestOracleCodec.toTables, HonestOracleCodec.toCodec, XiphosOracleCodec.toTables,
      mkLiveTables, Equiv.refl_apply, h1ne0, ↓reduceIte]
    by_cases hk : hKdf' ((), (), smp.hSs (0#1, hCt 0#1)) = smp.kStarBits <;>
      simp [hk, findDbCandidateAux?]

private theorem c2_avg_bitVec1_eq (y : BitVec 1) :
    (∑ k : BitVec 1, if y = k then (1 : ℝ) else 0) / 2 = 1 / 2 := by
  rw [Finset.sum_eq_single y]
  · simp
  · intro k _ hne; exact ite_eq_right (Ne.symm hne)
  · intro h; exact absurd (Finset.mem_univ y) h

/-- **Exact C-2 distinguishing gap (`b = true`):** proves that `c2Adv` genuinely distinguishes
Game 2.5 (`3 / 4`) from Game 2.75 (`1 / 2`) with exact gap `1 / 4` despite `q_KDF = 0`. -/
theorem c2_game25_vs_game275_gap_true :
    probHonestGame25 c2Config c2Adv [0#1, 1#1] true = 3 / 4 ∧
      probHonestGame275 c2Config c2Adv [0#1, 1#1] true = 1 / 2 ∧
      probHonestGame25 c2Config c2Adv [0#1, 1#1] true -
        probHonestGame275 c2Config c2Adv [0#1, 1#1] true = 1 / 4 := by
  have hcard1 : Fintype.card (BitVec 1) = 2 := by rw [card_bitVec_eq 1]; norm_num
  have hconst1 : ∀ x : BitVec 1, ((uniform (BitVec 1)) x).toReal = (2 : ℝ)⁻¹ := fun _ => by
    rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard1]; norm_num
  let F275 (smp : HonestSample c2Types 1) (hCt : c2Types.Ct → BitVec 1)
      (_ : c2Types.Pk → BitVec 1) (_ : LiveFoTbl c2Types 1) : ℝ :=
    if smp.hKdf ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits
    then 1 else 0
  have hF275 : ∀ smp hCt hPk hFO, 0 ≤ F275 smp hCt hPk hFO ∧ F275 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F275]; split_ifs <;> norm_num
  have hpmf_tsum_one : ∀ {α : Type} (μ : PMF α), ∑' x : α, (μ x).toReal = 1 := fun μ => by
    have h := ENNReal.tsum_toReal_eq (f := fun x => μ x) fun x =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μ x)
    rw [← h, μ.tsum_coe, ENNReal.toReal_one]
  have hF275_avg : honestFullAvg c2Config F275 = 1 / 2 := by
    rw [honestFullAvg_eq_bind_bernoulli c2Config F275 hF275 (honestCtxNoKDist c2Config) _
      (honestFullDist_eq_ctxNoK_bind c2Config)]
    have hinner : ∀ ctx : HonestCtxNoK c2Types 1,
        ((((uniform c2Types.AeadKey).map fun kStar =>
          (ctx.withK (c2Config.codec.toAeadKeyEquiv.symm kStar),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (F275 p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hF275 p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF275 p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal = 1 / 2 := fun ctx => by
      rw [PMF.map, PMF.bind_bind]
      simp_rw [Function.comp_apply, PMF.pure_bind]
      change (((uniform (BitVec 1)).bind fun kStar =>
        bernoulliPMF (F275 (ctx.withK kStar) ctx.hCt ctx.hPk ctx.hFO)
          (hF275 (ctx.withK kStar) ctx.hCt ctx.hPk ctx.hFO).1
          (hF275 (ctx.withK kStar) ctx.hCt ctx.hPk ctx.hFO).2) true).toReal = 1 / 2
      rw [pmfBind_bernoulli_true_toReal _ _ (fun kStar => hF275 (ctx.withK kStar) ctx.hCt ctx.hPk ctx.hFO)]
      have heq_f : ∀ k : BitVec 1,
          ((uniform (BitVec 1)) k).toReal *
            F275 (ctx.withK k) ctx.hCt ctx.hPk ctx.hFO =
          (2 : ℝ)⁻¹ * (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = k
            then (1 : ℝ) else 0) := fun k => by rw [hconst1 k]; rfl
      change ∑ k : BitVec 1, ((uniform (BitVec 1)) k).toReal *
          F275 (ctx.withK k) ctx.hCt ctx.hPk ctx.hFO = 1 / 2
      simp_rw [heq_f, ← Finset.mul_sum]
      linarith [c2_avg_bitVec1_eq
        (ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))))]
    simp_rw [hinner]
    rw [tsum_mul_right, hpmf_tsum_one, one_mul]
  have hprob275 : probHonestGame275 c2Config c2Adv [0#1, 1#1] true = 1 / 2 := by
    rw [← hF275_avg]
    unfold probHonestGame275 honestFullAvg honestSampleAvg
    refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c2Config smp).toReal * ·) ?_)
    unfold avgCtPkFo
    refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
      Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
    dsimp only
    rw [c2Adv_interactiveProb_eq]
    have hiff := c2_liveSimOracleFull_true_iff smp hCt hPk hFO smp.hKdf
    change (if liveSimOracleFull c2Config _ _ _ _ _ _ _ _ _ _
        ⟨(), (smp.kStarBits, true), smp.mStar ^^^ 1#1⟩ = .note true then (1 : ℝ) else 0) =
      if smp.hKdf ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits
      then 1 else 0
    by_cases hk : smp.hKdf ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits
    · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
    · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk]
  have hprob25 : probHonestGame25 c2Config c2Adv [0#1, 1#1] true = 3 / 4 := by
    let F25 (smp : HonestSample c2Types 1) (hCt : c2Types.Ct → BitVec 1)
        (_ : c2Types.Pk → BitVec 1) (_ : LiveFoTbl c2Types 1) : ℝ :=
      if smp.programHKdf c2Config
          ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits
      then 1 else 0
    have hF25 : ∀ smp hCt hPk hFO, 0 ≤ F25 smp hCt hPk hFO ∧ F25 smp hCt hPk hFO ≤ 1 :=
      fun _ _ _ _ => by dsimp only [F25]; split_ifs <;> norm_num
    have heq : probHonestGame25 c2Config c2Adv [0#1, 1#1] true =
        honestFullAvg c2Config F25 := by
      unfold probHonestGame25 honestFullAvg honestSampleAvg
      refine congrArg tsum (funext fun smp => congrArg ((honestSampleDist c2Config smp).toReal * ·) ?_)
      unfold avgCtPkFo
      refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
        Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ => ?_)
      dsimp only
      rw [c2Adv_interactiveProb_eq]
      have hiff := c2_liveSimOracleFull_true_iff smp hCt hPk hFO (smp.programHKdf c2Config)
      change (if liveSimOracleFull c2Config _ _ _ _ _ _ _ _ _ _
          ⟨(), (smp.kStarBits, true), smp.mStar ^^^ 1#1⟩ = .note true then (1 : ℝ) else 0) =
        if smp.programHKdf c2Config
            ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits
        then 1 else 0
      by_cases hk : smp.programHKdf c2Config
          ((), (), smp.hSs (smp.mStar ^^^ 1#1, hCt (smp.mStar ^^^ 1#1))) = smp.kStarBits
      · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
      · rw [ite_eq_right (mt hiff.mp hk), ite_eq_right hk]
    rw [heq, honestFullAvg_eq_bind_bernoulli c2Config F25 hF25 (honestCtxNoSsDist c2Config) _
      (honestFullDist_eq_ctxNoSs_bind c2Config)]
    have hinner : ∀ ctx : HonestCtxNoSs c2Types 1,
        ((((uniform c2Types.SharedSecret).map fun ss =>
          (ctx.withSs (c2Config.codec.toSharedSecretEquiv.symm ss),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (F25 p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hF25 p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF25 p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
          if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
          then 1 else 1 / 2 := fun ctx => by
      rw [PMF.map, PMF.bind_bind]
      simp_rw [Function.comp_apply, PMF.pure_bind]
      change (((uniform (BitVec 1)).bind fun ss =>
        bernoulliPMF (F25 (ctx.withSs ss) ctx.hCt ctx.hPk ctx.hFO)
          (hF25 (ctx.withSs ss) ctx.hCt ctx.hPk ctx.hFO).1
          (hF25 (ctx.withSs ss) ctx.hCt ctx.hPk ctx.hFO).2) true).toReal = _
      rw [pmfBind_bernoulli_true_toReal _ _ (fun ss => hF25 (ctx.withSs ss) ctx.hCt ctx.hPk ctx.hFO)]
      set target := ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))
      set y := ctx.hKdf ((), (), target)
      have hterm : ∀ ssBits : BitVec 1,
          ((uniform (BitVec 1)) ssBits).toReal *
            F25 (ctx.withSs ssBits) ctx.hCt ctx.hPk ctx.hFO =
          (2 : ℝ)⁻¹ * (if target = ssBits ∨ y = ctx.kStarBits then (1 : ℝ) else 0) :=
        fun ssBits => by
          rw [hconst1 ssBits]
          refine congrArg ((2 : ℝ)⁻¹ * ·) ?_
          dsimp only [F25, HonestSample.programHKdf, HonestSample.ssStar, HonestCtxNoSs.withSs,
            programAt, c2Config, c2Codec, Equiv.refl_apply, HonestSample.challengeKdfKey]
          change (if Function.update ctx.hKdf ((), (), ssBits) ctx.kStarBits ((), (), target) =
              ctx.kStarBits then (1 : ℝ) else 0) = _
          by_cases hss : target = ssBits
          · have hkey : ((), (), target) = ((), (), ssBits) := by rw [hss]
            rw [hkey, Function.update_self, ite_eq_left rfl, ite_eq_left (Or.inl hss)]
          · have hkey : ((), (), target) ≠ ((), (), ssBits) := fun h => hss (congrArg (·.2.2) h)
            rw [Function.update_of_ne hkey]
            by_cases hy : y = ctx.kStarBits
            · rw [ite_eq_left hy, ite_eq_left (Or.inr hy)]
            · rw [ite_eq_right hy, ite_eq_right (by simp [hss, hy])]
      change ∑ ssBits : BitVec 1, ((uniform (BitVec 1)) ssBits).toReal *
          F25 (ctx.withSs ssBits) ctx.hCt ctx.hPk ctx.hFO = _
      simp_rw [hterm, ← Finset.mul_sum]
      by_cases hy : y = ctx.kStarBits
      · simp only [hy, or_true, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hcard1]; norm_num
      · simp only [hy, or_false, ↓reduceIte]
        linarith [c2_avg_bitVec1_eq target]
    simp_rw [hinner]
    have hsplit : ∀ ctx : HonestCtxNoSs c2Types 1,
        (honestCtxNoSsDist c2Config ctx).toReal *
          (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
           then (1 : ℝ) else 1 / 2) =
        (honestCtxNoSsDist c2Config ctx).toReal * (1 / 2) +
          (1 / 2) * ((honestCtxNoSsDist c2Config ctx).toReal *
            (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
             then (1 : ℝ) else 0)) := fun ctx => by
      by_cases h : ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
      · simp [h]; ring
      · simp [h]
    simp_rw [hsplit]
    have hsumm : Summable fun ctx : HonestCtxNoSs c2Types 1 =>
        (honestCtxNoSsDist c2Config ctx).toReal :=
      ENNReal.summable_toReal (by rw [(honestCtxNoSsDist c2Config).tsum_coe]; exact ENNReal.one_ne_top)
    have hsumm1 : Summable fun ctx : HonestCtxNoSs c2Types 1 =>
        (honestCtxNoSsDist c2Config ctx).toReal * (1 / 2) := hsumm.mul_right _
    have hsumm2 : Summable fun ctx : HonestCtxNoSs c2Types 1 =>
        (1 / 2) * ((honestCtxNoSsDist c2Config ctx).toReal *
          (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
           then (1 : ℝ) else 0)) :=
      (hsumm.of_nonneg_of_le
        (fun ctx => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (fun ctx => by split_ifs <;> linarith [ENNReal.toReal_nonneg (a := honestCtxNoSsDist c2Config ctx)])).mul_left _
    rw [hsumm1.tsum_add hsumm2, tsum_mul_right, hpmf_tsum_one, one_mul, tsum_mul_left]
    have heq_prob : ∑' ctx : HonestCtxNoSs c2Types 1,
        (honestCtxNoSsDist c2Config ctx).toReal *
          (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
           then (1 : ℝ) else 0) = 1 / 2 := by
      rw [← hF275_avg, honestFullAvg_eq_bind_bernoulli c2Config F275 hF275 (honestCtxNoSsDist c2Config) _
        (honestFullDist_eq_ctxNoSs_bind c2Config)]
      refine tsum_congr fun ctx => congrArg _ ?_
      have hdrop : ((((uniform c2Types.SharedSecret).map fun ss =>
          (ctx.withSs (c2Config.codec.toSharedSecretEquiv.symm ss),
            ctx.hCt, ctx.hPk, ctx.hFO)).bind fun p =>
          bernoulliPMF (F275 p.1 p.2.1 p.2.2.1 p.2.2.2)
            (hF275 p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF275 p.1 p.2.1 p.2.2.1 p.2.2.2).2)) =
          bernoulliPMF (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) := by
        rw [PMF.map, PMF.bind_bind]
        simp_rw [Function.comp_apply, PMF.pure_bind]
        change (uniform c2Types.SharedSecret).bind (fun _ =>
          bernoulliPMF (if ctx.hKdf ((), (), ctx.hSs (ctx.mStar ^^^ 1#1, ctx.hCt (ctx.mStar ^^^ 1#1))) = ctx.kStarBits
            then (1 : ℝ) else 0) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) = _
        exact pmf_bind_drop _ _
      rw [hdrop, bernoulliPMF_true_toReal]
    rw [heq_prob]; norm_num
  exact ⟨hprob25, hprob275, by linarith⟩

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

/-- **Structural wiring check (NOT a non-trivial security bound):** instantiates
`xiphos_unified_rom_ind_cca2_u12_prob_le` on the 1-bit weak-key config `romWeakUnifiedConfig`.
On this 1-bit alphabet (`δ_DFR = 1 / 2`, `γ = 1`, `ε_aead = 1`), the RHS is `≥ 1` (vacuous as a
distinguishing bound). The actual discriminating regression between key-averaged HHK17 DFR and
worst-case-over-keys DFR is the pair `romWeak_worstCase_dfr_false` and
`romWeak_keyAveraged_dfr_le_half`. -/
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

/-! ## Section 6: Non-degenerate `qD = 1` `RecordedHybridChain` + `CanonicalMFfpNgGame` test -/

/-- Canonical multi-key `M-FFP-NG` game over `romWeakTypes` (`M = 1`) with uniform honest key
distribution over `(s, rhoOf) : Bool × (Fin 1 → Bool)`. Here `s = true` (prob `1 / 2`) always fails
decryption and `s = false` (prob `1 / 2`) never fails, so every fixed candidate fails under an
independent key with exact probability `δInd = 1 / 2`. -/
noncomputable def canonicalWeakFfpGame : CanonicalMFfpNgGame romWeakTypes 1 where
  alg := romWeakAlg
  keyDist := FinDist.uniform (Bool × (Fin 1 → Bool))

/-- Non-degenerate `qD = 1` `RecordedHybridChain` where `R_X 0 ≠ R_S 0` on `failPre 0 = coordProj {true}`,
giving `roundFailProb 0 = 1 / 2 > 0` and exact hybrid gap `hybridProb 0 - hybridProb 1 = 1 / 2`. -/
noncomputable def nondegQ1FfpChain : RecordedHybridChain Bool 1 where
  init := (Real.sqrt 2 : ℂ)⁻¹ • (QState.basis true + QState.basis false)
  init_norm_le := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsq : ‖QState.basis true + QState.basis false‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp [QState.basis]; norm_num
    have hnorm : ‖QState.basis true + QState.basis false‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm, inv_mul_cancel₀ (by positivity)]
  preStep _ := LinearMap.id
  R_X _ := LinearMap.id
  R_S _ := coordProj {false}
  postFinal := LinearMap.id
  outProj := coordProj {true}
  failPre _ := coordProj {true}
  failPost _ := coordProj {true}
  outProj_isProj := coordProj_isProj _
  failPre_isProj _ := coordProj_isProj _
  failPost_isProj _ := coordProj_isProj _
  preStep_contr _ := IsContraction.id
  R_X_contr _ := IsContraction.id
  R_S_contr _ := (coordProj_isProj _).isContraction
  postFinal_contr := IsContraction.id
  outProj_comm_failPost _ _ := rfl
  postFinal_comm_failPost _ _ := rfl
  preStep_comm_failPost i j h := by omega
  R_X_comm_failPost i j h := by omega
  failPost_R_X _ _ := rfl
  failPost_R_S _ ψ := by
    ext b; cases b <;> simp [coordProj_apply]
  round_agree _ ψ := by
    ext b; cases b <;> simp [coordProj_apply]

/-- Secret-free `qD = 1` `MFfpNgAdv` submitting candidate `⟨0, false, false⟩` with unit-norm
output state `QState.basis true`. -/
noncomputable def nondegQ1FfpAdv : MFfpNgAdv (Fin 1 → Bool) (Fin 1) Bool Bool Bool 1 where
  run _ _ := QState.basis true
  run_norm_le _ _ := le_of_eq (QState.norm_basis _)
  readCandidate s := if s then some ⟨0, false, false⟩ else none

private theorem canonicalWeakFfpGame_keyDist_prob_eq_half
    (c : FfpCandidate (Fin 1) Bool Bool) :
    canonicalWeakFfpGame.keyDist.prob (fun sec =>
      canonicalWeakFfpGame.alg.pkeDecrypt sec.1
        (canonicalWeakFfpGame.alg.pkeEncrypt c.rand
          (canonicalWeakFfpGame.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg) = 1 / 2 := by
  have hcard : Fintype.card (Bool × (Fin 1 → Bool)) = 4 := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; norm_num
  have hsum : (∑ sec : Bool × (Fin 1 → Bool),
      if canonicalWeakFfpGame.alg.pkeDecrypt sec.1
          (canonicalWeakFfpGame.alg.pkeEncrypt c.rand
            (canonicalWeakFfpGame.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg
      then (1 : ℝ) else 0) = 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have ht : ∀ rho : Fin 1 → Bool,
        (if canonicalWeakFfpGame.alg.pkeDecrypt true
          (canonicalWeakFfpGame.alg.pkeEncrypt c.rand
            (canonicalWeakFfpGame.alg.derivePk true (rho c.idx)) c.msg) ≠ c.msg
        then (1 : ℝ) else 0) = 1 := by
      intro _; simp [canonicalWeakFfpGame, romWeakAlg]
    have hf : ∀ rho : Fin 1 → Bool,
        (if canonicalWeakFfpGame.alg.pkeDecrypt false
          (canonicalWeakFfpGame.alg.pkeEncrypt c.rand
            (canonicalWeakFfpGame.alg.derivePk false (rho c.idx)) c.msg) ≠ c.msg
        then (1 : ℝ) else 0) = 0 := by
      intro _; simp [canonicalWeakFfpGame, romWeakAlg]
    simp_rw [ht, hf]
    rw [Finset.sum_const, Finset.sum_const_zero, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    norm_num
  unfold FinDist.prob
  calc ∑ sec : Bool × (Fin 1 → Bool),
        (if canonicalWeakFfpGame.alg.pkeDecrypt sec.1
            (canonicalWeakFfpGame.alg.pkeEncrypt c.rand
              (canonicalWeakFfpGame.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg
         then canonicalWeakFfpGame.keyDist.w sec else 0)
      = (4 : ℝ)⁻¹ * ∑ sec : Bool × (Fin 1 → Bool),
          if canonicalWeakFfpGame.alg.pkeDecrypt sec.1
              (canonicalWeakFfpGame.alg.pkeEncrypt c.rand
                (canonicalWeakFfpGame.alg.derivePk sec.1 (sec.2 c.idx)) c.msg) ≠ c.msg
          then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sec _ => ?_
        change (if _ then ((Fintype.card (Bool × (Fin 1 → Bool)) : ℝ)⁻¹) else 0) = _
        rw [hcard]; split_ifs <;> ring
    _ = 1 / 2 := by rw [hsum]; norm_num

private theorem nondegQ1FfpChain_roundFailProb_eq_half :
    nondegQ1FfpChain.roundFailProb 0 = 1 / 2 := by
  simp only [RecordedHybridChain.roundFailProb, RecordedHybridChain.simStateAt,
    RecordedHybridChain.simStateBeforeAux, nondegQ1FfpChain,
    LinearMap.id_apply, measProb, EuclideanSpace.norm_sq_eq, Fintype.sum_bool,
    coordProj_apply, Set.mem_singleton_iff, ↓reduceIte, QState.basis]
  norm_num

private theorem nondegQ1FfpChain_hybridProb_zero :
    nondegQ1FfpChain.hybridProb 0 = 1 / 2 := by
  simp only [RecordedHybridChain.hybridProb, RecordedHybridChain.hybridStateAt,
    RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux,
    nondegQ1FfpChain, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, Nat.lt_irrefl,
    LinearMap.comp_apply, LinearMap.id_apply, measProb, EuclideanSpace.norm_sq_eq,
    Fintype.sum_bool, coordProj_apply, Set.mem_singleton_iff, ↓reduceIte, QState.basis]
  norm_num

private theorem nondegQ1FfpChain_hybridProb_one :
    nondegQ1FfpChain.hybridProb (Fin.last 1) = 0 := by
  simp only [RecordedHybridChain.hybridProb, RecordedHybridChain.hybridStateAt,
    RecordedHybridChain.realTailFrom, RecordedHybridChain.simStateBeforeAux,
    nondegQ1FfpChain, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte,
    LinearMap.id_apply, measProb, EuclideanSpace.norm_sq_eq, Fintype.sum_bool,
    coordProj_apply, Set.mem_singleton_iff, ↓reduceIte]
  norm_num

private theorem nondegQ1FfpAdv_stopProb_corr (i : Fin 2) :
    mFfpNgStopProbAt canonicalWeakFfpGame.toGame nondegQ1FfpAdv
      canonicalWeakFfpGame.toGame.corrDist i = 1 / 2 := by
  unfold mFfpNgStopProbAt
  change (canonicalWeakFfpGame.keyDist.map fun k => (canonicalWeakFfpGame.pubOf k, k)).expect _ = _
  rw [FinDist.expect_map]
  have hmeas : ∀ k : Bool × (Fin 1 → Bool),
      measProb (mFfpNgCheckProj canonicalWeakFfpGame.toGame nondegQ1FfpAdv.readCandidate
        (canonicalWeakFfpGame.pubOf k) k) (QState.basis true) =
        if canonicalWeakFfpGame.failCheck (canonicalWeakFfpGame.pubOf k) k ⟨0, false, false⟩ = true
        then (1 : ℝ) else 0 := fun k => by
    unfold measProb mFfpNgCheckProj
    rw [QState.norm_sq_eq, Fintype.sum_bool]
    change ‖(if mFfpNgFailOpt canonicalWeakFfpGame.toGame (canonicalWeakFfpGame.pubOf k) k
          (nondegQ1FfpAdv.readCandidate true) = true then QState.basis true true else 0)‖ ^ 2 +
        ‖(if mFfpNgFailOpt canonicalWeakFfpGame.toGame (canonicalWeakFfpGame.pubOf k) k
          (nondegQ1FfpAdv.readCandidate false) = true then QState.basis true false else 0)‖ ^ 2 = _
    by_cases h : canonicalWeakFfpGame.failCheck (canonicalWeakFfpGame.pubOf k) k
        ⟨0, false, false⟩ = true <;>
      simp [nondegQ1FfpAdv, mFfpNgFailOpt, CanonicalMFfpNgGame.toGame, QState.basis, h]
  change canonicalWeakFfpGame.keyDist.expect (fun k =>
      measProb (mFfpNgCheckProj canonicalWeakFfpGame.toGame nondegQ1FfpAdv.readCandidate
        (canonicalWeakFfpGame.pubOf k) k) (QState.basis true)) = 1 / 2
  simp_rw [hmeas]
  rw [← FinDist.prob_eq_expect_ite]
  simpa [CanonicalMFfpNgGame.failCheck] using
    canonicalWeakFfpGame_keyDist_prob_eq_half ⟨0, false, false⟩

/-- **Non-degenerate `qD = 1` component-level regression for `CanonicalMFfpNgGame.recorded_hybrid_le`:**
proves `roundFailProb 0 = 1 / 2 > 0`, `hybridProb 0 = 1 / 2 ≠ 0 = hybridProb (Fin.last 1)`,
and instantiates `CanonicalMFfpNgGame.recorded_hybrid_le` with exact `δInd = 1 / 2`. -/
theorem canonicalWeakFfp_recorded_hybrid_q1_inst :
    0 < nondegQ1FfpChain.roundFailProb 0 ∧
      nondegQ1FfpChain.hybridProb 0 = 1 / 2 ∧
      nondegQ1FfpChain.hybridProb (Fin.last 1) = 0 ∧
      |nondegQ1FfpChain.hybridProb 0 - nondegQ1FfpChain.hybridProb (Fin.last 1)| ≤
        2 * ((1 : ℝ) + 1) * mFfpNgBitGuessAdv canonicalWeakFfpGame.toGame nondegQ1FfpAdv +
          ((1 : ℝ) + 1) * (1 / 2) := by
  have hL : StoppingSimLink canonicalWeakFfpGame.toGame nondegQ1FfpAdv
      nondegQ1FfpChain.roundFailProb (1 / 2) :=
    { stop_round_eq := fun i => by
        fin_cases i
        change mFfpNgStopProbAt _ _ _ 0 = nondegQ1FfpChain.roundFailProb 0
        rw [nondegQ1FfpChain_roundFailProb_eq_half]
        exact nondegQ1FfpAdv_stopProb_corr _
      stop_last_eq := nondegQ1FfpAdv_stopProb_corr _ }
  refine ⟨by rw [nondegQ1FfpChain_roundFailProb_eq_half]; norm_num,
    nondegQ1FfpChain_hybridProb_zero,
    nondegQ1FfpChain_hybridProb_one, ?_⟩
  simpa using canonicalWeakFfpGame.recorded_hybrid_le nondegQ1FfpChain nondegQ1FfpAdv
    (by norm_num) (by norm_num)
    (fun c => le_of_eq (canonicalWeakFfpGame_keyDist_prob_eq_half c)) hL

/-! ## Section 7: Joint Non-Vacuity Witnesses for the Four Composed Kopis Capstones

Constructs concrete inhabitants on real Kopis-768 and Kopis-1024 parameters (`M = 10 ^ 6`,
`m = 256`) jointly discharging every hypothesis of all four composed capstones:

* `Xiphos.QROM.kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le`
* `Xiphos.QROM.kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le`
* `Xiphos.Kopis.SpreadBridge.kopis768_unified_rom_spread_discharged_242`
* `Xiphos.Kopis.SpreadBridge.kopis1024_unified_rom_spread_discharged_242`

**Honest scope:** these are **logical non-vacuity / satisfiability witnesses** confirming that no
subset of hypotheses is mutually contradictory on the real parameter sizes. They use constant
`genMat := fun _ => scaledIdMat P` (admissible by construction, so `kopisBadMatDist` and
`kopisBadMatMultiDist` never fire on the generated side and their `genMatDistAdvantage` terms are
bounded by the uniform bad-matrix mass `≤ 2 ^ (-923)` / `2 ^ (-903)` for Kopis-768 and
`≤ 2 ^ (-1205)` / `2 ^ (-1185)` for Kopis-1024 — not near `1`), raw-bit `genSecret`, constant-zero
`H_*` fields in `kopisWitnessOracles` (unused by `XiphosAlg.ofPrimitives`), `aeadEncrypt := ()`
over `Unit` carriers (`Ivk = Css = Epk = AeadCt = Note = Unit`, `Plaintext = Bool`),
always-rejecting `aeadDecrypt` (`εFresh = 0`, `ε_aead = 0`), and `LinearMap.id` blocks/projectors
(constant-output witness adversaries, so the distinguishing-advantage LHS is trivially `0`).
No concrete security bound is established for these artificial primitives (constant `genMat` is
insecure against a general distinguisher, and `pkeNoiseP` stays inside `[-p/4, p/4)` with failure
probability `0`); these witnesses are **not** pseudorandomness proofs for real TurboSHAKE/XOF,
nor security proofs for a concrete AEAD. -/

section JointKopisWitnesses

open Xiphos.Kopis.SpreadBridge

/-- Inject `Fin (10 ^ 6)` into 11-byte diversifiers via little-endian byte unpacking. -/
def kopisDivs1M : Fin (10 ^ 6) → Bytes 11 :=
  fun j => Vector.ofFn (unpackBytes 11 j.val)

/-- `kopisDivs1M` is injective since `10 ^ 6 < 256 ^ 11`. -/
theorem kopisDivs1M_injective : Function.Injective kopisDivs1M := by
  intro i j h
  apply Fin.ext
  have hpow : 10 ^ 6 < 256 ^ 11 := by norm_num
  have hfun : unpackBytes 11 i.val = unpackBytes 11 j.val :=
    funext fun k => by
      have hk := congrArg (fun v : Bytes 11 => v[k.val]) h
      simpa [kopisDivs1M] using hk
  have hi := packBytes_unpackBytes 11 i.val (lt_trans i.isLt hpow)
  have hj := packBytes_unpackBytes 11 j.val (lt_trans j.isLt hpow)
  rw [← hi, hfun, hj]

/-- Equivalence between `Bytes 32` messages and `Poly2 P` induced by a bijective `KopisCodec`. -/
def kopisMsgEquiv (P : XiphosParams) (codec : KopisCodec P) : Bytes 32 ≃ Poly2 P where
  toFun := codec.deserializeMsg
  invFun := codec.serializeMsg
  left_inv := codec.serializeMsg_deserializeMsg
  right_inv := codec.deserializeMsg_serializeMsg

/-- Concrete `KopisHashOracles` using constant `scaledIdMat P` and raw-bit `bitVec256ToSecretVec`
transferred over `bitVec256EquivBytes32`. Non-vacuity witness only, not pseudorandom. -/
def kopisWitnessOracles (P : XiphosParams) (h256 : 256 ≤ P.n) : KopisHashOracles P where
  H_kg _ := (Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0)
  H_div _ _ := Vector.replicate 32 0
  H_pk _ := Vector.replicate 32 0
  H_fo _ _ := ⟨Vector.replicate 32 0, Vector.replicate 32 0⟩
  H_ct _ := Vector.replicate 32 0
  H_ss _ _ := Vector.replicate 32 0
  H_fb _ _ := Vector.replicate 32 0
  samplers :=
    { genMat := fun _ => scaledIdMat P
      genSecret := fun r => bitVec256ToSecretVec P h256 (bitVec256EquivBytes32.symm r) }

/-- Minimal external hybrid operations over `Unit` carriers and `Bool` plaintexts (`pt0 = false`,
`pt1 = true`). `aeadDecrypt` always returns `none`, yielding `εFresh = 0` and `ε_aead = 0`. -/
def kopisWitnessHybridOps (P : XiphosParams) :
    KopisHybridOps P Unit Unit Unit Unit Bool Unit where
  kaAgree _ _ := ()
  aeadEncrypt _ _ := ()
  aeadDecrypt _ _ := none
  extractDiv _ := Vector.replicate P.divLen 0
  checkNote _ _ _ := none

/-- Concrete `XiphosTypes` used by the four joint Kopis witness theorems. -/
abbrev kopisWitnessTypes (P : XiphosParams) : XiphosTypes :=
  kopisXiphosTypes P Unit Unit Unit Unit Bool Unit

/-- Default decryption query used by the `qD = 1` witness adversaries. -/
def kopisWitnessDecapQuery (P : XiphosParams) : DecapQuery (kopisWitnessTypes P) where
  epk := ()
  aeadCt := ()
  ctX := Vector.replicate P.ctSize 0

/-- Default quantum oracle register state for `kopisWitnessQAdv`. -/
def kopisWitnessQReg (P : XiphosParams) :
    MultiReg (xiphosQDom (kopisWitnessTypes P)) (fun _ => 256) Bool :=
  (fun i =>
    match i with
    | .H_div => ((Vector.replicate 32 0, Vector.replicate P.divLen 0), 0#256)
    | .H_ct => (Vector.replicate P.ctSize 0, 0#256)
    | .H_ss => ((Vector.replicate 32 0, Vector.replicate 32 0), 0#256)
    | .H_fb => ((Vector.replicate 32 0, Vector.replicate 32 0), 0#256)
    | .H_pk => (Vector.replicate P.pkSize 0, 0#256)
    | .H_FO => ((Vector.replicate 32 0, Vector.replicate 32 0), 0#256)
    | .H_KDF => (((), (), Vector.replicate 32 0), 0#256),
   false)

/-- Non-degenerate-budget `InteractiveXiphosQAdv` (`qD = 1`, `qRO i = 2` for every oracle `i`, so
`0 < qRO .H_FO + qRO .H_ss`) using identity block unitaries and constant basis state. -/
noncomputable def kopisWitnessQAdv (P : XiphosParams) :
    InteractiveXiphosQAdv (kopisWitnessTypes P) (10 ^ 6) 256 1 Bool where
  sched _ := [.H_div, .H_ct, .H_ss, .H_fb, .H_pk, .H_FO, .H_KDF]
  initStateOf _ := QState.basis (kopisWitnessQReg P)
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  queryExtractOf _ _ _ := kopisWitnessDecapQuery P
  outProjOf _ _ := LinearMap.id
  outProjOf_isProj _ _ := ⟨LinearMap.id_comp _, fun _ _ => rfl⟩

/-- `kopisWitnessQAdv` asks every oracle exactly twice across its two blocks. -/
theorem kopisWitnessQAdv_qRO (P : XiphosParams) (i : XiphosOracleId) :
    (kopisWitnessQAdv P).qRO i = 2 := by
  simp only [kopisWitnessQAdv, InteractiveXiphosQAdv.qRO, totalQueryCount,
    List.count_cons, List.count_nil]
  cases i <;> norm_num

/-- Adaptive `UnifiedCcaAdversary` making `1` decryption query and `1` direct query to every one
of the seven random oracles (`qRO i = 1`, `qD = 1`). -/
def kopisWitnessUnifiedAdv (P : XiphosParams) :
    UnifiedCcaAdversary (kopisWitnessTypes P) (10 ^ 6) where
  run _ :=
    .decQuery (kopisWitnessDecapQuery P) fun _ =>
    .roQuery .H_div (Vector.replicate 32 0, Vector.replicate P.divLen 0) fun _ =>
    .roQuery .H_ct (Vector.replicate P.ctSize 0) fun _ =>
    .roQuery .H_ss (Vector.replicate 32 0, Vector.replicate 32 0) fun _ =>
    .roQuery .H_fb (Vector.replicate 32 0, Vector.replicate 32 0) fun _ =>
    .roQuery .H_pk (Vector.replicate P.pkSize 0) fun _ =>
    .roQuery .H_FO (Vector.replicate 32 0, Vector.replicate 32 0) fun _ =>
    .roQuery .H_KDF ((), (), Vector.replicate 32 0) fun _ =>
      .pure false
  qRO _ := 1
  qD := 1
  queryBound _ := by
    refine CcaQueryBound.decQuery (qD := 0) fun _ => ?_
    refine (CcaQueryBound.roQuery (qRO := Function.update (fun _ => 1) .H_div 0) fun _ => ?_).mono
      (fun j => by cases j <;> decide) le_rfl
    refine (CcaQueryBound.roQuery (qRO := Function.update
      (Function.update (fun _ => 1) .H_div 0) .H_ct 0) fun _ => ?_).mono
      (fun j => by cases j <;> decide) le_rfl
    refine (CcaQueryBound.roQuery (qRO := Function.update (Function.update
      (Function.update (fun _ => 1) .H_div 0) .H_ct 0) .H_ss 0) fun _ => ?_).mono
      (fun j => by cases j <;> decide) le_rfl
    refine (CcaQueryBound.roQuery (qRO := Function.update (Function.update (Function.update
      (Function.update (fun _ => 1) .H_div 0) .H_ct 0) .H_ss 0) .H_fb 0) fun _ => ?_).mono
      (fun j => by cases j <;> decide) le_rfl
    refine (CcaQueryBound.roQuery (qRO := Function.update (Function.update (Function.update
      (Function.update (Function.update (fun _ => 1) .H_div 0) .H_ct 0) .H_ss 0) .H_fb 0)
      .H_pk 0) fun _ => ?_).mono (fun j => by cases j <;> decide) le_rfl
    refine (CcaQueryBound.roQuery (qRO := Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (fun _ => 1) .H_div 0) .H_ct 0) .H_ss 0)
      .H_fb 0) .H_pk 0) .H_FO 0) fun _ => ?_).mono (fun j => by cases j <;> decide) le_rfl
    refine (CcaQueryBound.roQuery (qRO := fun _ => 0) fun _ =>
      CcaQueryBound.pure false _ _).mono (fun j => by cases j <;> decide) le_rfl

/-- `compressToRpErr` vanishes on exact multiples of `2 ^ shiftQP`. -/
private theorem compressToRpErr_mul_two_pow_shiftQP (P : XiphosParams) (x : ZMod P.q) :
    compressToRpErr P (((2 ^ P.shiftQP : ℕ) : ZMod P.q) * x) = 0 := by
  have hh1_lt : P.h1 < 2 ^ P.shiftQP := by
    have := Nat.two_pow_pos P.shiftQP
    have := P.two_pow_shiftQP_eq_two_mul_h1
    omega
  have hq : P.q = 2 ^ P.shiftQP * P.p := P.q_eq_shift_mul_p
  have hmul : ((2 ^ P.shiftQP : ℕ) : ZMod P.q) * x =
      ((2 ^ P.shiftQP * (x.val % P.p) : ℕ) : ZMod P.q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul]
    have hsplit : 2 ^ P.shiftQP * x.val = P.q * (x.val / P.p) + 2 ^ P.shiftQP * (x.val % P.p) := by
      calc 2 ^ P.shiftQP * x.val
          = 2 ^ P.shiftQP * (P.p * (x.val / P.p) + x.val % P.p) := by rw [Nat.div_add_mod]
        _ = (2 ^ P.shiftQP * P.p) * (x.val / P.p) + 2 ^ P.shiftQP * (x.val % P.p) := by ring
        _ = P.q * (x.val / P.p) + 2 ^ P.shiftQP * (x.val % P.p) :=
            congrArg (fun t => t * (x.val / P.p) + 2 ^ P.shiftQP * (x.val % P.p)) hq.symm
    rw [hsplit, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hlt : 2 ^ P.shiftQP * (x.val % P.p) + P.h1 < P.q := by
    calc 2 ^ P.shiftQP * (x.val % P.p) + P.h1
        < 2 ^ P.shiftQP * (x.val % P.p) + 2 ^ P.shiftQP := by omega
      _ = 2 ^ P.shiftQP * (x.val % P.p + 1) := by ring
      _ ≤ 2 ^ P.shiftQP * P.p := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.mod_lt _ P.p_pos))
      _ = P.q := hq.symm
  rw [hmul]
  unfold compressToRpErr
  rw [show (((2 ^ P.shiftQP * (x.val % P.p) : ℕ) : ZMod P.q) + (P.h1 : ZMod P.q)) =
      ((2 ^ P.shiftQP * (x.val % P.p) + P.h1 : ℕ) : ZMod P.q) by push_cast; rfl,
    ZMod.val_natCast_of_lt hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hh1_lt, sub_self]

/-- `scaledIdMat P` is symmetric under `matTranspose`. -/
private theorem matTranspose_scaledIdMat (P : XiphosParams) :
    matTranspose (scaledIdMat P) = scaledIdMat P := by
  funext i j
  change scaledIdMat P j i = scaledIdMat P i j
  by_cases h : i = j
  · subst h; rfl
  · simp [scaledIdMat, h, Ne.symm h]

/-- `compressToR10ErrVec` vanishes identically on `matVecMul (scaledIdMat P) u`. -/
private theorem compressToR10ErrVec_scaledIdMat (P : XiphosParams)
    (u : VecR (ZMod P.q) P.n P.ℓ) :
    compressToR10ErrVec P (matVecMul (scaledIdMat P) u) = fun _ => 0 := by
  funext i; ext k
  change compressToRpErr P ((matVecMul (scaledIdMat P) u i).coeff k) = 0
  rw [show matVecMul (scaledIdMat P) u i =
      (⟨fun r => if r.val = 0 then ((2 ^ P.shiftQP : ℕ) : ZMod P.q) else 0⟩ : PolyQ P) * u i by
    change (∑ j : Fin P.ℓ, scaledIdMat P i j * u j) = _
    rw [Finset.sum_eq_single i]
    · simp [scaledIdMat]
    · intro j _ hj; simp [scaledIdMat, hj.symm]
    · intro h; exact absurd (Finset.mem_univ _) h]
  rw [Poly.mul_coeff, Finset.sum_eq_single ⟨0, k.pos⟩]
  · simp only [↓reduceIte, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    exact compressToRpErr_mul_two_pow_shiftQP P ((u i).coeff k)
  · intro r _ hr
    have hne : r.val ≠ 0 := fun h => hr (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `pkeInnerNoiseQ` vanishes identically under `scaledIdMat P` for all secrets `s, s'`. -/
private theorem kopis_scaledIdMat_pkeInnerNoiseQ_eq_zero (P : XiphosParams)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) :
    pkeInnerNoiseQ P (scaledIdMat P) s s' = 0 := by
  simp [pkeInnerNoiseQ, matTranspose_scaledIdMat, compressToR10ErrVec_scaledIdMat, vecDot]

/-- Under `scaledIdMat P`, `pkeNoiseP` stays inside `[-p/4, p/4)` whenever
`shiftPT - 1 < logP - 2` (true for both Kopis-768 and Kopis-1024). -/
private theorem kopis_scaledIdMat_noiseP_bounds (P : XiphosParams)
    (hshift : P.shiftPT - 1 < P.logP - 2)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) (k : Fin P.n) :
    -((P.p / 4 : ℕ) : ℤ) ≤ (pkeNoiseP P (scaledIdMat P) s s' m).coeff k ∧
      (pkeNoiseP P (scaledIdMat P) s s' m).coeff k < ((P.p / 4 : ℕ) : ℤ) := by
  have hp4 : P.p / 4 = 2 ^ (P.logP - 2) := by
    rw [P.p_eq_four_mul_quarter, Nat.mul_div_right _ (by omega)]
  have hlt : (2 ^ (P.shiftPT - 1) : ℤ) ≤ ((2 ^ (P.logP - 2) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hshift.le
  rw [hp4]
  simp only [pkeNoiseP, kopis_scaledIdMat_pkeInnerNoiseQ_eq_zero, Poly.zero_coeff,
    Int.zero_ediv, zero_add, pkeCiphertextNoiseP, compressToRTErrPoly, Poly.map_coeff]
  have ⟨hlo, hhi⟩ := compressToRTErr_bounds P
    ((vecDot (compressToR10 P (matVecMul (matTranspose (scaledIdMat P)) s))
      (vecMap (castQP P) s') - encodeMsgPoly P m).coeff k)
  exact ⟨by omega, by omega⟩

/-- Under `scaledIdMat P`, `pkeNoiseQ` stays strictly inside `[-q/4, q/4)` on every coordinate. -/
private theorem kopis_scaledIdMat_not_exceeds (P : XiphosParams)
    (hshift : P.shiftPT - 1 < P.logP - 2)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) (k : Fin P.n) :
    ¬ kopisNoiseQExceeds P ((pkeNoiseQ P (scaledIdMat P) s s' m).coeff k) := by
  have hq4 : P.q / 4 = 2 ^ P.shiftQP * (P.p / 4) := by
    have hp4 : P.p / 4 = 2 ^ (P.logP - 2) := by
      rw [P.p_eq_four_mul_quarter, Nat.mul_div_right _ (by omega)]
    rw [P.q_eq_shift_mul_p, hp4, P.p_eq_four_mul_quarter,
      ← Nat.mul_assoc, Nat.mul_comm (2 ^ P.shiftQP) 4, Nat.mul_assoc, Nat.mul_div_right _ (by omega)]
  have ⟨hlo, hhi⟩ := kopis_scaledIdMat_noiseP_bounds P hshift s s' m k
  have hpos : (0 : ℤ) ≤ ((2 ^ P.shiftQP : ℕ) : ℤ) := by positivity
  rw [kopisNoiseQExceeds, pkeNoiseQ_eq_shift_mul_pkeNoiseP, hq4, Nat.cast_mul]
  rintro (h | h)
  · have := mul_le_mul_of_nonneg_left hlo hpos; linarith
  · have := mul_lt_mul_of_pos_left hhi (by exact_mod_cast Nat.two_pow_pos P.shiftQP :
      (0 : ℤ) < ((2 ^ P.shiftQP : ℕ) : ℤ))
    linarith

/-- Under `scaledIdMat P`, `KopisCoeffTailBound` holds for every nonnegative `ε` (tail mass `0`). -/
private theorem kopis_scaledIdMat_coeffTailBound (P : XiphosParams)
    (hshift : P.shiftPT - 1 < P.logP - 2)
    {Ω : Type*} [Fintype Ω] (ν : PMF Ω)
    (secS secS' : Ω → VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) {ε : ℝ} (hε : 0 ≤ ε) :
    KopisCoeffTailBound P ν (fun _ => scaledIdMat P) secS secS' m ε := by
  refine ⟨fun k => ?_⟩
  have hfalse : ∀ ω : Ω, ¬ kopisNoiseQExceeds P
      (dfrLinearForm P
        (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P (scaledIdMat P) (secS ω) (secS' ω) idx),
                     pkeNoiseSignSecret P (secS ω) (secS' ω) k idx))
        (roundErrRtVal P (pkeNoiseRtIndex P (scaledIdMat P) (secS ω) (secS' ω) m k))) := by
    intro ω
    rw [← pkeNoiseQ_coeff_eq_dfrLinearForm P (scaledIdMat P) (secS ω) (secS' ω) m k]
    exact kopis_scaledIdMat_not_exceeds P hshift (secS ω) (secS' ω) m k
  have hzero : pmfProb ν (fun ω => kopisNoiseQExceeds P
      (dfrLinearForm P
        (fun idx => (roundErrRpVal P (pkeNoiseRpIndices P (scaledIdMat P) (secS ω) (secS' ω) idx),
                     pkeNoiseSignSecret P (secS ω) (secS' ω) k idx))
        (roundErrRtVal P (pkeNoiseRtIndex P (scaledIdMat P) (secS ω) (secS' ω) m k)))) = 0 := by
    simp [pmfProb, hfalse]
  rw [hzero]
  exact hε

/-- Under `scaledIdMat P`, algebraic Kopis PKE decryption is always exact (failure rate `0`). -/
private theorem kopis_scaledIdMat_pkeDecrypt_eq (P : XiphosParams)
    (hshift : P.shiftPT - 1 < P.logP - 2)
    (s s' : VecR (ZMod P.q) P.n P.ℓ) (m : Poly2 P) :
    pkeDecrypt P s (pkeEncryptFromNonce P (pkeKeyGenFromSamples P (scaledIdMat P) s) m s') = m :=
  pkeDecrypt_pkeEncrypt_eq_of_noiseP_bounds P (scaledIdMat P) s s' m
    (kopis_scaledIdMat_noiseP_bounds P hshift s s' m)

/-- Transfer `samplerDistAdvantage` across a bijection `e : α ≃ β` on the seed space. -/
private theorem samplerDistAdvantage_comp_equiv {α β S : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (gen : α → S) (target : PMF S) (D : S → PMF Bool) :
    samplerDistAdvantage (fun b => gen (e.symm b)) target D =
      samplerDistAdvantage gen target D := by
  unfold samplerDistAdvantage
  have hsym : (uniform β).map e.symm = uniform α :=
    uniform_map_bijective e.symm e.symm.bijective
  rw [show (uniform β).map (fun b => gen (e.symm b)) = (uniform α).map gen by
    rw [← hsym, PMF.map_comp]; rfl]

/-- Transfer the restricted `hSam` and `hSamEmb` bounds from `kopis_restricted_hSam_witness` on
`BitVec 256` to `Bytes 32` via `bitVec256EquivBytes32`. -/
private theorem kopis_witness_hSam_bounds (P : XiphosParams) {k : ℕ}
    (h256 : 256 ≤ P.n) (hμp : P.μ < P.p) (hk : 256 ≤ k)
    (hmin : ∀ s : VecR (ZMod P.q) P.n P.ℓ, cbdSecretPMF P s ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹) :
    let H := kopisWitnessOracles P h256
    (∀ rho : Bytes 32,
      admissibleKopisMat P ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹ (H.samplers.genMat rho) →
      ∀ c, samplerDistAdvantage H.samplers.genSecret (cbdSecretPMF P)
        (kopisSpreadVecDist P (H.samplers.genMat rho) c) ≤
        ENNReal.ofReal (((2 ^ 256 : ℕ) : ℝ)⁻¹)) ∧
    (∀ rho : Bytes 32,
      admissibleKopisMat P ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ (H.samplers.genMat rho) →
      ∀ c, samplerDistAdvantage H.samplers.genSecret (cbdSecretPMF P)
        (kopisSpreadVecDist P (H.samplers.genMat rho) c) ≤ ((2 ^ 243 : ℕ) : ℝ≥0∞)⁻¹) ∧
    (∀ c, samplerDistAdvantage H.samplers.genSecret (cbdSecretPMF P)
      (kopisSpreadEmbedDist P c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹) := by
  let _ : Fintype (BitVec 256) := Fintype.ofEquiv (Fin (2 ^ 256))
    ⟨BitVec.ofFin, BitVec.toFin, BitVec.toFin_ofFin, BitVec.ofFin_toFin⟩
  obtain ⟨hadm, hvec, hemb⟩ := kopis_restricted_hSam_witness P h256 hμp hk hmin
  have hvec_bytes : ∀ (rho : Bytes 32) c,
      samplerDistAdvantage (kopisWitnessOracles P h256).samplers.genSecret (cbdSecretPMF P)
        (kopisSpreadVecDist P (scaledIdMat P) c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro rho c
    rw [show (kopisWitnessOracles P h256).samplers.genSecret =
        fun b => bitVec256ToSecretVec P h256 (bitVec256EquivBytes32.symm b) from rfl,
      samplerDistAdvantage_comp_equiv bitVec256EquivBytes32]
    exact hvec 0#256 (hadm 0#256) c
  have hemb_bytes : ∀ c,
      samplerDistAdvantage (kopisWitnessOracles P h256).samplers.genSecret (cbdSecretPMF P)
        (kopisSpreadEmbedDist P c) ≤ ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro c
    rw [show (kopisWitnessOracles P h256).samplers.genSecret =
        fun b => bitVec256ToSecretVec P h256 (bitVec256EquivBytes32.symm b) from rfl,
      samplerDistAdvantage_comp_equiv bitVec256EquivBytes32]
    exact hemb c
  have hofReal : ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((2 ^ 256 : ℕ) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 ^ 256 : ℕ)),
      ENNReal.ofReal_natCast]
  have h256_243 : ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 ^ 243 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by decide))
  exact ⟨fun rho _ c => (hvec_bytes rho c).trans_eq hofReal,
    fun rho _ c => (hvec_bytes rho c).trans h256_243,
    hemb_bytes⟩

/-- Concrete Kopis-768 `HonestQromConfig` (`M = 10 ^ 6, m = 256`) for the joint witness. -/
noncomputable def kopis768JointQromConfig :
    HonestQromConfig (kopisWitnessTypes xiphos768Params) (10 ^ 6) 256 :=
  kopis768HonestQromConfig (kopisWitnessOracles xiphos768Params (by decide))
    (kopisWitnessHybridOps xiphos768Params) kopisDivs1M kopisDivs1M_injective
    ⟨0, by norm_num⟩ () () false true

/-- Concrete Kopis-768 `HonestMlwrBridge` for the joint witness. -/
noncomputable def kopis768JointMlwrBridge :
    HonestMlwrBridge
      (Secret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (EncSecret := VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Matrix := MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (Sample := VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (CtU := VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (CtMask := PolyT xiphos768Params) (CtTag := PolyT xiphos768Params)
      kopis768JointQromConfig :=
  kopis768HonestMlwrBridge (kopisWitnessOracles xiphos768Params (by decide))
    (kopisWitnessHybridOps xiphos768Params) kopisDivs1M kopisDivs1M_injective
    ⟨0, by norm_num⟩ () () false true

/-- Concrete Kopis-1024 `HonestQromConfig` (`M = 10 ^ 6, m = 256`) for the joint witness. -/
noncomputable def kopis1024JointQromConfig :
    HonestQromConfig (kopisWitnessTypes xiphos1024Params) (10 ^ 6) 256 :=
  kopis1024HonestQromConfig (kopisWitnessOracles xiphos1024Params (by decide))
    (kopisWitnessHybridOps xiphos1024Params) kopisDivs1M kopisDivs1M_injective
    ⟨0, by norm_num⟩ () () false true

/-- Concrete Kopis-1024 `HonestMlwrBridge` for the joint witness. -/
noncomputable def kopis1024JointMlwrBridge :
    HonestMlwrBridge
      (Secret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (EncSecret := VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Matrix := MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (Sample := VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (CtU := VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (CtMask := PolyT xiphos1024Params) (CtTag := PolyT xiphos1024Params)
      kopis1024JointQromConfig :=
  kopis1024HonestMlwrBridge (kopisWitnessOracles xiphos1024Params (by decide))
    (kopisWitnessHybridOps xiphos1024Params) kopisDivs1M kopisDivs1M_injective
    ⟨0, by norm_num⟩ () () false true

/-- Concrete Kopis-768 `UnifiedConfig` (`M = 10 ^ 6`) for the joint witness. -/
noncomputable def kopis768JointUnifiedConfig :
    UnifiedConfig (kopisWitnessTypes xiphos768Params)
      (VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (MatR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (VecR (ZMod xiphos768Params.p) xiphos768Params.n xiphos768Params.ℓ)
      (PolyT xiphos768Params) (PolyT xiphos768Params) (10 ^ 6) :=
  kopis768UnifiedConfig (kopisWitnessOracles xiphos768Params (by decide))
    (kopisWitnessHybridOps xiphos768Params) kopisDivs1M kopisDivs1M_injective
    ⟨0, by norm_num⟩ () () false true

/-- Concrete Kopis-1024 `UnifiedConfig` (`M = 10 ^ 6`) for the joint witness. -/
noncomputable def kopis1024JointUnifiedConfig :
    UnifiedConfig (kopisWitnessTypes xiphos1024Params)
      (VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (MatR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (VecR (ZMod xiphos1024Params.p) xiphos1024Params.n xiphos1024Params.ℓ)
      (PolyT xiphos1024Params) (PolyT xiphos1024Params) (10 ^ 6) :=
  kopis1024UnifiedConfig (kopisWitnessOracles xiphos1024Params (by decide))
    (kopisWitnessHybridOps xiphos1024Params) kopisDivs1M kopisDivs1M_injective
    ⟨0, by norm_num⟩ () () false true

/-- **Joint non-vacuity witness for Kopis-768 tight QROM capstone (`M = 10 ^ 6, m = 256`).**
Instantiates `kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le` with `εSam = 2 ^ (-256)`,
`εFresh = 0`, `qD = 1`, and `qRO i = 2` for every oracle `i` (so `0 < qRO .H_FO + qRO .H_ss`).
Logical satisfiability witness only: constant `genMat := fun _ => scaledIdMat xiphos768Params`
is admissible (`genMatDistAdvantage` is bounded by the uniform bad-matrix mass `≤ 2 ^ (-923)` /
`2 ^ (-903)`), with zero PKE failure probability and constant-output adversary (see section
header). -/
theorem kopis768_implicit_hq_tight_joint_witness :
    let cfg := kopis768JointQromConfig
    let br := kopis768JointMlwrBridge
    let A := kopisWitnessQAdv xiphos768Params
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + ((2 ^ 256 : ℕ) : ℝ)⁻¹
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 923 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos768Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 903 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)).toReal
    pkeChallengeDfr cfg ≤ (2 ^ 136 : ℝ)⁻¹ ∧
      |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
        implicitHqTightPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey (2 ^ 116 : ℝ)⁻¹ 0 +
        implicitHqTightPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey (2 ^ 116 : ℝ)⁻¹ 0 +
        (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
          (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let w : KopisQromWiring xiphos768Params kopis768JointQromConfig kopis768JointMlwrBridge :=
    { ctVecBPrime := fun ct => (kopis768Codec.deserializeCt ct).vecBPrime
      ctVecBPrime_encrypt := fun s rho r msg => by
        change (kopis768Codec.deserializeCt (kopis768Codec.serializeCt
          (pkeEncryptFromNonce xiphos768Params
            ⟨scaledIdMat xiphos768Params, _⟩ _ _))).vecBPrime = _
        rw [kopis768Codec.deserializeCt_serializeCt]
        rfl }
  have hSam := (kopis_witness_hSam_bounds xiphos768Params (k := 1436)
    (by decide) (by decide) (by decide) kopis768_ephemeral_min_entropy_error_bound.2.2).1
  have hfail : ∀ s matSeed msg r,
      kopis768JointQromConfig.alg.pkeDecrypt s
        (kopis768JointQromConfig.alg.pkeEncrypt r
          (kopis768JointQromConfig.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos768Params s
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (kopis768JointMlwrBridge.genMat matSeed) s)
          (kopisMsgEquiv xiphos768Params kopis768Codec msg)
          (kopis768JointMlwrBridge.genSecret r)) ≠
        kopisMsgEquiv xiphos768Params kopis768Codec msg := by
    intro s matSeed msg r
    change kopis768Codec.serializeMsg (pkeDecrypt xiphos768Params s (kopis768Codec.deserializeCt
      (kopis768Codec.serializeCt (pkeEncryptFromNonce xiphos768Params
        ⟨scaledIdMat xiphos768Params, (kopis768Codec.deserializePk
          (kopis768Codec.serializePk
            (compressToR10 xiphos768Params (matVecMul (matTranspose (scaledIdMat xiphos768Params)) s),
              matSeed))).1⟩
        (kopis768Codec.deserializeMsg msg) (kopis768JointMlwrBridge.genSecret r))))) ≠ msg ↔ _
    rw [kopis768Codec.deserializeCt_serializeCt, kopis768Codec.deserializePk_serializePk]
    change kopis768Codec.serializeMsg (pkeDecrypt xiphos768Params s
      (pkeEncryptFromNonce xiphos768Params
        (pkeKeyGenFromSamples xiphos768Params (scaledIdMat xiphos768Params) s)
        (kopis768Codec.deserializeMsg msg) (kopis768JointMlwrBridge.genSecret r))) ≠ msg ↔
      pkeDecrypt xiphos768Params s
        (pkeEncryptFromNonce xiphos768Params
          (pkeKeyGenFromSamples xiphos768Params (scaledIdMat xiphos768Params) s)
          (kopis768Codec.deserializeMsg msg) (kopis768JointMlwrBridge.genSecret r)) ≠
        kopis768Codec.deserializeMsg msg
    constructor
    · intro h heq; exact h (by rw [heq, kopis768Codec.serializeMsg_deserializeMsg])
    · intro h heq
      have hd := congrArg kopis768Codec.deserializeMsg heq
      rw [kopis768Codec.deserializeMsg_serializeMsg] at hd
      exact h hd
  exact kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le
    kopis768JointQromConfig kopis768JointMlwrBridge w id
    (kopisMsgEquiv xiphos768Params kopis768Codec) (kopisWitnessQAdv xiphos768Params)
    (εSam := ((2 ^ 256 : ℕ) : ℝ)⁻¹) (εFresh := 0) (by positivity) hSam hfail
    (fun j => kopis_scaledIdMat_coeffTailBound xiphos768Params (by decide) _ _ _ 0 (by positivity))
    (fun c => by
      unfold aeadFreshAcceptProb
      have hnone : ∀ k : (kopisWitnessTypes xiphos768Params).AeadKey,
          kopis768JointQromConfig.alg.aeadDecrypt k c = none := fun _ => rfl
      simp only [hnone, Option.isSome_none, Bool.false_eq_true, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div, le_refl])

/-- **Joint non-vacuity witness for Kopis-1024 tight QROM capstone (`M = 10 ^ 6, m = 256`).**
Instantiates `kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le` with `εSam = 2 ^ (-256)`,
`εFresh = 0`, `qD = 1`, and `qRO i = 2` for every oracle `i` (so `0 < qRO .H_FO + qRO .H_ss`).
Logical satisfiability witness only: constant `genMat := fun _ => scaledIdMat xiphos1024Params`
is admissible (`genMatDistAdvantage` is bounded by the uniform bad-matrix mass `≤ 2 ^ (-1205)` /
`2 ^ (-1185)`), with zero PKE failure probability and constant-output adversary (see section
header). -/
theorem kopis1024_implicit_hq_tight_joint_witness :
    let cfg := kopis1024JointQromConfig
    let br := kopis1024JointMlwrBridge
    let A := kopisWitnessQAdv xiphos1024Params
    let τ : ℝ≥0∞ := ((2 ^ (2 * 256) : ℕ) : ℝ≥0∞)⁻¹
    let εSpread : ℝ := ((2 ^ 256 : ℕ) : ℝ)⁻¹ + ((2 ^ 256 : ℕ) : ℝ)⁻¹
    let εSpreadUnpub : ℝ := εSpread + ((2 ^ 1205 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage 1 br.genMat (kopisBadMatDist xiphos1024Params τ)).toReal
    let εBadKey : ℝ := ((2 ^ 1185 : ℕ) : ℝ)⁻¹ +
      (genMatDistAdvantage (10 ^ 6) br.genMat (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)).toReal
    pkeChallengeDfr cfg ≤ (2 ^ 165 : ℝ)⁻¹ ∧
      |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
        implicitHqTightPerBitBound cfg br A false εSpreadUnpub εSpread εBadKey (2 ^ 145 : ℝ)⁻¹ 0 +
        implicitHqTightPerBitBound cfg br A true εSpreadUnpub εSpread εBadKey (2 ^ 145 : ℝ)⁻¹ 0 +
        (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
          (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  let w : KopisQromWiring xiphos1024Params kopis1024JointQromConfig kopis1024JointMlwrBridge :=
    { ctVecBPrime := fun ct => (kopis1024Codec.deserializeCt ct).vecBPrime
      ctVecBPrime_encrypt := fun s rho r msg => by
        change (kopis1024Codec.deserializeCt (kopis1024Codec.serializeCt
          (pkeEncryptFromNonce xiphos1024Params
            ⟨scaledIdMat xiphos1024Params, _⟩ _ _))).vecBPrime = _
        rw [kopis1024Codec.deserializeCt_serializeCt]
        rfl }
  have hSam := (kopis_witness_hSam_bounds xiphos1024Params (k := 1718)
    (by decide) (by decide) (by decide) kopis1024_ephemeral_min_entropy_error_bound.2.2).1
  have hfail : ∀ s matSeed msg r,
      kopis1024JointQromConfig.alg.pkeDecrypt s
        (kopis1024JointQromConfig.alg.pkeEncrypt r
          (kopis1024JointQromConfig.alg.derivePk s matSeed) msg) ≠ msg ↔
      pkeDecrypt xiphos1024Params s
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (kopis1024JointMlwrBridge.genMat matSeed) s)
          (kopisMsgEquiv xiphos1024Params kopis1024Codec msg)
          (kopis1024JointMlwrBridge.genSecret r)) ≠
        kopisMsgEquiv xiphos1024Params kopis1024Codec msg := by
    intro s matSeed msg r
    change kopis1024Codec.serializeMsg (pkeDecrypt xiphos1024Params s (kopis1024Codec.deserializeCt
      (kopis1024Codec.serializeCt (pkeEncryptFromNonce xiphos1024Params
        ⟨scaledIdMat xiphos1024Params, (kopis1024Codec.deserializePk
          (kopis1024Codec.serializePk
            (compressToR10 xiphos1024Params (matVecMul (matTranspose (scaledIdMat xiphos1024Params)) s),
              matSeed))).1⟩
        (kopis1024Codec.deserializeMsg msg) (kopis1024JointMlwrBridge.genSecret r))))) ≠ msg ↔ _
    rw [kopis1024Codec.deserializeCt_serializeCt, kopis1024Codec.deserializePk_serializePk]
    change kopis1024Codec.serializeMsg (pkeDecrypt xiphos1024Params s
      (pkeEncryptFromNonce xiphos1024Params
        (pkeKeyGenFromSamples xiphos1024Params (scaledIdMat xiphos1024Params) s)
        (kopis1024Codec.deserializeMsg msg) (kopis1024JointMlwrBridge.genSecret r))) ≠ msg ↔
      pkeDecrypt xiphos1024Params s
        (pkeEncryptFromNonce xiphos1024Params
          (pkeKeyGenFromSamples xiphos1024Params (scaledIdMat xiphos1024Params) s)
          (kopis1024Codec.deserializeMsg msg) (kopis1024JointMlwrBridge.genSecret r)) ≠
        kopis1024Codec.deserializeMsg msg
    constructor
    · intro h heq; exact h (by rw [heq, kopis1024Codec.serializeMsg_deserializeMsg])
    · intro h heq
      have hd := congrArg kopis1024Codec.deserializeMsg heq
      rw [kopis1024Codec.deserializeMsg_serializeMsg] at hd
      exact h hd
  exact kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le
    kopis1024JointQromConfig kopis1024JointMlwrBridge w id
    (kopisMsgEquiv xiphos1024Params kopis1024Codec) (kopisWitnessQAdv xiphos1024Params)
    (εSam := ((2 ^ 256 : ℕ) : ℝ)⁻¹) (εFresh := 0) (by positivity) hSam hfail
    (fun j => kopis_scaledIdMat_coeffTailBound xiphos1024Params (by decide) _ _ _ 0 (by positivity))
    (fun c => by
      unfold aeadFreshAcceptProb
      have hnone : ∀ k : (kopisWitnessTypes xiphos1024Params).AeadKey,
          kopis1024JointQromConfig.alg.aeadDecrypt k c = none := fun _ => rfl
      simp only [hnone, Option.isSome_none, Bool.false_eq_true, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div, le_refl])

/-- **Joint non-vacuity witness for Kopis-768 Classical-ROM capstone at `γ = 242` (`M = 10 ^ 6`).**
Instantiates `kopis768_unified_rom_spread_discharged_242` with `dfrExp = 116`, `ε_aead = 0`,
`qH = 1`, and `qD = 1` (calling `O_Dec^{U12}` and all seven random oracles). Logical
satisfiability witness only: constant `genMat := fun _ => scaledIdMat xiphos768Params` is
admissible (`genMatDistAdvantage` is bounded by the uniform bad-matrix mass `≤ 2 ^ (-923)` /
`2 ^ (-903)`), with zero PKE failure probability and constant-output adversary (see section
header). -/
theorem kopis768_unified_rom_242_joint_witness :
    let ucfg := kopis768JointUnifiedConfig
    let A := kopisWitnessUnifiedAdv xiphos768Params
    let τ : ℝ≥0∞ := ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
    let εBadSingle := ((2 ^ 923 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage 1 ucfg.cfg.genMat (kopisBadMatDist xiphos768Params τ)
    let εBadMulti := ((2 ^ 903 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage (10 ^ 6) ucfg.cfg.genMat (kopisBadMatMultiDist xiphos768Params (10 ^ 6) τ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCapTotal ucfg A 1 1 116 ((2 ^ 242 : ℕ) : ℝ≥0∞)⁻¹ 0 +
      2 * ((1 + 8 * 1 : ℕ) : ℝ≥0∞) * εBadMulti +
      ((102 * 10 ^ 6 + 4 * 1 + 4 * 1 : ℕ) : ℝ≥0∞) * εBadSingle := by
  have ⟨_, hSamVec, hSamEmb⟩ := kopis_witness_hSam_bounds xiphos768Params (k := 1436)
    (by decide) (by decide) (by decide) kopis768_ephemeral_min_entropy_error_bound.2.2
  have hDFR : ∑' s : VecR (ZMod xiphos768Params.q) xiphos768Params.n xiphos768Params.ℓ,
      cbdSecretPMF xiphos768Params s *
        ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
          pkeMaxKeyDfr kopis768JointUnifiedConfig.cfg.alg s
            (fun j => (kopis768JointUnifiedConfig.cfg.diversifiers j,
              kopis768JointUnifiedConfig.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 116)⁻¹ := by
    have hzero : ∀ s (rho : Fin (10 ^ 6) → Bytes 32),
        pkeMaxKeyDfr kopis768JointUnifiedConfig.cfg.alg s
          (fun j => (kopis768JointUnifiedConfig.cfg.diversifiers j,
            kopis768JointUnifiedConfig.cfg.alg.derivePk s (rho j))) = 0 := by
      intro s rho
      unfold pkeMaxKeyDfr
      refine nonpos_iff_eq_zero.mp (iSup_le fun j => ?_)
      unfold pkeKeyDfr
      refine iSup_le fun msg => ?_
      have hno : ∀ r : Bytes 32,
          kopis768JointUnifiedConfig.cfg.alg.pkeDecrypt s
            (kopis768JointUnifiedConfig.cfg.alg.pkeEncrypt r
              (kopis768JointUnifiedConfig.cfg.alg.derivePk s (rho j)) msg) = msg := by
        intro r
        change kopis768Codec.serializeMsg (pkeDecrypt xiphos768Params s
          (kopis768Codec.deserializeCt (kopis768Codec.serializeCt
            (pkeEncryptFromNonce xiphos768Params
              ⟨scaledIdMat xiphos768Params, (kopis768Codec.deserializePk
                (kopis768Codec.serializePk (_, rho j))).1⟩
              (kopis768Codec.deserializeMsg msg)
              (kopis768JointUnifiedConfig.cfg.genSecret r))))) = msg
        rw [kopis768Codec.deserializeCt_serializeCt, kopis768Codec.deserializePk_serializePk]
        change kopis768Codec.serializeMsg (pkeDecrypt xiphos768Params s
          (pkeEncryptFromNonce xiphos768Params
            (pkeKeyGenFromSamples xiphos768Params (scaledIdMat xiphos768Params) s)
            (kopis768Codec.deserializeMsg msg)
            (kopis768JointUnifiedConfig.cfg.genSecret r))) = msg
        rw [kopis_scaledIdMat_pkeDecrypt_eq xiphos768Params (by decide),
          kopis768Codec.serializeMsg_deserializeMsg]
      simp [hno]
    simp_rw [hzero]
    simp
  exact kopis768_unified_rom_spread_discharged_242
    (kopisWitnessTypes xiphos768Params) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    kopis768JointUnifiedConfig
    (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun rho b => by
      change (kopis768Codec.deserializePk (kopis768Codec.serializePk (b, rho))).2 = rho
      rw [kopis768Codec.deserializePk_serializePk])
    (fun r pk m => by
      change (kopis768Codec.deserializeCt (kopis768Codec.serializeCt
        (pkeEncryptFromNonce xiphos768Params ⟨scaledIdMat xiphos768Params, _⟩ _ _))).vecBPrime = _
      rw [kopis768Codec.deserializeCt_serializeCt]
      rfl)
    hSamVec hSamEmb (dfrExp := 116) (ε_aead := 0) hDFR
    (fun c => by simp [kopis768JointUnifiedConfig, kopis768UnifiedConfig, kopisUnifiedConfig,
      kopisXiphosAlg, XiphosAlg.ofPrimitives, kopisWitnessHybridOps])
    (kopisWitnessUnifiedAdv xiphos768Params) (qH := 1) (qD := 1) (fun _ => le_rfl) le_rfl

/-- **Joint non-vacuity witness for Kopis-1024 Classical-ROM capstone at `γ = 242` (`M = 10 ^ 6`).**
Instantiates `kopis1024_unified_rom_spread_discharged_242` with `dfrExp = 145`, `ε_aead = 0`,
`qH = 1`, and `qD = 1` (calling `O_Dec^{U12}` and all seven random oracles). Logical
satisfiability witness only: constant `genMat := fun _ => scaledIdMat xiphos1024Params` is
admissible (`genMatDistAdvantage` is bounded by the uniform bad-matrix mass `≤ 2 ^ (-1205)` /
`2 ^ (-1185)`), with zero PKE failure probability and constant-output adversary (see section
header). -/
theorem kopis1024_unified_rom_242_joint_witness :
    let ucfg := kopis1024JointUnifiedConfig
    let A := kopisWitnessUnifiedAdv xiphos1024Params
    let τ : ℝ≥0∞ := ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹
    let εBadSingle := ((2 ^ 1205 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage 1 ucfg.cfg.genMat (kopisBadMatDist xiphos1024Params τ)
    let εBadMulti := ((2 ^ 1185 : ℕ) : ℝ≥0∞)⁻¹ +
      genMatDistAdvantage (10 ^ 6) ucfg.cfg.genMat (kopisBadMatMultiDist xiphos1024Params (10 ^ 6) τ)
    pmfDist (unifiedGame0Dist ucfg A false) (unifiedGame0Dist ucfg A true) ≤
      unifiedCapTotal ucfg A 1 1 145 ((2 ^ 242 : ℕ) : ℝ≥0∞)⁻¹ 0 +
      2 * ((1 + 8 * 1 : ℕ) : ℝ≥0∞) * εBadMulti +
      ((102 * 10 ^ 6 + 4 * 1 + 4 * 1 : ℕ) : ℝ≥0∞) * εBadSingle := by
  have ⟨_, hSamVec, hSamEmb⟩ := kopis_witness_hSam_bounds xiphos1024Params (k := 1718)
    (by decide) (by decide) (by decide) kopis1024_ephemeral_min_entropy_error_bound.2.2
  have hDFR : ∑' s : VecR (ZMod xiphos1024Params.q) xiphos1024Params.n xiphos1024Params.ℓ,
      cbdSecretPMF xiphos1024Params s *
        ∑' rho : Fin (10 ^ 6) → Bytes 32, (uniform (Fin (10 ^ 6) → Bytes 32)) rho *
          pkeMaxKeyDfr kopis1024JointUnifiedConfig.cfg.alg s
            (fun j => (kopis1024JointUnifiedConfig.cfg.diversifiers j,
              kopis1024JointUnifiedConfig.cfg.alg.derivePk s (rho j))) ≤
      ((2 : ℝ≥0∞) ^ 145)⁻¹ := by
    have hzero : ∀ s (rho : Fin (10 ^ 6) → Bytes 32),
        pkeMaxKeyDfr kopis1024JointUnifiedConfig.cfg.alg s
          (fun j => (kopis1024JointUnifiedConfig.cfg.diversifiers j,
            kopis1024JointUnifiedConfig.cfg.alg.derivePk s (rho j))) = 0 := by
      intro s rho
      unfold pkeMaxKeyDfr
      refine nonpos_iff_eq_zero.mp (iSup_le fun j => ?_)
      unfold pkeKeyDfr
      refine iSup_le fun msg => ?_
      have hno : ∀ r : Bytes 32,
          kopis1024JointUnifiedConfig.cfg.alg.pkeDecrypt s
            (kopis1024JointUnifiedConfig.cfg.alg.pkeEncrypt r
              (kopis1024JointUnifiedConfig.cfg.alg.derivePk s (rho j)) msg) = msg := by
        intro r
        change kopis1024Codec.serializeMsg (pkeDecrypt xiphos1024Params s
          (kopis1024Codec.deserializeCt (kopis1024Codec.serializeCt
            (pkeEncryptFromNonce xiphos1024Params
              ⟨scaledIdMat xiphos1024Params, (kopis1024Codec.deserializePk
                (kopis1024Codec.serializePk (_, rho j))).1⟩
              (kopis1024Codec.deserializeMsg msg)
              (kopis1024JointUnifiedConfig.cfg.genSecret r))))) = msg
        rw [kopis1024Codec.deserializeCt_serializeCt, kopis1024Codec.deserializePk_serializePk]
        change kopis1024Codec.serializeMsg (pkeDecrypt xiphos1024Params s
          (pkeEncryptFromNonce xiphos1024Params
            (pkeKeyGenFromSamples xiphos1024Params (scaledIdMat xiphos1024Params) s)
            (kopis1024Codec.deserializeMsg msg)
            (kopis1024JointUnifiedConfig.cfg.genSecret r))) = msg
        rw [kopis_scaledIdMat_pkeDecrypt_eq xiphos1024Params (by decide),
          kopis1024Codec.serializeMsg_deserializeMsg]
      simp [hno]
    simp_rw [hzero]
    simp
  exact kopis1024_unified_rom_spread_discharged_242
    (kopisWitnessTypes xiphos1024Params) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    kopis1024JointUnifiedConfig
    (fun _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun rho b => by
      change (kopis1024Codec.deserializePk (kopis1024Codec.serializePk (b, rho))).2 = rho
      rw [kopis1024Codec.deserializePk_serializePk])
    (fun r pk m => by
      change (kopis1024Codec.deserializeCt (kopis1024Codec.serializeCt
        (pkeEncryptFromNonce xiphos1024Params ⟨scaledIdMat xiphos1024Params, _⟩ _ _))).vecBPrime = _
      rw [kopis1024Codec.deserializeCt_serializeCt]
      rfl)
    hSamVec hSamEmb (dfrExp := 145) (ε_aead := 0) hDFR
    (fun c => by simp [kopis1024JointUnifiedConfig, kopis1024UnifiedConfig, kopisUnifiedConfig,
      kopisXiphosAlg, XiphosAlg.ofPrimitives, kopisWitnessHybridOps])
    (kopisWitnessUnifiedAdv xiphos1024Params) (qH := 1) (qD := 1) (fun _ => le_rfl) le_rfl

end JointKopisWitnesses

end Xiphos.Meta.InhabitanceTests
