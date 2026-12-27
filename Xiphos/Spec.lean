module

public import Xiphos.Params

@[expose] public section

/-!
# Xiphos specification: diversified Kopis KEM

This module formalizes the core cryptographic specification of Xiphos from
`docs/draft-str4d-xiphos.md`: secret-key expansion, diversified public-key derivation,
encapsulation, PKE decryption, and closure-based decapsulation with constant-time-style
fallback selection and Fujisaki–Okamoto (FO) re-encryption validation.

## Objects and operations

* `XiphosPrimitives`: abstract bundle of hash, key-derivation, and PKE primitives with named
  fields and no defaults.
* `ParamPrimitives`: parameter-indexed byte-array instantiation over `XiphosParams`
  (`Xiphos.Params`), fixing `Sk`, `D`, `Pk`, `Ct`, and 32-byte seed/hash/message types to
  `Vector UInt8` of lengths `skSize`, `divLen`, `pkSize`, `ctSize`, and `32`, with all-zero
  fallback diversifier `Vector.replicate params.divLen 0`.
* `XiphosExpandSecretKey`, `XiphosDerivePublicKey`, `XiphosSkToPk`: secret-key expansion and
  diversified public-key derivation sharing one secret vector `s` across diversifiers.
* `XiphosEncap`: encapsulation deriving `r` from the second half of the FO hash and deriving the
  provisional shared secret `k` from `(randomness, H_ct(ct))`.
* `XiphosPkeDecrypt`, `XiphosProvisionalKey`, `XiphosDecapTrace`, `XiphosDecap`: closure-based
  decapsulation. The fallback matrix seed `H_fb(z, cth)` and re-encryption run unconditionally;
  acceptance is the non-short-circuiting conjunction `inner.isOk` and `ct = cprime`.

## Main results

* `xiphosDecap_xiphosEncap_eq`: functional correctness when PKE decryption recovers the message
  and the closure returns `ok d v` on the honest provisional key.
* `xiphosDecap_eq_some_iff`: exact acceptance characterization (closure success with diversifier
  `d` and matching FO re-encryption under `XiphosSkToPk P sk d`).
* `xiphosDecap_rejects_closure_err`, `xiphosDecap_rejects_mismatched_ct`,
  `xiphosDecap_rejects_non_fo_rand`, `xiphosDecap_rejects_modified_ct`,
  `xiphosDecap_rejects_wrong_div`: re-encryption rejection soundness covering prototype findings
  F-02 (cases a, b, and c) and F-04.
* `xiphosDecapTrace_fallback_on_err`: explicit confirmation that a failing closure routes
  through `(H_fb(z, cth), zeroDiv)` and is rejected even if the fallback re-encryption collides
  with `ct`.

## Scope and boundaries

This module models exact functional behavior and branchless selection structure over abstract
primitives. Timing side channels of external closures and concrete Kopis-768/1024 byte
encodings live outside this module.
-/

namespace Xiphos.Spec

/-- Non-short-circuiting Boolean conjunction mirroring the draft's `&` operator
(`docs/draft-str4d-xiphos.md`), which evaluates both operands before combining them. -/
def ctAnd (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => false

/-- Non-short-circuiting `ctAnd` has the same truth table as standard Boolean `&&`. -/
theorem ctAnd_eq_and (a b : Bool) : ctAnd a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time-style value selection: returns `whenTrue` when `cond = true` and `whenFalse`
when `cond = false`, taking both branches as evaluated inputs. -/
def ctSelect {α : Type} (cond : Bool) (whenTrue whenFalse : α) : α :=
  match cond with
  | true => whenTrue
  | false => whenFalse

/-- Selecting on `true` returns the first candidate. -/
theorem ctSelect_true {α : Type} (whenTrue whenFalse : α) :
    ctSelect true whenTrue whenFalse = whenTrue := rfl

/-- Selecting on `false` returns the second candidate. -/
theorem ctSelect_false {α : Type} (whenTrue whenFalse : α) :
    ctSelect false whenTrue whenFalse = whenFalse := rfl

/-- Expanded Xiphos secret key `(s, z, mat_seed)` produced by `XiphosExpandSecretKey`
(`docs/draft-str4d-xiphos.md` and `SecretKey` in `crates/xiphos/src/kem.rs`). All three fields
are secret; in particular `matSeed` must remain hidden for diversified-key unlinkability. -/
structure ExpandedSk (SecVec Seed : Type) where
  /-- Secret polynomial vector `s` shared across all diversified public keys. -/
  s : SecVec
  /-- Implicit-rejection fallback seed `z`. -/
  z : Seed
  /-- Secret base matrix seed `mat_seed` diversified with each diversifier `d`. -/
  matSeed : Seed

/-- Derived diversified public key `(pk_d, pkh_d)` returned by `XiphosDerivePublicKey`. -/
structure DerivedPk (Pk PkHash : Type) where
  /-- Serialized diversified public key `pk_d`. -/
  pk : Pk
  /-- Public-key hash `pkh_d = H_pk(pk_d)` bound into FO encryption randomness. -/
  pkh : PkHash

/-- Split 64-byte output of the Fujisaki–Okamoto hash `H_fo(randomness, pkh_d)`. Kopis uses
`kopisSharedSecret` (`b[0..32]`), which Xiphos discards while retaining `pkeRand` (`b[32..64]`). -/
structure FoOutput (FoHead PkeRand : Type) where
  /-- First 32 bytes `b[0..32]`, discarded by Xiphos (`docs/draft-str4d-xiphos.md`). -/
  kopisSharedSecret : FoHead
  /-- Second 32 bytes `b[32..64]`, used as PKE encryption randomness `r`. -/
  pkeRand : PkeRand

/-- Encapsulation output `(k, ct)` returned by `XiphosEncap`. -/
structure EncapResult (K Ct : Type) where
  /-- Provisional shared secret `k = H_ss(randomness, H_ct(ct))`. -/
  sharedSecret : K
  /-- PKE ciphertext `ct = PkeEncrypt(r, pk_d, randomness)`. -/
  ct : Ct

/-- Outcome returned by the enclosing decryption closure in `XiphosDecap`, mirroring
`Result<([u8; DIVERSIFIER_SIZE], T), DecryptionError>` in `docs/draft-str4d-xiphos.md` and
`ClosureOutput` in `crates/xiphos/src/kem.rs`. -/
inductive ClosureResult (D T : Type) where
  /-- Enclosing decryption succeeded, returning recovered diversifier `d` and candidate `value`. -/
  | ok (d : D) (value : T)
  /-- Enclosing decryption failed with a single undifferentiated error. -/
  | err
  deriving DecidableEq, Repr

namespace ClosureResult

/-- Success flag of a closure outcome (`true` for `ok`, `false` for `err`). -/
def isOk {D T : Type} : ClosureResult D T → Bool
  | .ok _ _ => true
  | .err => false

/-- Extracts the diversifier from `ok d _`, or returns `fallback` on `err`. -/
def diversifierOr {D T : Type} (fallback : D) : ClosureResult D T → D
  | .ok d _ => d
  | .err => fallback

/-- Converts a standard `Option (D × T)` closure output into a `ClosureResult`. -/
def ofOption {D T : Type} : Option (D × T) → ClosureResult D T
  | some (d, value) => .ok d value
  | none => .err

/-- Converts a `ClosureResult` into `Option (D × T)`. -/
def toOption {D T : Type} : ClosureResult D T → Option (D × T)
  | .ok d value => some (d, value)
  | .err => none

/-- Round-tripping `ofOption` followed by `toOption` is the identity. -/
theorem toOption_ofOption {D T : Type} (x : Option (D × T)) :
    (ofOption x).toOption = x := by
  cases x with
  | none => rfl
  | some p => rfl

/-- Round-tripping `toOption` followed by `ofOption` is the identity. -/
theorem ofOption_toOption {D T : Type} (x : ClosureResult D T) :
    ofOption x.toOption = x := by
  cases x with
  | ok d v => rfl
  | err => rfl

end ClosureResult

/-- Abstract cryptographic primitive bundle for Xiphos (`docs/draft-str4d-xiphos.md`). Every
type and oracle/PKE operation is an explicit named field with no defaults so concrete
instantiations must supply every component intentionally. -/
structure XiphosPrimitives where
  /-- Secret key seed type (`[u8; SK_SIZE]`). -/
  Sk : Type
  /-- Expanded secret vector type (`VecR13`). -/
  SecVec : Type
  /-- 32-byte seed type used for `mat_seed`, `z`, `rho_d`, and `dummy_mat_seed`. -/
  Seed : Type
  /-- Diversifier type (`[u8; DIVERSIFIER_SIZE]`). -/
  D : Type
  /-- Serialized public key type (`[u8; PK_SIZE]`). -/
  Pk : Type
  /-- Public-key hash type (`[u8; 32]`). -/
  PkHash : Type
  /-- Encapsulation randomness / PKE plaintext message type (`[u8; 32]`). -/
  Msg : Type
  /-- Serialized ciphertext type (`[u8; CT_SIZE]`). -/
  Ct : Type
  /-- Ciphertext hash type (`[u8; 32]`). -/
  CtHash : Type
  /-- Provisional shared secret type (`[u8; 32]`). -/
  K : Type
  /-- First 32 bytes of `DOMSEP_FO` output (`b[0..32]`, discarded by Xiphos). -/
  FoHead : Type
  /-- Second 32 bytes of `DOMSEP_FO` output (`b[32..64]`, PKE encryption randomness). -/
  PkeRand : Type
  /-- Decidable equality on ciphertexts, required for the re-encryption comparison `ct = cprime`. -/
  decEqCt : DecidableEq Ct
  /-- All-zero fallback diversifier `[0u8; DIVERSIFIER_SIZE]` used when the closure fails. -/
  zeroDiv : D
  /-- Secret-key expansion `XiphosExpandSecretKey` using `DOMSEP_KGEXPAND` and `GenSecret`. -/
  expandSk : Sk → ExpandedSk SecVec Seed
  /-- Diversified matrix-seed derivation `TurboSHAKE256(mat_seed || d, 32, DOMSEP_DIVERSIFY)`. -/
  H_div : Seed → D → Seed
  /-- Public-key hash `TurboSHAKE256(pk_d, 32, DOMSEP_PKHASH)`. -/
  H_pk : Pk → PkHash
  /-- Fujisaki–Okamoto expansion `TurboSHAKE256(randomness || pkh_d, 64, DOMSEP_FO)`. -/
  H_fo : Msg → PkHash → FoOutput FoHead PkeRand
  /-- Ciphertext hash `TurboSHAKE256(ct, 32, DOMSEP_CTHASH)`. -/
  H_ct : Ct → CtHash
  /-- Provisional shared-secret hash `TurboSHAKE256(randomness || cth, 32, DOMSEP_SHAREDSECRET)`. -/
  H_ss : Msg → CtHash → K
  /-- Fallback matrix-seed hash `TurboSHAKE256(z || cth, 32, DOMSEP_FALLBACK)`. -/
  H_fb : Seed → CtHash → Seed
  /-- Kopis public-key computation
  `serialize_vec(10, CompressToR10(transpose(GenMat(rho)) * s)) || rho`. -/
  derivePkFromRho : SecVec → Seed → Pk
  /-- Kopis PKE encryption `PkeEncrypt(r, pk_d, randomness)`. -/
  pkeEncrypt : PkeRand → Pk → Msg → Ct
  /-- Kopis PKE decryption `PkeDecrypt(s, ct)` recovering the 32-byte message. -/
  pkeDecrypt : SecVec → Ct → Msg

/-- Fixed-length byte array of length `len`, mirroring Rust `[u8; len]`. -/
abbrev Bytes (len : Nat) : Type := Vector UInt8 len

/-- All-zero byte array `[0u8; len]` used for the fallback diversifier `[0u8; DIVERSIFIER_SIZE]`. -/
def zeroBytes (len : Nat) : Bytes len := Vector.replicate len 0

/-- Decidable ciphertext equality test using `P.decEqCt`, avoiding `Decidable` instance drift
under rewriting. -/
def ctEq (P : XiphosPrimitives) (a b : P.Ct) : Bool :=
  @decide (a = b) (P.decEqCt a b)

/-- `ctEq P a b = true` holds if and only if `a = b`. -/
theorem ctEq_eq_true_iff (P : XiphosPrimitives) (a b : P.Ct) :
    ctEq P a b = true ↔ a = b := by
  unfold ctEq
  exact @decide_eq_true_iff (a = b) (P.decEqCt a b)

/-- `ctEq P a a = true` for every ciphertext `a`. -/
theorem ctEq_self (P : XiphosPrimitives) (a : P.Ct) : ctEq P a a = true :=
  (ctEq_eq_true_iff P a a).mpr rfl

/-- Parameter-indexed Xiphos primitives over `params : XiphosParams`, pinning byte-array lengths
to `params.skSize`, `params.divLen`, `params.pkSize`, `params.ctSize`, and `32` bytes for seeds,
hashes, messages, and shared keys (`docs/draft-str4d-xiphos.md`, Parameters). -/
structure ParamPrimitives (params : XiphosParams) where
  /-- Expanded secret vector type (`VecR13` of rank `params.ℓ`). -/
  SecVec : Type
  /-- Secret-key expansion `XiphosExpandSecretKey` using `DOMSEP_KGEXPAND` and `GenSecret`. -/
  expandSk : Bytes params.skSize → ExpandedSk SecVec (Bytes 32)
  /-- Diversified matrix-seed derivation `TurboSHAKE256(mat_seed || d, 32, DOMSEP_DIVERSIFY)`. -/
  H_div : Bytes 32 → Bytes params.divLen → Bytes 32
  /-- Public-key hash `TurboSHAKE256(pk_d, 32, DOMSEP_PKHASH)`. -/
  H_pk : Bytes params.pkSize → Bytes 32
  /-- Fujisaki–Okamoto expansion `TurboSHAKE256(randomness || pkh_d, 64, DOMSEP_FO)`. -/
  H_fo : Bytes 32 → Bytes 32 → FoOutput (Bytes 32) (Bytes 32)
  /-- Ciphertext hash `TurboSHAKE256(ct, 32, DOMSEP_CTHASH)`. -/
  H_ct : Bytes params.ctSize → Bytes 32
  /-- Provisional shared-secret hash `TurboSHAKE256(randomness || cth, 32, DOMSEP_SHAREDSECRET)`. -/
  H_ss : Bytes 32 → Bytes 32 → Bytes 32
  /-- Fallback matrix-seed hash `TurboSHAKE256(z || cth, 32, DOMSEP_FALLBACK)`. -/
  H_fb : Bytes 32 → Bytes 32 → Bytes 32
  /-- Kopis public-key computation
  `serialize_vec(10, CompressToR10(transpose(GenMat(rho)) * s)) || rho`. -/
  derivePkFromRho : SecVec → Bytes 32 → Bytes params.pkSize
  /-- Kopis PKE encryption `PkeEncrypt(r, pk_d, randomness)`. -/
  pkeEncrypt : Bytes 32 → Bytes params.pkSize → Bytes 32 → Bytes params.ctSize
  /-- Kopis PKE decryption `PkeDecrypt(s, ct)` recovering the 32-byte message. -/
  pkeDecrypt : SecVec → Bytes params.ctSize → Bytes 32

/-- Converts a parameter-indexed `ParamPrimitives params` bundle into an abstract
`XiphosPrimitives` instance with `zeroDiv = zeroBytes params.divLen`. -/
def ParamPrimitives.toPrimitives {params : XiphosParams}
    (PP : ParamPrimitives params) : XiphosPrimitives where
  Sk := Bytes params.skSize
  SecVec := PP.SecVec
  Seed := Bytes 32
  D := Bytes params.divLen
  Pk := Bytes params.pkSize
  PkHash := Bytes 32
  Msg := Bytes 32
  Ct := Bytes params.ctSize
  CtHash := Bytes 32
  K := Bytes 32
  FoHead := Bytes 32
  PkeRand := Bytes 32
  decEqCt := inferInstance
  zeroDiv := zeroBytes params.divLen
  expandSk := PP.expandSk
  H_div := PP.H_div
  H_pk := PP.H_pk
  H_fo := PP.H_fo
  H_ct := PP.H_ct
  H_ss := PP.H_ss
  H_fb := PP.H_fb
  derivePkFromRho := PP.derivePkFromRho
  pkeEncrypt := PP.pkeEncrypt
  pkeDecrypt := PP.pkeDecrypt

/-! ## Core Xiphos algorithms -/

/-- `XiphosExpandSecretKey` (`docs/draft-str4d-xiphos.md`): expands `sk` into `(s, z, matSeed)`. -/
def XiphosExpandSecretKey (P : XiphosPrimitives) (sk : P.Sk) : ExpandedSk P.SecVec P.Seed :=
  P.expandSk sk

/-- `XiphosDerivePublicKey` (`docs/draft-str4d-xiphos.md`): derives `rho_d = H_div(matSeed, d)`,
reconstructs `pk_d` from `(s, rho_d)`, and hashes `pkh_d = H_pk(pk_d)`. -/
def XiphosDerivePublicKey (P : XiphosPrimitives) (s : P.SecVec) (matSeed : P.Seed) (d : P.D) :
    DerivedPk P.Pk P.PkHash :=
  let rhoD := P.H_div matSeed d
  let pkD := P.derivePkFromRho s rhoD
  let pkhD := P.H_pk pkD
  { pk := pkD, pkh := pkhD }

/-- `XiphosSkToPk` (`docs/draft-str4d-xiphos.md`): derives the diversified public key `pk_d`
for secret key `sk` and diversifier `d`. -/
def XiphosSkToPk (P : XiphosPrimitives) (sk : P.Sk) (d : P.D) : P.Pk :=
  let exp := XiphosExpandSecretKey P sk
  (XiphosDerivePublicKey P exp.s exp.matSeed d).pk

/-- `XiphosEncap` (`docs/draft-str4d-xiphos.md`): encapsulates `randomness` to `pkD`, returning
the ciphertext-bound provisional shared secret `k` and ciphertext `ct`. -/
def XiphosEncap (P : XiphosPrimitives) (randomness : P.Msg) (pkD : P.Pk) :
    EncapResult P.K P.Ct :=
  let pkhD := P.H_pk pkD
  let b := P.H_fo randomness pkhD
  let r := b.pkeRand
  let ct := P.pkeEncrypt r pkD randomness
  let cth := P.H_ct ct
  let k := P.H_ss randomness cth
  { sharedSecret := k, ct := ct }

/-- `XiphosPkeDecrypt` (`docs/draft-str4d-xiphos.md`): expands `sk` and runs Kopis PKE
decryption on `ct` to recover the 32-byte candidate message. -/
def XiphosPkeDecrypt (P : XiphosPrimitives) (sk : P.Sk) (ct : P.Ct) : P.Msg :=
  let exp := XiphosExpandSecretKey P sk
  P.pkeDecrypt exp.s ct

/-- Unchecked provisional shared-key derivation `H_ss(XiphosPkeDecrypt P sk ct, H_ct(ct))`
supplied to the enclosing closure during `XiphosDecap` (`unchecked::shared_key` in
`crates/xiphos/src/kem.rs`). This is not a validated KEM key. -/
def XiphosProvisionalKey (P : XiphosPrimitives) (sk : P.Sk) (ct : P.Ct) : P.K :=
  let randomness := XiphosPkeDecrypt P sk ct
  let cth := P.H_ct ct
  P.H_ss randomness cth

/-- Complete execution record of `XiphosDecap`, exposing every intermediate step so theorems can
inspect the unconditional fallback path and re-encryption check alongside the final output. -/
structure DecapTrace (P : XiphosPrimitives) (T : Type) where
  /-- Recovered PKE message `randomness`. -/
  randomness : P.Msg
  /-- Ciphertext hash `cth = H_ct(ct)`. -/
  cth : P.CtHash
  /-- Provisional shared secret `k = H_ss(randomness, cth)` handed to the closure. -/
  provisionalKey : P.K
  /-- Unconditionally computed fallback matrix seed `H_fb(z, cth)`. -/
  dummyMatSeed : P.Seed
  /-- Raw outcome returned by the enclosing closure. -/
  inner : ClosureResult P.D T
  /-- Matrix seed selected for key reconstruction (`matSeed` on `ok`, `dummyMatSeed` on `err`). -/
  selectedMatSeed : P.Seed
  /-- Diversifier selected for key reconstruction (`d` on `ok`, `zeroDiv` on `err`). -/
  selectedDiv : P.D
  /-- Reconstructed public key and hash `(pk_d, pkh_d)`. -/
  derivedPk : DerivedPk P.Pk P.PkHash
  /-- Re-encrypted candidate ciphertext `cprime`. -/
  reencCt : P.Ct
  /-- Combined acceptance bit `ctAnd inner.isOk (ct = reencCt)`. -/
  accept : Bool
  /-- Final released output (`some value` iff `accept = true`, otherwise `none`). -/
  output : Option T

/-- Executes `XiphosDecap` (`docs/draft-str4d-xiphos.md`) and returns its full `DecapTrace`.
Both `dummyMatSeed` and the re-encryption `cprime` are computed unconditionally regardless of
whether `decrypt` succeeds, and `accept` evaluates both `inner.isOk` and `ct = cprime`. -/
def XiphosDecapTrace (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) : DecapTrace P T :=
  let exp := XiphosExpandSecretKey P sk
  let randomness := P.pkeDecrypt exp.s ct
  let cth := P.H_ct ct
  let k := P.H_ss randomness cth
  let dummyMatSeed := P.H_fb exp.z cth
  let inner := decrypt k
  let innerOk := inner.isOk
  let selectedMatSeed := ctSelect innerOk exp.matSeed dummyMatSeed
  let selectedDiv := ctSelect innerOk (inner.diversifierOr P.zeroDiv) P.zeroDiv
  let derived := XiphosDerivePublicKey P exp.s selectedMatSeed selectedDiv
  let b := P.H_fo randomness derived.pkh
  let rprime := b.pkeRand
  let cprime := P.pkeEncrypt rprime derived.pk randomness
  let eqBit := ctEq P ct cprime
  let accept := ctAnd innerOk eqBit
  let output :=
    match inner with
    | .ok _ value => if accept then some value else none
    | .err => none
  { randomness := randomness
    cth := cth
    provisionalKey := k
    dummyMatSeed := dummyMatSeed
    inner := inner
    selectedMatSeed := selectedMatSeed
    selectedDiv := selectedDiv
    derivedPk := derived
    reencCt := cprime
    accept := accept
    output := output }

/-- `XiphosDecap` (`docs/draft-str4d-xiphos.md`): decapsulates `ct` under `sk` with enclosing
decryption closure `decrypt`, returning `some value` if and only if `decrypt` succeeds with
diversifier `d` and FO re-encryption under `XiphosSkToPk P sk d` reproduces `ct`. -/
def XiphosDecap (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) : Option T :=
  (XiphosDecapTrace P sk ct decrypt).output

/-! ## Structural lemmas and acceptance characterization -/

/-- `XiphosPkeDecrypt` uses only the expanded secret vector `s` from `XiphosExpandSecretKey`. -/
theorem xiphosPkeDecrypt_eq (P : XiphosPrimitives) (sk : P.Sk) (ct : P.Ct) :
    XiphosPkeDecrypt P sk ct = P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct := rfl

/-- The hash in `XiphosDerivePublicKey` equals `H_pk` applied to its public key field. -/
theorem xiphosDerivePublicKey_pkh (P : XiphosPrimitives) (s : P.SecVec) (matSeed : P.Seed)
    (d : P.D) :
    (XiphosDerivePublicKey P s matSeed d).pkh =
      P.H_pk (XiphosDerivePublicKey P s matSeed d).pk := rfl

/-- The provisional key recorded in `XiphosDecapTrace` equals `XiphosProvisionalKey`. -/
theorem xiphosDecapTrace_provisionalKey (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) :
    (XiphosDecapTrace P sk ct decrypt).provisionalKey = XiphosProvisionalKey P sk ct := rfl

/-- When the closure succeeds with `ok d v`, the trace selects the real `matSeed` and `d`, and
its re-encrypted ciphertext equals `(XiphosEncap P randomness (XiphosSkToPk P sk d)).ct`. -/
theorem xiphosDecapTrace_reencCt_of_ok (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) (d : P.D) (v : T)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct) = .ok d v) :
    (XiphosDecapTrace P sk ct decrypt).reencCt =
      (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct := by
  have hprov : P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct) =
      XiphosProvisionalKey P sk ct := rfl
  simp [XiphosDecapTrace, hprov, h_dec, XiphosPkeDecrypt, XiphosEncap, XiphosSkToPk,
    XiphosDerivePublicKey, ctSelect, ClosureResult.isOk, ClosureResult.diversifierOr]

/-- **Exact acceptance characterization.** `XiphosDecap` returns `some v` if and only if the
closure returns `ok d v` on `XiphosProvisionalKey P sk ct` and `ct` matches the FO
re-encryption of `XiphosPkeDecrypt P sk ct` under `XiphosSkToPk P sk d`. -/
theorem xiphosDecap_eq_some_iff (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) (v : T) :
    XiphosDecap P sk ct decrypt = some v ↔
      ∃ d : P.D,
        decrypt (XiphosProvisionalKey P sk ct) = .ok d v ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct := by
  have hprov : P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct) =
      XiphosProvisionalKey P sk ct := rfl
  dsimp only [XiphosDecap, XiphosDecapTrace]
  rw [hprov]
  cases h : decrypt (XiphosProvisionalKey P sk ct) with
  | err =>
    simp
  | ok d val =>
    simp only [ClosureResult.isOk, ClosureResult.diversifierOr, ctSelect_true, ctAnd_eq_and,
      Bool.true_and]
    have hreenc :
        P.pkeEncrypt
          (P.H_fo (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct)
            (XiphosDerivePublicKey P (XiphosExpandSecretKey P sk).s
              (XiphosExpandSecretKey P sk).matSeed d).pkh).pkeRand
          (XiphosDerivePublicKey P (XiphosExpandSecretKey P sk).s
            (XiphosExpandSecretKey P sk).matSeed d).pk
          (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) =
        (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct := rfl
    rw [hreenc]
    constructor
    · intro hout
      split at hout
      · rename_i hct
        have hval : val = v := Option.some.inj hout
        subst hval
        exact ⟨d, rfl, (ctEq_eq_true_iff P _ _).mp hct⟩
      · cases hout
    · rintro ⟨d', hok, hct⟩
      cases hok
      have hbit : ctEq P ct (XiphosEncap P (XiphosPkeDecrypt P sk ct)
          (XiphosSkToPk P sk d)).ct = true := (ctEq_eq_true_iff P _ _).mpr hct
      rw [hbit]
      rfl

/-! ## Functional correctness -/

/-- **Functional correctness of Xiphos.** When Kopis PKE decryption recovers the encapsulated
message `m` from `enc.ct` (`h_pke`) and the enclosing closure succeeds with `ok d v` on the
honest provisional key `enc.sharedSecret` (`h_dec`), `XiphosDecap` returns `some v`. -/
theorem xiphosDecap_xiphosEncap_eq (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d : P.D) (m : P.Msg) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_pke : P.pkeDecrypt (XiphosExpandSecretKey P sk).s
      (XiphosEncap P m (XiphosSkToPk P sk d)).ct = m)
    (h_dec : decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v := by
  rw [xiphosDecap_eq_some_iff]
  have hpke' : XiphosPkeDecrypt P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct = m := h_pke
  have hprov : XiphosProvisionalKey P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct =
      (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret := by
    unfold XiphosProvisionalKey
    rw [hpke']
    rfl
  refine ⟨d, ?_, ?_⟩
  · rw [hprov]
    exact h_dec
  · rw [hpke']

/-! ## Re-encryption rejection soundness and fallback behavior -/

/-- **Rejection on closure failure.** Whenever the enclosing closure returns `err` on the
provisional key, `XiphosDecap` returns `none`, even if the fallback re-encryption collides with
`ct`. -/
theorem xiphosDecap_rejects_closure_err (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (decrypt : P.K → ClosureResult P.D T)
    (h_err : decrypt (XiphosProvisionalKey P sk ct) = .err) :
    XiphosDecap P sk ct decrypt = none := by
  cases h : XiphosDecap P sk ct decrypt with
  | none => rfl
  | some v =>
    rw [xiphosDecap_eq_some_iff] at h
    rcases h with ⟨d, hok, _⟩
    rw [h_err] at hok
    cases hok

/-- **Unconditional fallback execution on closure failure.** When `decrypt` returns `err`, the
trace selects `dummyMatSeed = H_fb(z, H_ct(ct))` and `zeroDiv`, derives the fallback public key
and ciphertext, and sets `accept = false` and `output = none` regardless of `ct = reencCt`. -/
theorem xiphosDecapTrace_fallback_on_err (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (decrypt : P.K → ClosureResult P.D T)
    (h_err : decrypt (XiphosProvisionalKey P sk ct) = .err) :
    let tr := XiphosDecapTrace P sk ct decrypt
    tr.selectedMatSeed = P.H_fb (XiphosExpandSecretKey P sk).z (P.H_ct ct) ∧
      tr.selectedDiv = P.zeroDiv ∧
      tr.accept = false ∧
      tr.output = none := by
  have hprov : P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct) =
      XiphosProvisionalKey P sk ct := rfl
  simp [XiphosDecapTrace, hprov, h_err, ClosureResult.isOk, ctSelect_false, ctAnd_eq_and]

/-- **Rejection on mismatched re-encryption (F-02 general).** Even when the closure succeeds with
`ok d v`, `XiphosDecap` rejects `ct` whenever FO re-encryption of `XiphosPkeDecrypt P sk ct`
under `XiphosSkToPk P sk d` does not reproduce `ct`. -/
theorem xiphosDecap_rejects_mismatched_ct (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (d : P.D) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct) = .ok d v)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct) :
    XiphosDecap P sk ct decrypt = none := by
  cases h : XiphosDecap P sk ct decrypt with
  | none => rfl
  | some v' =>
    rw [xiphosDecap_eq_some_iff] at h
    rcases h with ⟨d', hok, hct⟩
    rw [h_dec] at hok
    cases hok
    exact False.elim (h_ne hct)

/-- **Rejection of non-FO PKE randomness (F-02 case a).** A ciphertext encrypted with arbitrary
PKE randomness `rBad` rather than the FO-derived randomness is rejected whenever it differs
from the honest FO ciphertext for `(m, pk_d)`, even if PKE decryption recovers `m` and the
closure accepts the resulting provisional key. -/
theorem xiphosDecap_rejects_non_fo_rand (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d : P.D) (m : P.Msg) (rBad : P.PkeRand) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_pke : XiphosPkeDecrypt P sk (P.pkeEncrypt rBad (XiphosSkToPk P sk d) m) = m)
    (h_dec : decrypt (XiphosProvisionalKey P sk (P.pkeEncrypt rBad (XiphosSkToPk P sk d) m)) =
      .ok d v)
    (h_ne : P.pkeEncrypt rBad (XiphosSkToPk P sk d) m ≠
      (XiphosEncap P m (XiphosSkToPk P sk d)).ct) :
    XiphosDecap P sk (P.pkeEncrypt rBad (XiphosSkToPk P sk d) m) decrypt = none := by
  apply xiphosDecap_rejects_mismatched_ct P sk _ d v decrypt h_dec
  rw [h_pke]
  exact h_ne

/-- **Rejection of a message-preserving ciphertext modification (F-02 case b).** Modifying an
honest ciphertext `ct` to any `ct' ≠ ct` that still PKE-decrypts to the same message `m` is
unconditionally rejected by `XiphosDecap`, even if the enclosing closure accepts `ct'`. -/
theorem xiphosDecap_rejects_modified_ct (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d : P.D) (m : P.Msg) (ct' : P.Ct) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_mod : ct' ≠ (XiphosEncap P m (XiphosSkToPk P sk d)).ct)
    (h_pke : XiphosPkeDecrypt P sk ct' = m)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct') = .ok d v) :
    XiphosDecap P sk ct' decrypt = none := by
  apply xiphosDecap_rejects_mismatched_ct P sk ct' d v decrypt h_dec
  rw [h_pke]
  exact h_mod

/-- **Rejection on wrong diversifier (F-02 case c and F-04).** An honest encapsulation to
diversifier `d₁` paired with an enclosing ciphertext whose closure recovers a different
diversifier `d₂` is rejected whenever the FO re-encryption under `d₂` differs from the
ciphertext encapsulated under `d₁`. -/
theorem xiphosDecap_rejects_wrong_div (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d₁ d₂ : P.D) (m : P.Msg) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_pke : XiphosPkeDecrypt P sk (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct = m)
    (h_dec : decrypt (XiphosProvisionalKey P sk (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct) =
      .ok d₂ v)
    (h_ct_ne : (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct ≠
      (XiphosEncap P m (XiphosSkToPk P sk d₂)).ct) :
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct decrypt = none := by
  apply xiphosDecap_rejects_mismatched_ct P sk _ d₂ v decrypt h_dec
  rw [h_pke]
  exact h_ct_ne

end Xiphos.Spec
