module

public import Xiphos.Params

@[expose] public section

/-!
# Xiphos specification: diversified Kopis KEM

Formalizes `docs/draft-str4d-xiphos.md` over abstract `XiphosPrimitives` (and byte-indexed
`ParamPrimitives`): secret-key expansion, diversified public-key derivation, encapsulation,
closure-based decapsulation with unconditional fallback and Fujisaki–Okamoto (FO) re-encryption,
functional correctness, exact acceptance characterization, and F-02/F-04 rejection soundness.
-/

namespace Xiphos.Spec

/-- Non-short-circuiting Boolean conjunction mirroring the draft's `&` operator. -/
def ctAnd (a b : Bool) : Bool := match a, b with
  | true, true => true | true, false => false | false, true => false | false, false => false
/-- `ctAnd` agrees pointwise with Boolean `&&`. -/
theorem ctAnd_eq_and (a b : Bool) : ctAnd a b = (a && b) := by cases a <;> cases b <;> rfl
/-- Constant-time-style selection over two already-evaluated branches. -/
def ctSelect {α : Type} (cond : Bool) (whenTrue whenFalse : α) : α :=
  match cond with | true => whenTrue | false => whenFalse
/-- `ctSelect true` returns the first branch. -/
theorem ctSelect_true {α : Type} (whenTrue whenFalse : α) :
    ctSelect true whenTrue whenFalse = whenTrue := rfl
/-- `ctSelect false` returns the second branch. -/
theorem ctSelect_false {α : Type} (whenTrue whenFalse : α) :
    ctSelect false whenTrue whenFalse = whenFalse := rfl

/-- Expanded Xiphos secret key `(s, z, mat_seed)` from `XiphosExpandSecretKey`. -/
structure ExpandedSk (SecVec Seed : Type) where
  /-- Secret polynomial vector `s` shared across diversifiers. -/
  s : SecVec
  /-- Implicit-rejection fallback seed `z`. -/
  z : Seed
  /-- Secret base matrix seed `mat_seed` (must stay hidden for unlinkability). -/
  matSeed : Seed

/-- Diversified public key `(pk_d, pkh_d)` returned by `XiphosDerivePublicKey`. -/
structure DerivedPk (Pk PkHash : Type) where
  /-- Serialized diversified public key `pk_d`. -/
  pk : Pk
  /-- Public-key hash `pkh_d = H_pk(pk_d)`. -/
  pkh : PkHash

/-- Split 64-byte output of `H_fo(randomness, pkh_d)`: discarded head and PKE randomness `r`. -/
structure FoOutput (FoHead PkeRand : Type) where
  /-- Bytes `b[0..32]` discarded by Xiphos. -/
  kopisSharedSecret : FoHead
  /-- Bytes `b[32..64]` used as PKE encryption randomness `r`. -/
  pkeRand : PkeRand

/-- Encapsulation output `(k, ct)` returned by `XiphosEncap`. -/
structure EncapResult (K Ct : Type) where
  /-- Provisional shared secret `k = H_ss(randomness, H_ct(ct))`. -/
  sharedSecret : K
  /-- PKE ciphertext `ct = PkeEncrypt(r, pk_d, randomness)`. -/
  ct : Ct

/-- Outcome returned by the enclosing decryption closure in `XiphosDecap`. -/
inductive ClosureResult (D T : Type) where
  /-- Enclosing decryption succeeded with diversifier `d` and candidate `value`. -/
  | ok (d : D) (value : T)
  /-- Enclosing decryption failed with a single undifferentiated error. -/
  | err
  deriving DecidableEq, Repr

namespace ClosureResult

/-- Success flag (`true` for `ok`, `false` for `err`). -/
def isOk {D T : Type} : ClosureResult D T → Bool
  | .ok _ _ => true
  | .err => false

/-- Extracts the diversifier from `ok d _`, or returns `fallback` on `err`. -/
def diversifierOr {D T : Type} (fallback : D) : ClosureResult D T → D
  | .ok d _ => d
  | .err => fallback

/-- Converts `Option (D × T)` into `ClosureResult D T`. -/
def ofOption {D T : Type} : Option (D × T) → ClosureResult D T
  | some (d, value) => .ok d value
  | none => .err

/-- Converts `ClosureResult D T` into `Option (D × T)`. -/
def toOption {D T : Type} : ClosureResult D T → Option (D × T)
  | .ok d value => some (d, value)
  | .err => none

/-- `toOption ∘ ofOption = id`. -/
theorem toOption_ofOption {D T : Type} (x : Option (D × T)) :
    (ofOption x).toOption = x := by cases x <;> rfl

/-- `ofOption ∘ toOption = id`. -/
theorem ofOption_toOption {D T : Type} (x : ClosureResult D T) :
    ofOption x.toOption = x := by cases x <;> rfl

end ClosureResult

/-- Abstract primitive bundle for Xiphos (`docs/draft-str4d-xiphos.md`); all fields explicit. -/
structure XiphosPrimitives where
  /-- Secret-key seed type. -/ Sk : Type
  /-- Expanded secret vector type. -/ SecVec : Type
  /-- 32-byte seed type (`mat_seed`, `z`, `rho_d`, `dummy_mat_seed`). -/ Seed : Type
  /-- Diversifier type. -/ D : Type
  /-- Serialized public-key type. -/ Pk : Type
  /-- Public-key hash type. -/ PkHash : Type
  /-- Encapsulation randomness / plaintext message type. -/ Msg : Type
  /-- Serialized ciphertext type. -/ Ct : Type
  /-- Ciphertext hash type. -/ CtHash : Type
  /-- Provisional shared-secret type. -/ K : Type
  /-- Discarded first 32 bytes of `DOMSEP_FO`. -/ FoHead : Type
  /-- PKE encryption randomness (last 32 bytes of `DOMSEP_FO`). -/ PkeRand : Type
  /-- Decidable equality on ciphertexts for FO re-encryption checks. -/ decEqCt : DecidableEq Ct
  /-- All-zero fallback diversifier used when the closure fails. -/ zeroDiv : D
  /-- Secret-key expansion (`DOMSEP_KGEXPAND`, `GenSecret`). -/
  expandSk : Sk → ExpandedSk SecVec Seed
  /-- Diversified matrix-seed hash (`DOMSEP_DIVERSIFY`). -/ H_div : Seed → D → Seed
  /-- Public-key hash (`DOMSEP_PKHASH`). -/ H_pk : Pk → PkHash
  /-- FO hash (`DOMSEP_FO`). -/ H_fo : Msg → PkHash → FoOutput FoHead PkeRand
  /-- Ciphertext hash (`DOMSEP_CTHASH`). -/ H_ct : Ct → CtHash
  /-- Provisional shared-secret hash (`DOMSEP_SHAREDSECRET`). -/ H_ss : Msg → CtHash → K
  /-- Fallback matrix-seed hash (`DOMSEP_FALLBACK`). -/ H_fb : Seed → CtHash → Seed
  /-- Public-key reconstruction from `(s, rho)`. -/ derivePkFromRho : SecVec → Seed → Pk
  /-- Kopis PKE encryption. -/ pkeEncrypt : PkeRand → Pk → Msg → Ct
  /-- Kopis PKE decryption. -/ pkeDecrypt : SecVec → Ct → Msg

/-- Fixed-length byte array of length `len`, mirroring Rust `[u8; len]`. -/
abbrev Bytes (len : Nat) : Type := Vector UInt8 len

/-- All-zero byte array `[0u8; len]`. -/
def zeroBytes (len : Nat) : Bytes len := Vector.replicate len 0

/-- Decidable ciphertext equality test using `P.decEqCt`. -/
def ctEq (P : XiphosPrimitives) (a b : P.Ct) : Bool := @decide (a = b) (P.decEqCt a b)

/-- `ctEq P a b = true` if and only if `a = b`. -/
theorem ctEq_eq_true_iff (P : XiphosPrimitives) (a b : P.Ct) :
    ctEq P a b = true ↔ a = b := @decide_eq_true_iff (a = b) (P.decEqCt a b)

/-- Reflexivity of `ctEq`. -/
theorem ctEq_self (P : XiphosPrimitives) (a : P.Ct) : ctEq P a a = true :=
  (ctEq_eq_true_iff P a a).mpr rfl

/-- Parameter-indexed Xiphos primitives with byte lengths pinned by `params : XiphosParams`. -/
structure ParamPrimitives (params : XiphosParams) where
  /-- Expanded secret vector type. -/ SecVec : Type
  /-- Secret-key expansion (`DOMSEP_KGEXPAND`, `GenSecret`). -/
  expandSk : Bytes params.skSize → ExpandedSk SecVec (Bytes 32)
  /-- Diversified matrix-seed hash (`DOMSEP_DIVERSIFY`). -/ H_div : Bytes 32 → Bytes params.divLen → Bytes 32
  /-- Public-key hash (`DOMSEP_PKHASH`). -/ H_pk : Bytes params.pkSize → Bytes 32
  /-- FO hash (`DOMSEP_FO`). -/ H_fo : Bytes 32 → Bytes 32 → FoOutput (Bytes 32) (Bytes 32)
  /-- Ciphertext hash (`DOMSEP_CTHASH`). -/ H_ct : Bytes params.ctSize → Bytes 32
  /-- Provisional shared-secret hash (`DOMSEP_SHAREDSECRET`). -/ H_ss : Bytes 32 → Bytes 32 → Bytes 32
  /-- Fallback matrix-seed hash (`DOMSEP_FALLBACK`). -/ H_fb : Bytes 32 → Bytes 32 → Bytes 32
  /-- Public-key reconstruction from `(s, rho)`. -/ derivePkFromRho : SecVec → Bytes 32 → Bytes params.pkSize
  /-- Kopis PKE encryption. -/ pkeEncrypt : Bytes 32 → Bytes params.pkSize → Bytes 32 → Bytes params.ctSize
  /-- Kopis PKE decryption. -/ pkeDecrypt : SecVec → Bytes params.ctSize → Bytes 32

/-- Converts `ParamPrimitives params` into `XiphosPrimitives` with all-zero `zeroDiv`. -/
def ParamPrimitives.toPrimitives {params : XiphosParams}
    (PP : ParamPrimitives params) : XiphosPrimitives :=
  { Sk := Bytes params.skSize, SecVec := PP.SecVec, Seed := Bytes 32
    D := Bytes params.divLen, Pk := Bytes params.pkSize, PkHash := Bytes 32
    Msg := Bytes 32, Ct := Bytes params.ctSize, CtHash := Bytes 32
    K := Bytes 32, FoHead := Bytes 32, PkeRand := Bytes 32
    decEqCt := inferInstance, zeroDiv := zeroBytes params.divLen
    expandSk := PP.expandSk, H_div := PP.H_div, H_pk := PP.H_pk, H_fo := PP.H_fo
    H_ct := PP.H_ct, H_ss := PP.H_ss, H_fb := PP.H_fb
    derivePkFromRho := PP.derivePkFromRho, pkeEncrypt := PP.pkeEncrypt, pkeDecrypt := PP.pkeDecrypt }

/-! ## Core Xiphos algorithms -/

/-- `XiphosExpandSecretKey`: expands `sk` into `(s, z, matSeed)`. -/
def XiphosExpandSecretKey (P : XiphosPrimitives) (sk : P.Sk) : ExpandedSk P.SecVec P.Seed :=
  P.expandSk sk

/-- `XiphosDerivePublicKey`: derives `rho_d = H_div(matSeed, d)`, `pk_d`, and `pkh_d = H_pk(pk_d)`. -/
def XiphosDerivePublicKey (P : XiphosPrimitives) (s : P.SecVec) (matSeed : P.Seed) (d : P.D) :
    DerivedPk P.Pk P.PkHash :=
  let pkD := P.derivePkFromRho s (P.H_div matSeed d)
  { pk := pkD, pkh := P.H_pk pkD }

/-- `XiphosSkToPk`: derives the diversified public key `pk_d` for `(sk, d)`. -/
def XiphosSkToPk (P : XiphosPrimitives) (sk : P.Sk) (d : P.D) : P.Pk :=
  let exp := XiphosExpandSecretKey P sk
  (XiphosDerivePublicKey P exp.s exp.matSeed d).pk

/-- `XiphosEncap`: encapsulates `randomness` to `pkD` with ciphertext-bound shared secret `k`. -/
def XiphosEncap (P : XiphosPrimitives) (randomness : P.Msg) (pkD : P.Pk) :
    EncapResult P.K P.Ct :=
  let r := (P.H_fo randomness (P.H_pk pkD)).pkeRand
  let ct := P.pkeEncrypt r pkD randomness
  { sharedSecret := P.H_ss randomness (P.H_ct ct), ct := ct }

/-- `XiphosPkeDecrypt`: expands `sk` and runs Kopis PKE decryption on `ct`. -/
def XiphosPkeDecrypt (P : XiphosPrimitives) (sk : P.Sk) (ct : P.Ct) : P.Msg :=
  P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct

/-- Unchecked provisional shared secret passed to the enclosing closure in `XiphosDecap`. -/
def XiphosProvisionalKey (P : XiphosPrimitives) (sk : P.Sk) (ct : P.Ct) : P.K :=
  P.H_ss (XiphosPkeDecrypt P sk ct) (P.H_ct ct)

/-- Full execution record of `XiphosDecap`, exposing the unconditional fallback and re-encryption. -/
structure DecapTrace (P : XiphosPrimitives) (T : Type) where
  /-- Recovered PKE message `randomness`. -/ randomness : P.Msg
  /-- Ciphertext hash `cth = H_ct(ct)`. -/ cth : P.CtHash
  /-- Provisional shared secret handed to the closure. -/ provisionalKey : P.K
  /-- Unconditionally computed fallback seed `H_fb(z, cth)`. -/ dummyMatSeed : P.Seed
  /-- Raw outcome returned by the enclosing closure. -/ inner : ClosureResult P.D T
  /-- Matrix seed selected for key reconstruction. -/ selectedMatSeed : P.Seed
  /-- Diversifier selected for key reconstruction. -/ selectedDiv : P.D
  /-- Reconstructed public key and hash `(pk_d, pkh_d)`. -/ derivedPk : DerivedPk P.Pk P.PkHash
  /-- Re-encrypted candidate ciphertext `cprime`. -/ reencCt : P.Ct
  /-- Combined acceptance bit `ctAnd inner.isOk (ct = reencCt)`. -/ accept : Bool
  /-- Final released output (`some value` iff `accept = true`). -/ output : Option T

/-- Executes `XiphosDecap` and returns its full `DecapTrace` with unconditional fallback. -/
def XiphosDecapTrace (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) : DecapTrace P T :=
  let exp := XiphosExpandSecretKey P sk
  let randomness := P.pkeDecrypt exp.s ct
  let cth := P.H_ct ct
  let k := P.H_ss randomness cth
  let dummyMatSeed := P.H_fb exp.z cth
  let inner := decrypt k
  let selectedMatSeed := ctSelect inner.isOk exp.matSeed dummyMatSeed
  let selectedDiv := ctSelect inner.isOk (inner.diversifierOr P.zeroDiv) P.zeroDiv
  let derived := XiphosDerivePublicKey P exp.s selectedMatSeed selectedDiv
  let cprime := P.pkeEncrypt (P.H_fo randomness derived.pkh).pkeRand derived.pk randomness
  let accept := ctAnd inner.isOk (ctEq P ct cprime)
  let output := match inner with | .ok _ value => if accept then some value else none | .err => none
  { randomness, cth, provisionalKey := k, dummyMatSeed, inner, selectedMatSeed, selectedDiv,
    derivedPk := derived, reencCt := cprime, accept, output }

/-- `XiphosDecap`: returns `some value` iff `decrypt` returns `ok d value` and FO re-encryption
under `XiphosSkToPk P sk d` reproduces `ct`. -/
def XiphosDecap (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) : Option T :=
  (XiphosDecapTrace P sk ct decrypt).output

/-! ## Acceptance characterization, correctness, and rejection soundness -/

/-- `XiphosPkeDecrypt` depends only on the expanded secret vector `s`. -/
theorem xiphosPkeDecrypt_eq (P : XiphosPrimitives) (sk : P.Sk) (ct : P.Ct) :
    XiphosPkeDecrypt P sk ct = P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct := rfl

/-- `pkh` in `XiphosDerivePublicKey` equals `H_pk` applied to `pk`. -/
theorem xiphosDerivePublicKey_pkh (P : XiphosPrimitives) (s : P.SecVec) (matSeed : P.Seed)
    (d : P.D) :
    (XiphosDerivePublicKey P s matSeed d).pkh =
      P.H_pk (XiphosDerivePublicKey P s matSeed d).pk := rfl

/-- `DecapTrace.provisionalKey` equals `XiphosProvisionalKey`. -/
theorem xiphosDecapTrace_provisionalKey (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) :
    (XiphosDecapTrace P sk ct decrypt).provisionalKey = XiphosProvisionalKey P sk ct := rfl

/-- On closure success `ok d v`, `reencCt` equals the FO re-encryption under `XiphosSkToPk P sk d`. -/
theorem xiphosDecapTrace_reencCt_of_ok (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) (d : P.D) (v : T)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct) = .ok d v) :
    (XiphosDecapTrace P sk ct decrypt).reencCt =
      (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct := by
  simp [XiphosDecapTrace, show P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct) =
      XiphosProvisionalKey P sk ct from rfl, h_dec, XiphosPkeDecrypt, XiphosEncap, XiphosSkToPk,
    XiphosDerivePublicKey, ctSelect, ClosureResult.isOk, ClosureResult.diversifierOr]

/-- **Exact acceptance characterization.** `XiphosDecap` returns `some v` iff the closure returns
`ok d v` on `XiphosProvisionalKey P sk ct` and `ct` matches FO re-encryption under `d`. -/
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
  | err => simp
  | ok d val =>
    simp only [ClosureResult.isOk, ClosureResult.diversifierOr, ctSelect_true, ctAnd_eq_and,
      Bool.true_and, ClosureResult.ok.injEq]
    change (if ctEq P ct (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct
        then some val else none) = some v ↔ _
    constructor
    · intro hout; split at hout
      · exact ⟨d, ⟨rfl, Option.some.inj hout⟩, (ctEq_eq_true_iff P _ _).mp ‹_›⟩
      · cases hout
    · rintro ⟨d', ⟨rfl, rfl⟩, hct⟩; rw [(ctEq_eq_true_iff P _ _).mpr hct]; rfl

/-- **Functional correctness.** When PKE decryption recovers `m` and the closure returns `ok d v`
on the honest provisional key, `XiphosDecap` returns `some v`. -/
theorem xiphosDecap_xiphosEncap_eq (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d : P.D) (m : P.Msg) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_pke : P.pkeDecrypt (XiphosExpandSecretKey P sk).s
      (XiphosEncap P m (XiphosSkToPk P sk d)).ct = m)
    (h_dec : decrypt (XiphosEncap P m (XiphosSkToPk P sk d)).sharedSecret = .ok d v) :
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct decrypt = some v := by
  rw [xiphosDecap_eq_some_iff]
  have hpke' : XiphosPkeDecrypt P sk (XiphosEncap P m (XiphosSkToPk P sk d)).ct = m := h_pke
  exact ⟨d, by unfold XiphosProvisionalKey; rwa [hpke'], by rw [hpke']⟩

/-- **Rejection on closure failure.** A failing closure yields `none` even on fallback collision. -/
theorem xiphosDecap_rejects_closure_err (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (decrypt : P.K → ClosureResult P.D T)
    (h_err : decrypt (XiphosProvisionalKey P sk ct) = .err) :
    XiphosDecap P sk ct decrypt = none := by
  cases h : XiphosDecap P sk ct decrypt with
  | none => rfl
  | some v => rcases (xiphosDecap_eq_some_iff P sk ct decrypt v).mp h with ⟨_, hok, _⟩; simp [h_err] at hok

/-- **Unconditional fallback on closure failure.** Selects `H_fb(z, H_ct(ct))` and `zeroDiv`,
and sets `accept = false` and `output = none`. -/
theorem xiphosDecapTrace_fallback_on_err (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (decrypt : P.K → ClosureResult P.D T)
    (h_err : decrypt (XiphosProvisionalKey P sk ct) = .err) :
    let tr := XiphosDecapTrace P sk ct decrypt
    tr.selectedMatSeed = P.H_fb (XiphosExpandSecretKey P sk).z (P.H_ct ct) ∧
      tr.selectedDiv = P.zeroDiv ∧ tr.accept = false ∧ tr.output = none := by
  simp [XiphosDecapTrace, show P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct) =
      XiphosProvisionalKey P sk ct from rfl, h_err, ClosureResult.isOk, ctSelect_false, ctAnd_eq_and]

/-- **Rejection on mismatched re-encryption (F-02 general).** -/
theorem xiphosDecap_rejects_mismatched_ct (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (d : P.D) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct) = .ok d v)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct) :
    XiphosDecap P sk ct decrypt = none := by
  cases h : XiphosDecap P sk ct decrypt with
  | none => rfl
  | some v' =>
    rcases (xiphosDecap_eq_some_iff P sk ct decrypt v').mp h with ⟨d', hok, hct⟩
    rw [h_dec] at hok; cases hok; exact absurd hct h_ne

/-- **Rejection of non-FO PKE randomness (F-02 case a).** -/
theorem xiphosDecap_rejects_non_fo_rand (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d : P.D) (m : P.Msg) (rBad : P.PkeRand) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_pke : XiphosPkeDecrypt P sk (P.pkeEncrypt rBad (XiphosSkToPk P sk d) m) = m)
    (h_dec : decrypt (XiphosProvisionalKey P sk (P.pkeEncrypt rBad (XiphosSkToPk P sk d) m)) =
      .ok d v)
    (h_ne : P.pkeEncrypt rBad (XiphosSkToPk P sk d) m ≠
      (XiphosEncap P m (XiphosSkToPk P sk d)).ct) :
    XiphosDecap P sk (P.pkeEncrypt rBad (XiphosSkToPk P sk d) m) decrypt = none :=
  xiphosDecap_rejects_mismatched_ct P sk _ d v decrypt h_dec (by rwa [h_pke])

/-- **Rejection of message-preserving ciphertext modification (F-02 case b).** -/
theorem xiphosDecap_rejects_modified_ct (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d : P.D) (m : P.Msg) (ct' : P.Ct) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_mod : ct' ≠ (XiphosEncap P m (XiphosSkToPk P sk d)).ct)
    (h_pke : XiphosPkeDecrypt P sk ct' = m)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct') = .ok d v) :
    XiphosDecap P sk ct' decrypt = none :=
  xiphosDecap_rejects_mismatched_ct P sk ct' d v decrypt h_dec (by rwa [h_pke])

/-- **Rejection on wrong diversifier (F-02 case c and F-04).** -/
theorem xiphosDecap_rejects_wrong_div (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (d₁ d₂ : P.D) (m : P.Msg) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_pke : XiphosPkeDecrypt P sk (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct = m)
    (h_dec : decrypt (XiphosProvisionalKey P sk (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct) =
      .ok d₂ v)
    (h_ct_ne : (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct ≠
      (XiphosEncap P m (XiphosSkToPk P sk d₂)).ct) :
    XiphosDecap P sk (XiphosEncap P m (XiphosSkToPk P sk d₁)).ct decrypt = none :=
  xiphosDecap_rejects_mismatched_ct P sk _ d₂ v decrypt h_dec (by rwa [h_pke])

end Xiphos.Spec
