module

public import Xiphos.Params
public import Xiphos.Spec
public import Xiphos.U12

@[expose] public section

/-!
# Prototype test-vector constants and F-02 / F-04 / U-12 rejection scenarios

This module pins the structural constants and vector-suite census from the reference prototype
(`ref/xiphos-zcash-prototype/vectors/xiphos768.json` and `vectors/hybrid-orchard.json`, pinned to
`zcash/zips` PR #1499 commit `b31d2534e9d2c3deb490affe4e124398962ae8bf`) and formally models
Berik's rejection scenarios from `ref/xiphos-zcash-prototype/FINDINGS.md` (F-02, F-04, and U-12).

## What is here

* **Parameter and wire-format constants**: byte sizes for Xiphos-768 (`32 / 992 / 1088`),
  Xiphos-1024 (`32 / 1312 / 1472`), 11-byte diversifiers, Xiphos domain separators
  (`0x51`–`0x54`), hybrid Orchard/Ironwood receiver (`1035`), IVK (`96`), note ciphertext (`580`),
  outgoing ciphertext (`80`), and compact action (`148` vs `1236`), plus vector-file census
  counts (`6 / 4 / 16` in `xiphos768.json`; `4 / 5 / 3 / 10` in `hybrid-orchard.json`).
* **Abstract F-02, F-04, and U-12 scenario theorems**: over any `XiphosPrimitives` and
  `NoteLayer`, `BrokenClosureOnlyDecap` (which accepts whenever the enclosing closure succeeds,
  skipping FO re-encryption) accepts on every `reject-after-closure-success` scenario, whereas
  honest `XiphosDecap` returns `none` and U-12 `DeferredOrderDecap` terminates at `botStage1`
  without reaching Stage 2 `checkNote`.
* **Concrete non-vacuous fixture model**: a computable `fixturePrimitives` / `fixtureNoteLayer`
  instantiation exercising all six `decap-after-success-0`..`decap-after-success-5` scenarios,
  the honest `decap-accept-0` and `decap-closure-fails-0` controls, the F-04 mismatched-receiver
  scenario `note-after-decrypt-0`, and the U-12 `botStage2` scenario.

## Scope and boundaries

This module models the algebraic structure of the prototype's test scenarios rather than executing
TurboSHAKE256 or Kopis polynomial packing in Lean; concrete byte-level test vectors are verified
by the Rust test suite (`crates/xiphos-vectors/tests/vectors.rs`,
`crates/xiphos-zcash/tests/deferred.rs`).
-/

namespace Xiphos.Fixtures

open Xiphos.Spec
open Xiphos.U12

/-! ## Parameter, wire-format, and vector-file census constants -/

/-- Xiphos-768 secret-key byte length (`SK_SIZE = 32`), matching `xiphos768Params`. -/
def xiphos768SkSize : Nat := 32

/-- Xiphos-768 public-key byte length (`PK_SIZE = 992`), matching `xiphos768Params`. -/
def xiphos768PkSize : Nat := 992

/-- Xiphos-768 ciphertext byte length (`CT_SIZE = 1088`), matching `xiphos768Params`. -/
def xiphos768CtSize : Nat := 1088

/-- Zcash diversifier byte length (`DIVERSIFIER_SIZE = 11`, `vectors/xiphos768.json`). -/
def zcashDiversifierSize : Nat := 11

/-- Classical Orchard/Sapling raw payment address length in bytes (`d || pk_d = 11 + 32`). -/
def classicalPaymentAddressSize : Nat := 43

/-- Hybrid receiver encoding length (`1035 = 43 + 992`, `docs/draft-str4d-full-pq-privacy.md`). -/
def hybridReceiverSize : Nat := 1035

/-- Classical ZIP 316 IVK encoding length in bytes (`64`). -/
def classicalIvkSize : Nat := 64

/-- Hybrid IVK encoding length (`96 = 64 + 32`, `docs/draft-str4d-full-pq-privacy.md`). -/
def hybridIvkSize : Nat := 96

/-- Encrypted note ciphertext length (`ENC_CIPHERTEXT_SIZE = 580`, `hybrid_notes.rs`). -/
def encCiphertextSize : Nat := 580

/-- Outgoing ciphertext length (`OUT_CIPHERTEXT_SIZE = 80`, `hybrid_notes.rs`). -/
def outCiphertextSize : Nat := 80

/-- Conventional Orchard/Ironwood compact action size in bytes (`148`, F-09). -/
def compactConventionalSize : Nat := 148

/-- Hybrid V7 compact action size in bytes (`1236 = 148 + 1088`, F-09). -/
def compactHybridSize : Nat := 1236

/-- Orchard protocol identifier byte used in `ivk^X` derivation (`0x02`, `hybrid-orchard.json`). -/
def orchardProtocolId : UInt8 := 0x02

/-- Ironwood recoverable note plaintext lead byte (`0x03`, ZIP 2005, `hybrid-orchard.json`). -/
def ironwoodLeadByte : UInt8 := 0x03

/-- Experimental ZIP 316 typecode for a hybrid Sapling receiver (`0xFFFA`). -/
def hybridSaplingReceiverTypecode : UInt16 := 0xFFFA

/-- Experimental ZIP 316 typecode for a hybrid Orchard receiver (`0xFFFB`). -/
def hybridOrchardReceiverTypecode : UInt16 := 0xFFFB

/-- Experimental ZIP 316 typecode for a hybrid Sapling IVK (`0xFFFC`). -/
def hybridSaplingIvkTypecode : UInt16 := 0xFFFC

/-- Experimental ZIP 316 typecode for a hybrid Orchard IVK (`0xFFFD`). -/
def hybridOrchardIvkTypecode : UInt16 := 0xFFFD

/-- Number of `keygen` vectors in `vectors/xiphos768.json` (`keygen-0`..`keygen-5`). -/
def xiphos768KeygenVectorCount : Nat := 6

/-- Number of `encap` vectors in `vectors/xiphos768.json` (`encap-0`..`encap-3`). -/
def xiphos768EncapVectorCount : Nat := 4

/-- Number of `accept` decapsulation vectors in `vectors/xiphos768.json`. -/
def xiphos768DecapAcceptCount : Nat := 4

/-- Number of `reject-closure-fails` decapsulation vectors in `vectors/xiphos768.json`. -/
def xiphos768DecapClosureFailsCount : Nat := 6

/-- Number of `reject-after-closure-success` decapsulation vectors in `vectors/xiphos768.json`. -/
def xiphos768DecapAfterSuccessCount : Nat := 6

/-- Total number of `decap` vectors in `vectors/xiphos768.json` (`4 + 6 + 6 = 16`). -/
def xiphos768DecapTotalCount : Nat := 16

/-- Number of `ivk_x` vectors in `vectors/hybrid-orchard.json`. -/
def hybridOrchardIvkCount : Nat := 4

/-- Number of `receiver` vectors in `vectors/hybrid-orchard.json`. -/
def hybridOrchardReceiverCount : Nat := 5

/-- Number of `kdf` vectors in `vectors/hybrid-orchard.json`. -/
def hybridOrchardKdfCount : Nat := 3

/-- Number of `accept` note vectors in `vectors/hybrid-orchard.json`. -/
def hybridOrchardNoteAcceptCount : Nat := 4

/-- Number of `reject` note vectors in `vectors/hybrid-orchard.json`. -/
def hybridOrchardNoteRejectCount : Nat := 5

/-- Number of `reject-after-note-decrypts` note vectors in `vectors/hybrid-orchard.json` (F-04). -/
def hybridOrchardNoteAfterDecryptCount : Nat := 1

/-- Total number of `note` vectors in `vectors/hybrid-orchard.json` (`4 + 5 + 1 = 10`). -/
def hybridOrchardNoteTotalCount : Nat := 10

/-- Bridge equations tying the pinned Xiphos-768 sizes and diversifier length to
`Xiphos.xiphos768Params`. -/
theorem xiphos768_vector_sizes_match_params :
    xiphos768Params.skSize = xiphos768SkSize ∧
      xiphos768Params.pkSize = xiphos768PkSize ∧
      xiphos768Params.ctSize = xiphos768CtSize ∧
      xiphos768Params.divLen = zcashDiversifierSize :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Bridge equations confirming the four Xiphos TurboSHAKE domain separators (`0x51`–`0x54`) match
`docs/draft-str4d-xiphos.md`. -/
theorem xiphos_domseps_match_spec :
    DOMSEP_DIVERSIFY = 0x51 ∧
      DOMSEP_CTHASH = 0x52 ∧
      DOMSEP_SHAREDSECRET = 0x53 ∧
      DOMSEP_FALLBACK = 0x54 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Structural size identities for hybrid Orchard/Ironwood receivers, IVKs, and compact actions
(`FINDINGS.md`, F-08 and F-09; `crates/xiphos-zcash/tests/hybrid_notes.rs`). -/
theorem hybrid_orchard_size_identities :
    classicalPaymentAddressSize + xiphos768Params.pkSize = hybridReceiverSize ∧
      classicalIvkSize + xiphos768Params.skSize = hybridIvkSize ∧
      compactConventionalSize + xiphos768Params.ctSize = compactHybridSize :=
  ⟨rfl, rfl, rfl⟩

/-- Vector census partition identities matching `header_and_census` in
`crates/xiphos-vectors/tests/vectors.rs` and `vectors/hybrid-orchard.json`. -/
theorem vector_census_totals :
    xiphos768DecapAcceptCount + xiphos768DecapClosureFailsCount +
        xiphos768DecapAfterSuccessCount = xiphos768DecapTotalCount ∧
      hybridOrchardNoteAcceptCount + hybridOrchardNoteRejectCount +
        hybridOrchardNoteAfterDecryptCount = hybridOrchardNoteTotalCount :=
  ⟨rfl, rfl⟩

/-! ## Broken closure-only decapsulation model (F-02 contrast) -/

/-- Broken decapsulation that accepts as soon as the enclosing closure succeeds, skipping Xiphos's
Fujisaki–Okamoto re-encryption check. Mirrors the naive control in
`accepting_on_closure_success_fails_exactly_the_after_success_vectors`
(`crates/xiphos-vectors/tests/vectors.rs`). -/
def BrokenClosureOnlyDecap (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) : Option T :=
  match decrypt (XiphosProvisionalKey P sk ct) with
  | .ok _ value => some value
  | .err => none

/-- Broken note-layer decapsulation that accepts whenever AEAD decryption and `checkNote` succeed
without checking Xiphos FO re-encryption. -/
def BrokenClosureOnlyNoteDecap (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : Option L.Note :=
  BrokenClosureOnlyDecap P sk ct (draftedClosure P L cEnc)

/-- **F-02 universal contrast theorem.** Whenever the enclosing closure returns `ok d v` on the
provisional key (`h_dec`) yet `ct` fails FO re-encryption under `XiphosSkToPk P sk d` (`h_ne`),
the broken closure-only decapper accepts `some v` while honest `XiphosDecap` returns `none`. -/
theorem f02_broken_accepts_honest_rejects (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (d : P.D) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct) = .ok d v)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct) :
    BrokenClosureOnlyDecap P sk ct decrypt = some v ∧
      XiphosDecap P sk ct decrypt = none := by
  refine ⟨?_, xiphosDecap_rejects_mismatched_ct P sk ct d v decrypt h_dec h_ne⟩
  unfold BrokenClosureOnlyDecap
  rw [h_dec]

/-- **F-02 / F-04 universal contrast on the note layer and U-12.** When AEAD decryption recovers
`pt`, `checkNote pt = some n`, and `ct` fails FO re-encryption under `L.extractDiv pt`, a broken
closure-only implementation returns `some n`, honest `DraftedOrderDecap` returns `none`, and
Berik U-12 `DeferredOrderDecap` returns `botStage1` (never reaching Stage 2 `checkNote`). -/
theorem f02_note_broken_accepts_honest_and_u12_reject (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext) (n : L.Note)
    (h_aead : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt)
    (h_note : L.checkNote pt = some n)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct)
      (XiphosSkToPk P sk (L.extractDiv pt))).ct) :
    BrokenClosureOnlyNoteDecap P L sk ct cEnc = some n ∧
      DraftedOrderDecap P L sk ct cEnc = none ∧
      DeferredOrderDecap P L sk ct cEnc = .botStage1 ∧
      (DeferredOrderDecap P L sk ct cEnc).reachedStage2 = false := by
  have hcl : draftedClosure P L cEnc (XiphosProvisionalKey P sk ct) = .ok (L.extractDiv pt) n := by
    simp [draftedClosure, h_aead, h_note]
  have hkem := f02_broken_accepts_honest_rejects P sk ct (L.extractDiv pt) n
    (draftedClosure P L cEnc) hcl h_ne
  have hu12 : DeferredOrderDecap P L sk ct cEnc = .botStage1 :=
    deferredOrder_botStage1_on_fo_reject P L sk ct cEnc pt h_aead h_ne
  exact ⟨hkem.1, hkem.2, hu12, by rw [hu12]; rfl⟩

/-- **U-12 `botStage2` scenario characterization.** When AEAD decryption recovers `pt` and `ct`
passes Xiphos FO re-encryption under `L.extractDiv pt`, yet `checkNote pt = none`, then
`DeferredOrderDecap` returns `botStage2` (`reachedStage2 = true`) while both `DraftedOrderDecap`
and `(DeferredOrderDecap ...).toResult` reject (`none`). -/
theorem u12_botStage2_scenario_eq (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext)
    (h_aead : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt)
    (h_fo : ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
      (XiphosSkToPk P sk (L.extractDiv pt))).ct)
    (h_fail : L.checkNote pt = none) :
    DeferredOrderDecap P L sk ct cEnc = .botStage2 ∧
      (DeferredOrderDecap P L sk ct cEnc).reachedStage2 = true ∧
      (DeferredOrderDecap P L sk ct cEnc).toResult = none ∧
      DraftedOrderDecap P L sk ct cEnc = none := by
  have hbot : DeferredOrderDecap P L sk ct cEnc = .botStage2 :=
    (deferredOrder_botStage2_iff P L sk ct cEnc).mpr ⟨pt, h_aead, h_fo, h_fail⟩
  have hres : (DeferredOrderDecap P L sk ct cEnc).toResult = none := by
    rw [hbot]; rfl
  have hdraft : DraftedOrderDecap P L sk ct cEnc = none := by
    rw [← deferredOrder_toResult_eq_draftedOrder, hres]
  exact ⟨hbot, by rw [hbot]; rfl, hres, hdraft⟩

/-! ## Concrete computable fixture model of Berik's vectors

The model below instantiates `XiphosPrimitives` and `NoteLayer` concretely to witness that every
hypothesis in the abstract F-02, F-04, and U-12 theorems is jointly satisfiable, and pins all six
`reject-after-closure-success` scenarios from `vectors/xiphos768.json`, the F-04
`note-after-decrypt-0` scenario from `vectors/hybrid-orchard.json`, and the U-12 `botStage2`
scenario from `crates/xiphos-zcash/tests/deferred.rs`.
-/

/-- Structured ciphertext in the concrete fixture model, retaining the encryption randomness,
target public key, plaintext message, and a low-order perturbation tag that PKE decryption
ignores (modeling low-order ciphertext bit flips within Kopis decoding noise tolerance). -/
structure FixtureCt where
  /-- PKE encryption randomness `r`. -/
  pkeRand : Nat
  /-- Target diversified public key `(s, rho_d)`. -/
  pk : Nat × Nat
  /-- Encapsulated message `m`. -/
  msg : Nat
  /-- Low-order bit-flip tag (`0` for honest encryption; `1` or `2` for noise-tolerant flips). -/
  lowBitTag : Nat
  deriving DecidableEq, Repr

/-- Concrete computable `XiphosPrimitives` instance used for the Berik fixture scenarios. All
diversified keys of recipient `s` share the same secret vector `s`, so `pkeDecrypt` recovers
`ct.msg` whenever `ct.pk.1 = s` regardless of diversifier, non-FO randomness, or `lowBitTag`. -/
def fixturePrimitives : XiphosPrimitives where
  Sk := Nat
  SecVec := Nat
  Seed := Nat
  D := Nat
  Pk := Nat × Nat
  PkHash := Nat × Nat
  Msg := Nat
  Ct := FixtureCt
  CtHash := FixtureCt
  K := Nat × FixtureCt
  FoHead := Nat
  PkeRand := Nat
  decEqCt := inferInstance
  zeroDiv := 0
  expandSk := fun sk => { s := sk, z := 100 + sk, matSeed := 200 + sk }
  H_div := fun matSeed d => 10 * matSeed + d
  H_pk := fun pk => pk
  H_fo := fun m pkh =>
    { kopisSharedSecret := 9000 + m
      pkeRand := 1000 * m + 100 * pkh.1 + pkh.2 }
  H_ct := fun ct => ct
  H_ss := fun m cth => (m, cth)
  H_fb := fun z _ => 5000 + z
  derivePkFromRho := fun s rho => (s, rho)
  pkeEncrypt := fun r pk m => { pkeRand := r, pk := pk, msg := m, lowBitTag := 0 }
  pkeDecrypt := fun s ct => if ct.pk.1 = s then ct.msg else 9999 + s

/-- Authenticated note ciphertext in the concrete fixture note layer: opens under `expectedKey`
(or unconditionally when `authenticateKey = false`, modeling an unauthenticated enclosing layer
as in `decap-after-success-5`), releasing `diversifier` and `noteValid` to Stage 2. -/
structure FixtureEncCt where
  /-- Whether the AEAD verifies `key = expectedKey` (`false` models `decap-after-success-5`). -/
  authenticateKey : Bool
  /-- Symmetric key under which the ciphertext authenticates. -/
  expectedKey : Nat × FixtureCt
  /-- Diversifier carried inside the decrypted note plaintext. -/
  diversifier : Nat
  /-- Whether Stage 2 classical note checks (`epk`, `cm*`) accept this plaintext. -/
  noteValid : Bool
  /-- Note payload released upon acceptance. -/
  payload : Nat
  deriving DecidableEq, Repr

/-- Decrypted note plaintext in the concrete fixture note layer. -/
structure FixturePlaintext where
  /-- Diversifier recovered at fixed offset (`plaintext[1..12]`). -/
  diversifier : Nat
  /-- Whether classical Stage 2 checks succeed on this plaintext. -/
  noteValid : Bool
  /-- Note payload. -/
  payload : Nat
  deriving DecidableEq, Repr

/-- Concrete computable `NoteLayer` attached to `fixturePrimitives`. -/
def fixtureNoteLayer : NoteLayer fixturePrimitives where
  Plaintext := FixturePlaintext
  Note := Nat
  EncCt := FixtureEncCt
  SymKey := Nat × FixtureCt
  kdf := fun k => k
  aeadDecrypt := fun k cEnc =>
    if !cEnc.authenticateKey || decide (k = cEnc.expectedKey) then
      some { diversifier := cEnc.diversifier
             noteValid := cEnc.noteValid
             payload := cEnc.payload }
    else
      none
  extractDiv := fun pt => pt.diversifier
  checkNote := fun pt => if pt.noteValid then some pt.payload else none

/-- Primary recipient secret key (`keygen-0`..`keygen-3`). -/
def fixtureSk0 : Nat := 0

/-- Second recipient secret key (`keygen-4`, `decap-after-success-5`). -/
def fixtureSk1 : Nat := 1

/-- Primary diversifier (`d0`, `keygen-0`). -/
def fixtureDiv0 : Nat := 1

/-- Second diversifier of the same recipient (`d1`, `keygen-1`, `decap-after-success-3`). -/
def fixtureDiv1 : Nat := 2

/-- All-zero diversifier (`0`, `keygen-2`, `decap-after-success-4`). -/
def fixtureDivZero : Nat := 0

/-- Honest encapsulation message (`m0`). -/
def fixtureMsg0 : Nat := 42

/-- Honest note payload marker (`100000` zatoshi, matching `note-accept-0`). -/
def fixtureNoteVal : Nat := 100000

/-- Primary diversified public key `pk_{d0}` of `fixtureSk0`. -/
def fixturePk0 : Nat × Nat := XiphosSkToPk fixturePrimitives fixtureSk0 fixtureDiv0

/-- Second diversified public key `pk_{d1}` of `fixtureSk0`. -/
def fixturePk1 : Nat × Nat := XiphosSkToPk fixturePrimitives fixtureSk0 fixtureDiv1

/-- Other recipient's public key `other_pk_{d0}` of `fixtureSk1`. -/
def fixtureOtherPk0 : Nat × Nat := XiphosSkToPk fixturePrimitives fixtureSk1 fixtureDiv0

/-- Honest encapsulation `(k0, ct0)` to `fixturePk0` (`decap-accept-0`). -/
def fixtureHonestEncap : EncapResult (Nat × FixtureCt) FixtureCt :=
  XiphosEncap fixturePrimitives fixtureMsg0 fixturePk0

/-- Non-FO randomness used in `decap-after-success-0` (`r/not-from-fo`). -/
def fixtureBadRand : Nat := 77777

/-- Enumeration of Berik's six `reject-after-closure-success` scenarios in
`vectors/xiphos768.json` (`F-02`, `decap-after-success-0`..`decap-after-success-5`). -/
inductive AfterSuccessScenario where
  /-- `decap-after-success-0`: PKE encryption to `pk0` with non-FO randomness. -/
  | nonFoRandomness
  /-- `decap-after-success-1`: bit 0 of byte 0 flipped in `ct0`, preserving `m0`. -/
  | lowOrderFlipByte0
  /-- `decap-after-success-2`: bit 4 of last byte flipped in `ct0`, preserving `m0`. -/
  | lowOrderFlipLastByte
  /-- `decap-after-success-3`: honest `ct0` for `d0`, closure reports recipient's `d1`. -/
  | wrongDiversifierOther
  /-- `decap-after-success-4`: honest `ct0` for `d0`, closure reports all-zero diversifier. -/
  | wrongDiversifierZero
  /-- `decap-after-success-5`: honest `ct` to another recipient with unauthenticated closure. -/
  | foreignRecipientUnauthClosure
  deriving DecidableEq, Repr

/-- Ciphertext `ct` for each of Berik's six `reject-after-closure-success` scenarios. -/
def afterSuccessCt : AfterSuccessScenario → FixtureCt
  | .nonFoRandomness =>
    fixturePrimitives.pkeEncrypt fixtureBadRand fixturePk0 fixtureMsg0
  | .lowOrderFlipByte0 =>
    { fixtureHonestEncap.ct with lowBitTag := 1 }
  | .lowOrderFlipLastByte =>
    { fixtureHonestEncap.ct with lowBitTag := 2 }
  | .wrongDiversifierOther =>
    fixtureHonestEncap.ct
  | .wrongDiversifierZero =>
    fixtureHonestEncap.ct
  | .foreignRecipientUnauthClosure =>
    (XiphosEncap fixturePrimitives fixtureMsg0 fixtureOtherPk0).ct

/-- Enclosing note ciphertext `C^enc` for each of Berik's six `reject-after-closure-success`
scenarios; in every case the closure accepts the recipient's provisional key and passes Stage 2
note checks if reached. -/
def afterSuccessEncCt (sc : AfterSuccessScenario) : FixtureEncCt :=
  let ct := afterSuccessCt sc
  let provKey := XiphosProvisionalKey fixturePrimitives fixtureSk0 ct
  match sc with
  | .nonFoRandomness =>
    { authenticateKey := true, expectedKey := provKey, diversifier := fixtureDiv0
      noteValid := true, payload := fixtureNoteVal }
  | .lowOrderFlipByte0 =>
    { authenticateKey := true, expectedKey := provKey, diversifier := fixtureDiv0
      noteValid := true, payload := fixtureNoteVal }
  | .lowOrderFlipLastByte =>
    { authenticateKey := true, expectedKey := provKey, diversifier := fixtureDiv0
      noteValid := true, payload := fixtureNoteVal }
  | .wrongDiversifierOther =>
    { authenticateKey := true, expectedKey := provKey, diversifier := fixtureDiv1
      noteValid := true, payload := fixtureNoteVal }
  | .wrongDiversifierZero =>
    { authenticateKey := true, expectedKey := provKey, diversifier := fixtureDivZero
      noteValid := true, payload := fixtureNoteVal }
  | .foreignRecipientUnauthClosure =>
    { authenticateKey := false, expectedKey := provKey, diversifier := fixtureDiv0
      noteValid := true, payload := fixtureNoteVal }

/-- **Berik's six `reject-after-closure-success` scenarios (Finding F-02).** On every one of the
six scenarios from `vectors/xiphos768.json`, (1) a broken closure-only implementation accepts
`some fixtureNoteVal`, (2) honest `XiphosDecap` / `DraftedOrderDecap` rejects (`none`), and
(3) Berik U-12 `DeferredOrderDecap` rejects at `botStage1` without reaching Stage 2 `checkNote`. -/
theorem berik_six_after_success_scenarios (sc : AfterSuccessScenario) :
    BrokenClosureOnlyNoteDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 (afterSuccessCt sc) (afterSuccessEncCt sc) = some fixtureNoteVal ∧
      XiphosDecap fixturePrimitives fixtureSk0 (afterSuccessCt sc)
        (draftedClosure fixturePrimitives fixtureNoteLayer (afterSuccessEncCt sc)) = none ∧
      DraftedOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 (afterSuccessCt sc) (afterSuccessEncCt sc) = none ∧
      DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 (afterSuccessCt sc) (afterSuccessEncCt sc) = .botStage1 ∧
      (DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 (afterSuccessCt sc) (afterSuccessEncCt sc)).reachedStage2 = false := by
  cases sc <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Honest acceptance control (`decap-accept-0`).** On an honest encapsulation with valid
enclosing ciphertext and valid note checks, broken closure-only, honest `XiphosDecap`,
`DraftedOrderDecap`, and U-12 `DeferredOrderDecap` all accept `fixtureNoteVal`. -/
theorem berik_honest_accept_control :
    let cEnc : FixtureEncCt :=
      { authenticateKey := true, expectedKey := fixtureHonestEncap.sharedSecret
        diversifier := fixtureDiv0, noteValid := true, payload := fixtureNoteVal }
    BrokenClosureOnlyNoteDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = some fixtureNoteVal ∧
      DraftedOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = some fixtureNoteVal ∧
      DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = .note fixtureNoteVal :=
  ⟨rfl, rfl, rfl⟩

/-- **Closure-failure control (`decap-closure-fails-0`).** When the enclosing AEAD rejects the
provisional key, broken closure-only, honest `DraftedOrderDecap`, and U-12 `DeferredOrderDecap`
all reject (`none` / `botStage1`), demonstrating why honest and closure-fail tests alone cannot
detect a missing FO re-encryption check. -/
theorem berik_closure_fails_control :
    let wrongKey : Nat × FixtureCt := (999, fixtureHonestEncap.ct)
    let cEnc : FixtureEncCt :=
      { authenticateKey := true, expectedKey := wrongKey
        diversifier := fixtureDiv0, noteValid := true, payload := fixtureNoteVal }
    BrokenClosureOnlyNoteDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = none ∧
      DraftedOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = none ∧
      DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = .botStage1 :=
  ⟨rfl, rfl, rfl⟩

/-- **Finding F-04 mismatched-receiver scenario (`note-after-decrypt-0`).** A receiver combines
the index-0 classical address (`fixtureDiv0`) with the same account's index-1 Xiphos public key
(`fixturePk1`). The sender honestly encapsulates `ct_X` to `fixturePk1` and encrypts a valid note
naming `fixtureDiv0`. Because `s` is shared, AEAD and note checks pass, so broken closure-only
accepts; honest `DraftedOrderDecap` rejects (`none`) and U-12 `DeferredOrderDecap` rejects at
`botStage1` without reaching Stage 2. -/
theorem f04_note_after_decrypt_0_scenario :
    let enc := XiphosEncap fixturePrimitives fixtureMsg0 fixturePk1
    let cEnc : FixtureEncCt :=
      { authenticateKey := true, expectedKey := enc.sharedSecret
        diversifier := fixtureDiv0, noteValid := true, payload := fixtureNoteVal }
    BrokenClosureOnlyNoteDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 enc.ct cEnc = some fixtureNoteVal ∧
      DraftedOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 enc.ct cEnc = none ∧
      DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 enc.ct cEnc = .botStage1 ∧
      (DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 enc.ct cEnc).reachedStage2 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **U-12 `botStage2` scenario (`a_note_check_can_fail_after_xiphos_accepted`).** An honest FO
encapsulation `ct_X` to `fixturePk0` paired with an authentic `C^enc` naming `fixtureDiv0` whose
note fails Stage 2 `checkNote` (`noteValid = false`, e.g. wrong commitment `cmx`) reaches Stage 2
and returns `botStage2` in U-12 while still projecting to `none` and matching `DraftedOrderDecap`. -/
theorem u12_botStage2_fixture_scenario :
    let cEnc : FixtureEncCt :=
      { authenticateKey := true, expectedKey := fixtureHonestEncap.sharedSecret
        diversifier := fixtureDiv0, noteValid := false, payload := fixtureNoteVal }
    DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = .botStage2 ∧
      (DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc).reachedStage2 = true ∧
      (DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc).toResult = none ∧
      DraftedOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Xiphos.Fixtures
