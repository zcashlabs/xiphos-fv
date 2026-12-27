module

public import Xiphos.Params
public import Xiphos.Spec
public import Xiphos.U12

@[expose] public section

/-!
# Prototype test-vector constants and F-02 / F-04 / U-12 rejection scenarios

Pins wire-format sizes, vector-suite census counts (`vectors/xiphos768.json`,
`vectors/hybrid-orchard.json`), and Berik's F-02, F-04, and U-12 rejection scenarios
(`ref/xiphos-zcash-prototype/FINDINGS.md`), both abstractly over any `XiphosPrimitives` /
`NoteLayer` and concretely in a computable fixture model.
-/

namespace Xiphos.Fixtures

open Xiphos.Spec Xiphos.U12

/-! ## Parameter, wire-format, and vector-file census constants -/

/-- Xiphos-768 secret-key byte length (`SK_SIZE = 32`). -/ def xiphos768SkSize : Nat := 32
/-- Xiphos-768 public-key byte length (`PK_SIZE = 992`). -/ def xiphos768PkSize : Nat := 992
/-- Xiphos-768 ciphertext byte length (`CT_SIZE = 1088`). -/ def xiphos768CtSize : Nat := 1088
/-- Zcash diversifier byte length (`DIVERSIFIER_SIZE = 11`). -/ def zcashDiversifierSize : Nat := 11
/-- Classical Orchard/Sapling payment address length (`11 + 32`). -/ def classicalPaymentAddressSize : Nat := 43
/-- Hybrid receiver length (`43 + 992`). -/ def hybridReceiverSize : Nat := 1035
/-- Classical ZIP 316 IVK length (`64`). -/ def classicalIvkSize : Nat := 64
/-- Hybrid IVK length (`64 + 32`). -/ def hybridIvkSize : Nat := 96
/-- Encrypted note ciphertext length (`580`). -/ def encCiphertextSize : Nat := 580
/-- Outgoing ciphertext length (`80`). -/ def outCiphertextSize : Nat := 80
/-- Conventional compact action size (`148`, F-09). -/ def compactConventionalSize : Nat := 148
/-- Hybrid V7 compact action size (`148 + 1088`, F-09). -/ def compactHybridSize : Nat := 1236
/-- Orchard protocol identifier byte in `ivk^X` derivation (`0x02`). -/ def orchardProtocolId : UInt8 := 0x02
/-- Ironwood note plaintext lead byte (`0x03`, ZIP 2005). -/ def ironwoodLeadByte : UInt8 := 0x03
/-- Experimental ZIP 316 typecode for a hybrid Sapling receiver. -/ def hybridSaplingReceiverTypecode : UInt16 := 0xFFFA
/-- Experimental ZIP 316 typecode for a hybrid Orchard receiver. -/ def hybridOrchardReceiverTypecode : UInt16 := 0xFFFB
/-- Experimental ZIP 316 typecode for a hybrid Sapling IVK. -/ def hybridSaplingIvkTypecode : UInt16 := 0xFFFC
/-- Experimental ZIP 316 typecode for a hybrid Orchard IVK. -/ def hybridOrchardIvkTypecode : UInt16 := 0xFFFD
/-- `keygen` vectors in `vectors/xiphos768.json`. -/ def xiphos768KeygenVectorCount : Nat := 6
/-- `encap` vectors in `vectors/xiphos768.json`. -/ def xiphos768EncapVectorCount : Nat := 4
/-- `accept` decap vectors in `vectors/xiphos768.json`. -/ def xiphos768DecapAcceptCount : Nat := 4
/-- `reject-closure-fails` decap vectors. -/ def xiphos768DecapClosureFailsCount : Nat := 6
/-- `reject-after-closure-success` decap vectors. -/ def xiphos768DecapAfterSuccessCount : Nat := 6
/-- Total `decap` vectors (`4 + 6 + 6 = 16`). -/ def xiphos768DecapTotalCount : Nat := 16
/-- `ivk_x` vectors in `vectors/hybrid-orchard.json`. -/ def hybridOrchardIvkCount : Nat := 4
/-- `receiver` vectors in `vectors/hybrid-orchard.json`. -/ def hybridOrchardReceiverCount : Nat := 5
/-- `kdf` vectors in `vectors/hybrid-orchard.json`. -/ def hybridOrchardKdfCount : Nat := 3
/-- `accept` note vectors. -/ def hybridOrchardNoteAcceptCount : Nat := 4
/-- `reject` note vectors. -/ def hybridOrchardNoteRejectCount : Nat := 5
/-- `reject-after-note-decrypts` note vectors (F-04). -/ def hybridOrchardNoteAfterDecryptCount : Nat := 1
/-- Total `note` vectors (`4 + 5 + 1 = 10`). -/ def hybridOrchardNoteTotalCount : Nat := 10

/-- Pinned Xiphos-768 sizes and diversifier length match `xiphos768Params`. -/
theorem xiphos768_vector_sizes_match_params :
    xiphos768Params.skSize = xiphos768SkSize ∧ xiphos768Params.pkSize = xiphos768PkSize ∧
      xiphos768Params.ctSize = xiphos768CtSize ∧ xiphos768Params.divLen = zcashDiversifierSize :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The four Xiphos TurboSHAKE domain separators (`0x51`–`0x54`) match the draft spec. -/
theorem xiphos_domseps_match_spec :
    DOMSEP_DIVERSIFY = 0x51 ∧ DOMSEP_CTHASH = 0x52 ∧
      DOMSEP_SHAREDSECRET = 0x53 ∧ DOMSEP_FALLBACK = 0x54 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Hybrid Orchard/Ironwood receiver, IVK, and compact-action size identities (F-08, F-09). -/
theorem hybrid_orchard_size_identities :
    classicalPaymentAddressSize + xiphos768Params.pkSize = hybridReceiverSize ∧
      classicalIvkSize + xiphos768Params.skSize = hybridIvkSize ∧
      compactConventionalSize + xiphos768Params.ctSize = compactHybridSize :=
  ⟨rfl, rfl, rfl⟩

/-- Vector census partition identities for `xiphos768.json` and `hybrid-orchard.json`. -/
theorem vector_census_totals :
    xiphos768DecapAcceptCount + xiphos768DecapClosureFailsCount +
        xiphos768DecapAfterSuccessCount = xiphos768DecapTotalCount ∧
      hybridOrchardNoteAcceptCount + hybridOrchardNoteRejectCount +
        hybridOrchardNoteAfterDecryptCount = hybridOrchardNoteTotalCount :=
  ⟨rfl, rfl⟩

/-! ## Broken closure-only decapsulation model (F-02 contrast) -/

/-- Broken decapper that accepts on closure success, skipping FO re-encryption. -/
def BrokenClosureOnlyDecap (P : XiphosPrimitives) {T : Type} (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) : Option T :=
  match decrypt (XiphosProvisionalKey P sk ct) with
  | .ok _ value => some value
  | .err => none

/-- Broken note-layer decapper skipping Xiphos FO re-encryption. -/
def BrokenClosureOnlyNoteDecap (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : Option L.Note :=
  BrokenClosureOnlyDecap P sk ct (draftedClosure P L cEnc)

/-- **F-02 universal contrast.** On closure success with failing FO re-encryption, broken
closure-only accepts while honest `XiphosDecap` returns `none`. -/
theorem f02_broken_accepts_honest_rejects (P : XiphosPrimitives) {T : Type}
    (sk : P.Sk) (ct : P.Ct) (d : P.D) (v : T)
    (decrypt : P.K → ClosureResult P.D T)
    (h_dec : decrypt (XiphosProvisionalKey P sk ct) = .ok d v)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct) :
    BrokenClosureOnlyDecap P sk ct decrypt = some v ∧ XiphosDecap P sk ct decrypt = none :=
  ⟨by simp [BrokenClosureOnlyDecap, h_dec],
   xiphosDecap_rejects_mismatched_ct P sk ct d v decrypt h_dec h_ne⟩

/-- **F-02 / F-04 note-layer contrast.** When AEAD and `checkNote` succeed but FO re-encryption
fails, broken accepts, drafted rejects (`none`), and U-12 terminates at `botStage1`. -/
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
  have hu12 := deferredOrder_botStage1_on_fo_reject P L sk ct cEnc pt h_aead h_ne
  exact ⟨hkem.1, hkem.2, hu12, by rw [hu12]; rfl⟩

/-- **U-12 `botStage2` scenario.** AEAD and FO succeed but `checkNote` fails: U-12 returns
`botStage2` (`reachedStage2 = true`) and projects to `none`, matching `DraftedOrderDecap`. -/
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
  have hbot := (deferredOrder_botStage2_iff P L sk ct cEnc).mpr ⟨pt, h_aead, h_fo, h_fail⟩
  exact ⟨hbot, by rw [hbot]; rfl, by rw [hbot]; rfl,
    by rw [← deferredOrder_toResult_eq_draftedOrder, hbot]; rfl⟩

/-! ## Concrete computable fixture model of Berik's vectors -/

/-- Structured ciphertext retaining randomness, public key, message, and a noise-tolerant tag. -/
structure FixtureCt where
  /-- PKE encryption randomness `r`. -/ pkeRand : Nat
  /-- Target diversified public key `(s, rho_d)`. -/ pk : Nat × Nat
  /-- Encapsulated message `m`. -/ msg : Nat
  /-- Low-order bit-flip tag ignored by `pkeDecrypt`. -/ lowBitTag : Nat
  deriving DecidableEq, Repr

/-- Concrete computable `XiphosPrimitives` instance witnessing all Berik fixture scenarios. -/
def fixturePrimitives : XiphosPrimitives :=
  { Sk := Nat, SecVec := Nat, Seed := Nat, D := Nat, Pk := Nat × Nat, PkHash := Nat × Nat
    Msg := Nat, Ct := FixtureCt, CtHash := FixtureCt, K := Nat × FixtureCt
    FoHead := Nat, PkeRand := Nat, decEqCt := inferInstance, zeroDiv := 0
    expandSk sk := { s := sk, z := 100 + sk, matSeed := 200 + sk }
    H_div matSeed d := 10 * matSeed + d, H_pk pk := pk
    H_fo m pkh := { kopisSharedSecret := 9000 + m, pkeRand := 1000 * m + 100 * pkh.1 + pkh.2 }
    H_ct ct := ct, H_ss m cth := (m, cth), H_fb z _ := 5000 + z
    derivePkFromRho s rho := (s, rho)
    pkeEncrypt r pk m := { pkeRand := r, pk, msg := m, lowBitTag := 0 }
    pkeDecrypt s ct := if ct.pk.1 = s then ct.msg else 9999 + s }

/-- Authenticated note ciphertext in the concrete fixture model. -/
structure FixtureEncCt where
  /-- Whether AEAD checks `key = expectedKey` (`false` models unauthenticated closure). -/
  authenticateKey : Bool
  /-- Expected symmetric key. -/ expectedKey : Nat × FixtureCt
  /-- Diversifier carried inside the decrypted plaintext. -/ diversifier : Nat
  /-- Whether Stage 2 `checkNote` accepts. -/ noteValid : Bool
  /-- Note payload released on acceptance. -/ payload : Nat
  deriving DecidableEq, Repr

/-- Decrypted note plaintext in the concrete fixture model. -/
structure FixturePlaintext where
  /-- Diversifier recovered at fixed offset. -/ diversifier : Nat
  /-- Whether Stage 2 checks succeed. -/ noteValid : Bool
  /-- Note payload. -/ payload : Nat
  deriving DecidableEq, Repr

/-- Concrete computable `NoteLayer` attached to `fixturePrimitives`. -/
def fixtureNoteLayer : NoteLayer fixturePrimitives where
  Plaintext := FixturePlaintext; Note := Nat; EncCt := FixtureEncCt; SymKey := Nat × FixtureCt
  kdf := id
  aeadDecrypt k cEnc :=
    if !cEnc.authenticateKey || decide (k = cEnc.expectedKey) then
      some { diversifier := cEnc.diversifier, noteValid := cEnc.noteValid, payload := cEnc.payload }
    else none
  extractDiv pt := pt.diversifier
  checkNote pt := if pt.noteValid then some pt.payload else none

/-- Primary recipient secret key (`keygen-0`..`keygen-3`). -/ def fixtureSk0 : Nat := 0
/-- Second recipient secret key (`keygen-4`). -/ def fixtureSk1 : Nat := 1
/-- Primary diversifier (`d0`). -/ def fixtureDiv0 : Nat := 1
/-- Second diversifier of the same recipient (`d1`). -/ def fixtureDiv1 : Nat := 2
/-- All-zero diversifier. -/ def fixtureDivZero : Nat := 0
/-- Honest encapsulation message (`m0`). -/ def fixtureMsg0 : Nat := 42
/-- Honest note payload marker (`100000` zatoshi). -/ def fixtureNoteVal : Nat := 100000
/-- Primary diversified public key `pk_{d0}` of `fixtureSk0`. -/
def fixturePk0 : Nat × Nat := XiphosSkToPk fixturePrimitives fixtureSk0 fixtureDiv0
/-- Second diversified public key `pk_{d1}` of `fixtureSk0`. -/
def fixturePk1 : Nat × Nat := XiphosSkToPk fixturePrimitives fixtureSk0 fixtureDiv1
/-- Other recipient's public key `other_pk_{d0}`. -/
def fixtureOtherPk0 : Nat × Nat := XiphosSkToPk fixturePrimitives fixtureSk1 fixtureDiv0
/-- Honest encapsulation `(k0, ct0)` to `fixturePk0`. -/
def fixtureHonestEncap : EncapResult (Nat × FixtureCt) FixtureCt :=
  XiphosEncap fixturePrimitives fixtureMsg0 fixturePk0
/-- Non-FO randomness for `decap-after-success-0`. -/ def fixtureBadRand : Nat := 77777

/-- Berik's six `reject-after-closure-success` scenarios (`vectors/xiphos768.json`, F-02). -/
inductive AfterSuccessScenario where
  /-- Non-FO PKE randomness. -/ | nonFoRandomness
  /-- Bit 0 of byte 0 flipped. -/ | lowOrderFlipByte0
  /-- Bit 4 of last byte flipped. -/ | lowOrderFlipLastByte
  /-- Honest `ct0` for `d0`, closure reports `d1`. -/ | wrongDiversifierOther
  /-- Honest `ct0` for `d0`, closure reports zero diversifier. -/ | wrongDiversifierZero
  /-- Honest `ct` to another recipient, unauthenticated closure. -/ | foreignRecipientUnauthClosure
  deriving DecidableEq, Repr

/-- Ciphertext `ct` for each F-02 `reject-after-closure-success` scenario. -/
def afterSuccessCt : AfterSuccessScenario → FixtureCt
  | .nonFoRandomness => fixturePrimitives.pkeEncrypt fixtureBadRand fixturePk0 fixtureMsg0
  | .lowOrderFlipByte0 => { fixtureHonestEncap.ct with lowBitTag := 1 }
  | .lowOrderFlipLastByte => { fixtureHonestEncap.ct with lowBitTag := 2 }
  | .wrongDiversifierOther | .wrongDiversifierZero => fixtureHonestEncap.ct
  | .foreignRecipientUnauthClosure => (XiphosEncap fixturePrimitives fixtureMsg0 fixtureOtherPk0).ct

/-- Enclosing note ciphertext `C^enc` for each F-02 scenario; closure accepts provisional key. -/
def afterSuccessEncCt (sc : AfterSuccessScenario) : FixtureEncCt :=
  let (authenticateKey, diversifier) := match sc with
    | .wrongDiversifierOther => (true, fixtureDiv1)
    | .wrongDiversifierZero => (true, fixtureDivZero)
    | .foreignRecipientUnauthClosure => (false, fixtureDiv0)
    | _ => (true, fixtureDiv0)
  { authenticateKey
    expectedKey := XiphosProvisionalKey fixturePrimitives fixtureSk0 (afterSuccessCt sc)
    diversifier, noteValid := true, payload := fixtureNoteVal }

/-- **Berik's six `reject-after-closure-success` scenarios (F-02).** Broken accepts; honest
`XiphosDecap`, `DraftedOrderDecap`, and U-12 `DeferredOrderDecap` reject at `botStage1`. -/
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

/-- **Honest acceptance control (`decap-accept-0`).** All models accept `fixtureNoteVal`. -/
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

/-- **Closure-failure control (`decap-closure-fails-0`).** All models reject on bad AEAD key. -/
theorem berik_closure_fails_control :
    let cEnc : FixtureEncCt :=
      { authenticateKey := true, expectedKey := (999, fixtureHonestEncap.ct)
        diversifier := fixtureDiv0, noteValid := true, payload := fixtureNoteVal }
    BrokenClosureOnlyNoteDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = none ∧
      DraftedOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = none ∧
      DeferredOrderDecap fixturePrimitives fixtureNoteLayer
        fixtureSk0 fixtureHonestEncap.ct cEnc = .botStage1 :=
  ⟨rfl, rfl, rfl⟩

/-- **Finding F-04 (`note-after-decrypt-0`).** Mismatched `(d0, pk1)` receiver is accepted by
broken closure-only, rejected by `DraftedOrderDecap`, and stopped at `botStage1` by U-12. -/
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

/-- **U-12 `botStage2` fixture scenario.** Honest FO ciphertext with failing `checkNote` reaches
Stage 2 and returns `botStage2`, projecting to `none` and matching `DraftedOrderDecap`. -/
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
