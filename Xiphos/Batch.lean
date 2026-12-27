module

public import Xiphos.Spec

@[expose] public section

/-!
# Xiphos batch decapsulation

This module formalizes the batch decapsulation scheduling decomposition from
`docs/draft-str4d-xiphos.md` (Batch Decapsulation) across all three reuse boundaries:

1. `ExpandedSk` (from `Xiphos.Spec`): expanded `(s, z, matSeed)` retained per secret key across
   candidate ciphertexts.
2. `PreparedCt`: ciphertext hash `cth` and prepared PKE ciphertext components computed once per
   candidate ciphertext across secret keys, parameterized over any compatible `BatchPkePrep`.
3. `TrialPhase1State`: `(randomness, provisionalKey, dummyMatSeed)` bound explicitly to a
   `TrialId` `(keyId, ctId)` and computed once per `(sk, ct)` pair, feeding `batchPhase2` for
   each closure invocation.

## Main results

* `batchPhase2Trace_eq_xiphosDecapTrace`: the complete execution trace (including fallback
  derivation and re-encryption) of a batched trial equals scalar `XiphosDecapTrace`.
* `batchDecap_eq_scalar_xiphosDecap`: every trial output in `batchDecap` equals scalar
  `XiphosDecap` on the corresponding `(sk, ct, closure)`.
* `batch_shared_phase1_independence`: multiple closure invocations sharing one `TrialPhase1State`
  are validated independently; one hit cannot validate another invocation.
* `batch_checked_rejects_mispaired_trial`: `batchPhase2Checked` rejects any closure result tagged
  with a mismatched `TrialId`, routing through the fallback path.
* `batch_cross_trial_isolation`: in a multi-trial batch, a hit on trial `i` cannot affect or
  validate any other trial `j ≠ i`, and forcibly mispairing trial `i`'s closure result into
  trial `j`'s Phase-1 state succeeds if and only if trial `j` independently satisfies both
  closure success and its own FO re-encryption check.
-/

namespace Xiphos.Batch

open Xiphos.Spec

/-- PKE ciphertext preparation interface for Reuse Boundary 2 (`docs/draft-str4d-xiphos.md`):
parses or prepares a candidate ciphertext once so multiple secret keys share the preparation
without changing the decrypted message. -/
structure BatchPkePrep (P : XiphosPrimitives) where
  /-- Prepared representation of PKE ciphertext components `(b_prime, cm)`. -/
  PreparedPkeCt : Type
  /-- Prepares a ciphertext once before scanning across secret keys. -/
  preparePkeCt : P.Ct → PreparedPkeCt
  /-- Decrypts a prepared ciphertext with an expanded secret vector `s`. -/
  pkeDecryptPrepared : P.SecVec → PreparedPkeCt → P.Msg
  /-- Prepared decryption agrees identically with scalar `P.pkeDecrypt`. -/
  pkeDecryptPrepared_eq : ∀ s ct, pkeDecryptPrepared s (preparePkeCt ct) = P.pkeDecrypt s ct

/-- Trivial PKE preparation using the raw ciphertext `P.Ct` directly. -/
def BatchPkePrep.ofPrimitives (P : XiphosPrimitives) : BatchPkePrep P where
  PreparedPkeCt := P.Ct
  preparePkeCt := id
  pkeDecryptPrepared := P.pkeDecrypt
  pkeDecryptPrepared_eq := fun _ _ => rfl

/-- Reuse Boundary 2: a candidate ciphertext with its cached hash `cth = H_ct(ct)` and prepared
PKE components, computed once per ciphertext and shared across all secret keys. -/
structure PreparedCt (P : XiphosPrimitives) (prep : BatchPkePrep P) where
  /-- Exact candidate ciphertext supplied to PKE decryption and re-encryption comparison. -/
  ct : P.Ct
  /-- Ciphertext hash `H_ct(ct)` cached across secret keys. -/
  cth : P.CtHash
  /-- Prepared PKE ciphertext components shared across secret keys. -/
  pkeCt : prep.PreparedPkeCt

/-- Computes the Reuse Boundary 2 `PreparedCt` once for a candidate ciphertext `ct`. -/
def prepareCt (P : XiphosPrimitives) (prep : BatchPkePrep P) (ct : P.Ct) :
    PreparedCt P prep :=
  { ct := ct
    cth := P.H_ct ct
    pkeCt := prep.preparePkeCt ct }

/-- Explicit trial identity binding a first-phase state and its closure results to one exact
`(keyId, ctId)` pair. -/
structure TrialId (KeyId CtId : Type) where
  /-- Identifier of the secret key in this trial. -/
  keyId : KeyId
  /-- Identifier of the candidate ciphertext in this trial. -/
  ctId : CtId
  deriving DecidableEq, Repr

/-- Reuse Boundary 3: first-phase decapsulation state computed once per `(sk, ct)` pair and bound
to its exact `trialId`, secret key expansion, and ciphertext. Can serve multiple closure
invocations for that same `(sk, ct)` pair without exposing provisional values as accepted keys. -/
structure TrialPhase1State (P : XiphosPrimitives) (KeyId CtId : Type) where
  /-- Explicit trial identity preventing cross-trial mispairing. -/
  trialId : TrialId KeyId CtId
  /-- Retained expanded secret key from Reuse Boundary 1. -/
  expSk : ExpandedSk P.SecVec P.Seed
  /-- Exact candidate ciphertext retained from Reuse Boundary 2. -/
  ct : P.Ct
  /-- Cached ciphertext hash `cth` from Reuse Boundary 2. -/
  cth : P.CtHash
  /-- Recovered PKE message `randomness` for this `(sk, ct)` pair. -/
  randomness : P.Msg
  /-- Provisional shared secret `k = H_ss(randomness, cth)` for enclosing closures. -/
  provisionalKey : P.K
  /-- Ciphertext-bound fallback matrix seed `dummy_mat_seed = H_fb(z, cth)`. -/
  dummyMatSeed : P.Seed

/-- A closure result explicitly tagged with the `TrialId` whose provisional key produced it. -/
structure TaggedClosureResult (KeyId CtId D T : Type) where
  /-- Trial identity that produced `result`. -/
  trialId : TrialId KeyId CtId
  /-- Enclosing decryption closure result (`ok d value` or `err`). -/
  result : ClosureResult D T

/-- Phase 1 of batched decapsulation: consumes a Reuse Boundary 1 `ExpandedSk` and a Reuse
Boundary 2 `PreparedCt` to produce the `TrialPhase1State` for `tid`. -/
def batchPhase1 (P : XiphosPrimitives) (prep : BatchPkePrep P) {KeyId CtId : Type}
    (tid : TrialId KeyId CtId) (expSk : ExpandedSk P.SecVec P.Seed) (pct : PreparedCt P prep) :
    TrialPhase1State P KeyId CtId :=
  let randomness := prep.pkeDecryptPrepared expSk.s pct.pkeCt
  let k := P.H_ss randomness pct.cth
  let dummyMatSeed := P.H_fb expSk.z pct.cth
  { trialId := tid
    expSk := expSk
    ct := pct.ct
    cth := pct.cth
    randomness := randomness
    provisionalKey := k
    dummyMatSeed := dummyMatSeed }

/-- Phase 2 of batched decapsulation returning the full `DecapTrace`: selects the real or
fallback key-generation inputs from `inner`, reconstructs `(pk_d, pkh_d)`, re-encrypts
`st.randomness`, and computes `accept = ctAnd inner.isOk (st.ct = cprime)`. -/
def batchPhase2Trace (P : XiphosPrimitives) {KeyId CtId T : Type}
    (st : TrialPhase1State P KeyId CtId) (inner : ClosureResult P.D T) : DecapTrace P T :=
  let innerOk := inner.isOk
  let selectedMatSeed := ctSelect innerOk st.expSk.matSeed st.dummyMatSeed
  let selectedDiv := ctSelect innerOk (inner.diversifierOr P.zeroDiv) P.zeroDiv
  let derived := XiphosDerivePublicKey P st.expSk.s selectedMatSeed selectedDiv
  let b := P.H_fo st.randomness derived.pkh
  let rprime := b.pkeRand
  let cprime := P.pkeEncrypt rprime derived.pk st.randomness
  let eqBit := ctEq P st.ct cprime
  let accept := ctAnd innerOk eqBit
  let output :=
    match inner with
    | .ok _ value => if accept then some value else none
    | .err => none
  { randomness := st.randomness
    cth := st.cth
    provisionalKey := st.provisionalKey
    dummyMatSeed := st.dummyMatSeed
    inner := inner
    selectedMatSeed := selectedMatSeed
    selectedDiv := selectedDiv
    derivedPk := derived
    reencCt := cprime
    accept := accept
    output := output }

/-- Phase 2 of batched decapsulation returning the final `Option T` outcome for one closure
invocation on `st`. -/
def batchPhase2 (P : XiphosPrimitives) {KeyId CtId T : Type}
    (st : TrialPhase1State P KeyId CtId) (inner : ClosureResult P.D T) : Option T :=
  (batchPhase2Trace P st inner).output

/-- Identity-checked Phase 2: verifies that `tagged.trialId = st.trialId` before using
`tagged.result`, routing any mispaired closure result through `.err` so fallback validation
still executes and rejects. -/
def batchPhase2Checked (P : XiphosPrimitives) {KeyId CtId T : Type}
    [DecidableEq KeyId] [DecidableEq CtId]
    (st : TrialPhase1State P KeyId CtId) (tagged : TaggedClosureResult KeyId CtId P.D T) :
    Option T :=
  let checkedInner : ClosureResult P.D T :=
    if tagged.trialId = st.trialId then tagged.result else .err
  batchPhase2 P st checkedInner

/-- Full batched decapsulation schedule over keys `keys`, candidate ciphertexts `cts`, and
per-`(key, ct, invocation)` closures `closures`, sharing all three reuse boundaries:
expanded secret keys (`Boundary 1`), prepared ciphertexts (`Boundary 2`), and per-pair
`TrialPhase1State` (`Boundary 3`). -/
def batchDecap (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId InvId T : Type}
    (keys : KeyId → P.Sk)
    (cts : CtId → P.Ct)
    (closures : KeyId → CtId → InvId → P.K → ClosureResult P.D T) :
    KeyId → CtId → InvId → Option T :=
  let expSks : KeyId → ExpandedSk P.SecVec P.Seed :=
    fun kid => XiphosExpandSecretKey P (keys kid)
  let prepCts : CtId → PreparedCt P prep :=
    fun cid => prepareCt P prep (cts cid)
  let phase1 : KeyId → CtId → TrialPhase1State P KeyId CtId :=
    fun kid cid => batchPhase1 P prep ⟨kid, cid⟩ (expSks kid) (prepCts cid)
  fun kid cid inv =>
    let st := phase1 kid cid
    batchPhase2 P st (closures kid cid inv st.provisionalKey)

/-! ## Scalar equivalence -/

/-- Phase 1 recovers the exact same message as `XiphosPkeDecrypt`. -/
theorem batchPhase1_randomness (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId : Type} (tid : TrialId KeyId CtId) (sk : P.Sk) (ct : P.Ct) :
    (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)).randomness =
      XiphosPkeDecrypt P sk ct := by
  unfold batchPhase1 prepareCt XiphosPkeDecrypt
  exact prep.pkeDecryptPrepared_eq (XiphosExpandSecretKey P sk).s ct

/-- Phase 1 computes the exact same provisional shared secret as `XiphosProvisionalKey`. -/
theorem batchPhase1_provisionalKey (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId : Type} (tid : TrialId KeyId CtId) (sk : P.Sk) (ct : P.Ct) :
    (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)).provisionalKey =
      XiphosProvisionalKey P sk ct := by
  unfold batchPhase1 prepareCt XiphosProvisionalKey XiphosPkeDecrypt
  simp only [prep.pkeDecryptPrepared_eq]

/-- **Trace-level equivalence with scalar decapsulation.** Running `batchPhase1` on an expanded
secret key and prepared ciphertext followed by `batchPhase2Trace` produces the identical
`DecapTrace` as scalar `XiphosDecapTrace`. -/
theorem batchPhase2Trace_eq_xiphosDecapTrace (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId T : Type} (tid : TrialId KeyId CtId) (sk : P.Sk) (ct : P.Ct)
    (decrypt : P.K → ClosureResult P.D T) :
    let st := batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)
    batchPhase2Trace P st (decrypt st.provisionalKey) = XiphosDecapTrace P sk ct decrypt := by
  unfold batchPhase2Trace batchPhase1 prepareCt XiphosDecapTrace
  simp only [prep.pkeDecryptPrepared_eq]
  rfl

/-- **Exact scalar equivalence of batch decapsulation.** Every `(kid, cid, inv)` trial in
`batchDecap` produces the exact same `Option T` output as running scalar `XiphosDecap`
independently on `(keys kid, cts cid, closures kid cid inv)`. -/
theorem batchDecap_eq_scalar_xiphosDecap (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId InvId T : Type}
    (keys : KeyId → P.Sk)
    (cts : CtId → P.Ct)
    (closures : KeyId → CtId → InvId → P.K → ClosureResult P.D T)
    (kid : KeyId) (cid : CtId) (inv : InvId) :
    batchDecap P prep keys cts closures kid cid inv =
      XiphosDecap P (keys kid) (cts cid) (closures kid cid inv) := by
  unfold batchDecap batchPhase2 XiphosDecap
  exact congrArg DecapTrace.output
    (batchPhase2Trace_eq_xiphosDecapTrace P prep ⟨kid, cid⟩ (keys kid) (cts cid)
      (closures kid cid inv))

/-! ## Shared Phase-1 independence and cross-trial isolation -/

/-- Exact acceptance characterization for `batchPhase2` on a genuine Phase-1 state: supplying an
arbitrary closure result `inner` (even from another invocation or another trial) returns
`some v` if and only if `inner = ok d v` and `ct` equals the FO re-encryption of `sk`'s
recovered message under `XiphosSkToPk P sk d`. -/
theorem batchPhase2_eq_some_iff (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId T : Type} (tid : TrialId KeyId CtId) (sk : P.Sk) (ct : P.Ct)
    (inner : ClosureResult P.D T) (v : T) :
    batchPhase2 P (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct))
        inner = some v ↔
      ∃ d : P.D,
        inner = .ok d v ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct := by
  have htrace := batchPhase2Trace_eq_xiphosDecapTrace P prep tid sk ct (fun _ => inner)
  have hdecap : batchPhase2 P
      (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)) inner =
      XiphosDecap P sk ct (fun _ => inner) :=
    congrArg DecapTrace.output htrace
  rw [hdecap, xiphosDecap_eq_some_iff]

/-- **Shared Phase-1 invocation independence.** When two closure invocations `c₁` and `c₂` share
the same `TrialPhase1State` for `(sk, ct)`, `c₂`'s output equals scalar `XiphosDecap P sk ct c₂`
and is unaffected by `c₁` succeeding; in particular, if `c₂` fails or fails re-encryption,
`batchPhase2` for `c₂` returns `none` even when `c₁` accepts. -/
theorem batch_shared_phase1_independence (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId T : Type} (tid : TrialId KeyId CtId) (sk : P.Sk) (ct : P.Ct)
    (c₁ c₂ : P.K → ClosureResult P.D T)
    (h_c2_reject : XiphosDecap P sk ct c₂ = none) :
    let st := batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)
    batchPhase2 P st (c₂ st.provisionalKey) = none ∧
      (∀ v₁ : T, batchPhase2 P st (c₁ st.provisionalKey) = some v₁ →
        batchPhase2 P st (c₂ st.provisionalKey) = none) := by
  have h2 : batchPhase2 P
      (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct))
      (c₂ (batchPhase1 P prep tid (XiphosExpandSecretKey P sk)
        (prepareCt P prep ct)).provisionalKey) = none := by
    have htrace := batchPhase2Trace_eq_xiphosDecapTrace P prep tid sk ct c₂
    have heq : batchPhase2 P
        (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct))
        (c₂ (batchPhase1 P prep tid (XiphosExpandSecretKey P sk)
          (prepareCt P prep ct)).provisionalKey) = XiphosDecap P sk ct c₂ :=
      congrArg DecapTrace.output htrace
    rw [heq, h_c2_reject]
  exact ⟨h2, fun _ _ => h2⟩

/-- **Identity-checked Phase 2 rejects mispaired trials.** If `tagged.trialId ≠ st.trialId`,
`batchPhase2Checked` returns `none` unconditionally, even if `tagged.result` succeeded on its
own trial. -/
theorem batch_checked_rejects_mispaired_trial (P : XiphosPrimitives)
    {KeyId CtId T : Type} [DecidableEq KeyId] [DecidableEq CtId]
    (st : TrialPhase1State P KeyId CtId) (tagged : TaggedClosureResult KeyId CtId P.D T)
    (h_ne : tagged.trialId ≠ st.trialId) :
    batchPhase2Checked P st tagged = none := by
  unfold batchPhase2Checked batchPhase2 batchPhase2Trace
  simp [h_ne]

/-- A single self-contained trial specification in an arbitrary indexed batch or unindexed bag of
trials (`1` or `N - 1` trials across keys and ciphertexts). -/
structure BatchTrial (P : XiphosPrimitives) (T : Type) where
  /-- Secret key for this trial. -/
  sk : P.Sk
  /-- Candidate ciphertext for this trial. -/
  ct : P.Ct
  /-- Enclosing decryption closure for this trial. -/
  decrypt : P.K → ClosureResult P.D T

/-- Runs an indexed family of trials `trials : I → BatchTrial P T` through all three batch reuse
boundaries, returning the Phase-1 state and final output for each index `i : I`. -/
def runTrialBagPhase1 (P : XiphosPrimitives) (prep : BatchPkePrep P) {I T : Type}
    (trials : I → BatchTrial P T) (i : I) : TrialPhase1State P I I :=
  let tr := trials i
  batchPhase1 P prep ⟨i, i⟩ (XiphosExpandSecretKey P tr.sk) (prepareCt P prep tr.ct)

/-- Final batch output for trial `i` in an indexed trial bag. -/
def runTrialBag (P : XiphosPrimitives) (prep : BatchPkePrep P) {I T : Type}
    (trials : I → BatchTrial P T) (i : I) : Option T :=
  let st := runTrialBagPhase1 P prep trials i
  batchPhase2 P st ((trials i).decrypt st.provisionalKey)

/-- Each entry of `runTrialBag` equals scalar `XiphosDecap` on that trial. -/
theorem runTrialBag_eq_scalar (P : XiphosPrimitives) (prep : BatchPkePrep P) {I T : Type}
    (trials : I → BatchTrial P T) (i : I) :
    runTrialBag P prep trials i =
      XiphosDecap P (trials i).sk (trials i).ct (trials i).decrypt := by
  unfold runTrialBag runTrialBagPhase1 batchPhase2 XiphosDecap
  exact congrArg DecapTrace.output
    (batchPhase2Trace_eq_xiphosDecapTrace P prep ⟨i, i⟩ (trials i).sk (trials i).ct
      (trials i).decrypt)

/-- **Cross-trial isolation in batch decapsulation.** For any two batches `trials₁` and
`trials₂` that agree at trial `j` (regardless of hits or modifications on any other `i ≠ j`):
1. `runTrialBag` at `j` is completely invariant under all other trials in the batch;
2. With `batchPhase2Checked`, injecting a tagged closure result from any trial `i ≠ j` into
   trial `j`'s Phase-1 state always returns `none`;
3. Even without the `TrialId` check, forcibly feeding trial `i`'s closure result into trial `j`'s
   Phase-1 state returns `some v` if and only if that closure result is `ok d v` and trial `j`'s
   own ciphertext satisfies FO re-encryption under trial `j`'s own secret key and `d`. -/
theorem batch_cross_trial_isolation (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {I T : Type} [DecidableEq I]
    (trials₁ trials₂ : I → BatchTrial P T) (i j : I)
    (h_same_j : trials₁ j = trials₂ j)
    (h_ne : i ≠ j) :
    runTrialBag P prep trials₁ j = runTrialBag P prep trials₂ j ∧
    (∀ res : ClosureResult P.D T,
      batchPhase2Checked P (runTrialBagPhase1 P prep trials₁ j)
        { trialId := ⟨i, i⟩, result := res } = none) ∧
    (∀ v : T,
      let st_i := runTrialBagPhase1 P prep trials₁ i
      let st_j := runTrialBagPhase1 P prep trials₁ j
      batchPhase2 P st_j ((trials₁ i).decrypt st_i.provisionalKey) = some v ↔
        ∃ d : P.D,
          (trials₁ i).decrypt (XiphosProvisionalKey P (trials₁ i).sk (trials₁ i).ct) = .ok d v ∧
          (trials₁ j).ct =
            (XiphosEncap P (XiphosPkeDecrypt P (trials₁ j).sk (trials₁ j).ct)
              (XiphosSkToPk P (trials₁ j).sk d)).ct) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Invariance of trial `j` under changes to other trials `i ≠ j`.
    rw [runTrialBag_eq_scalar, runTrialBag_eq_scalar, h_same_j]
  · -- Identity-checked Phase 2 rejects mismatched `TrialId`.
    intro res
    apply batch_checked_rejects_mispaired_trial
    intro heq
    exact h_ne (congrArg TrialId.keyId heq)
  · -- Even unchecked mispairing still enforces trial `j`'s own FO re-encryption check.
    intro v
    dsimp only
    unfold runTrialBagPhase1
    rw [batchPhase1_provisionalKey, batchPhase2_eq_some_iff]

end Xiphos.Batch
