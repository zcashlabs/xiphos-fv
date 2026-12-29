module

public import Xiphos.Spec

@[expose] public section

/-!
# Xiphos batch decapsulation

Formalizes the three reuse boundaries of batch decapsulation (`docs/draft-str4d-xiphos.md`):
1. `ExpandedSk` (`Xiphos.Spec`): retained per secret key across ciphertexts.
2. `PreparedCt`: cached ciphertext hash and prepared PKE components across secret keys.
3. `TrialPhase1State`: `(randomness, provisionalKey, dummyMatSeed)` bound to `TrialId`, feeding
   `batchPhase2` / `batchPhase2Checked`.

Proves exact trace and output equivalence to scalar `XiphosDecap`, shared Phase-1 invocation
independence, mispaired-trial rejection, and cross-trial isolation.

**Caller obligation (`InvId` freshness):** `batchPhase2Checked` rejects mismatched
`(trialId, invId)` pairs when `inv₁ ≠ inv₂`, but uniqueness/freshness of `InvId` values across
concurrent closure invocations sharing the same `(keyId, ctId)` is a **caller obligation** not
enforced inside Lean.
-/

namespace Xiphos.Batch

open Xiphos.Spec

/-- PKE ciphertext preparation interface for Reuse Boundary 2. -/
structure BatchPkePrep (P : XiphosPrimitives) where
  /-- Prepared representation of ciphertext components. -/ PreparedPkeCt : Type
  /-- Prepares a ciphertext once before scanning secret keys. -/ preparePkeCt : P.Ct → PreparedPkeCt
  /-- Decrypts a prepared ciphertext with `s`. -/
  pkeDecryptPrepared : P.SecVec → PreparedPkeCt → P.Msg
  /-- Prepared decryption agrees identically with scalar `P.pkeDecrypt`. -/
  pkeDecryptPrepared_eq : ∀ s ct, pkeDecryptPrepared s (preparePkeCt ct) = P.pkeDecrypt s ct

/-- Trivial PKE preparation using raw `P.Ct`. -/
def BatchPkePrep.ofPrimitives (P : XiphosPrimitives) : BatchPkePrep P :=
  { PreparedPkeCt := P.Ct, preparePkeCt := id, pkeDecryptPrepared := P.pkeDecrypt
    pkeDecryptPrepared_eq := fun _ _ => rfl }

/-- Reuse Boundary 2: ciphertext with cached hash `H_ct(ct)` and prepared PKE components. -/
structure PreparedCt (P : XiphosPrimitives) (prep : BatchPkePrep P) where
  /-- Exact candidate ciphertext. -/ ct : P.Ct
  /-- Cached ciphertext hash `H_ct(ct)`. -/ cth : P.CtHash
  /-- Prepared PKE ciphertext components. -/ pkeCt : prep.PreparedPkeCt

/-- Computes `PreparedCt` once for `ct`. -/
def prepareCt (P : XiphosPrimitives) (prep : BatchPkePrep P) (ct : P.Ct) : PreparedCt P prep :=
  { ct, cth := P.H_ct ct, pkeCt := prep.preparePkeCt ct }

/-- Explicit `(keyId, ctId)` identity binding a Phase-1 state to its closure results. -/
structure TrialId (KeyId CtId : Type) where
  /-- Secret-key identifier. -/ keyId : KeyId
  /-- Candidate-ciphertext identifier. -/ ctId : CtId
  deriving DecidableEq, Repr

/-- Reuse Boundary 3: per-`(sk, ct)` Phase-1 state reusable across multiple closures. -/
structure TrialPhase1State (P : XiphosPrimitives) (KeyId CtId : Type) where
  /-- Trial identity preventing cross-trial mispairing. -/ trialId : TrialId KeyId CtId
  /-- Expanded secret key (Boundary 1). -/ expSk : ExpandedSk P.SecVec P.Seed
  /-- Candidate ciphertext (Boundary 2). -/ ct : P.Ct
  /-- Cached ciphertext hash `cth` (Boundary 2). -/ cth : P.CtHash
  /-- Recovered PKE message `randomness`. -/ randomness : P.Msg
  /-- Provisional shared secret `H_ss(randomness, cth)`. -/ provisionalKey : P.K
  /-- Fallback matrix seed `H_fb(z, cth)`. -/ dummyMatSeed : P.Seed

/-- Explicit `(trialId, invId)` completion identity binding a closure result to both its
Phase-1 trial `(keyId, ctId)` and its specific closure invocation `invId`.

**Caller obligation:** Callers must assign a fresh, distinct `InvId` to every concurrent closure
invocation sharing the same `TrialId`. Lean proves rejection when `inv₁ ≠ inv₂` but does not
enforce allocator freshness. -/
abbrev CompletionId (KeyId CtId InvId : Type) : Type := TrialId KeyId CtId × InvId

/-- Closure result tagged with the `CompletionId` `(trialId, invId)` whose invocation produced
it. -/
structure TaggedClosureResult (KeyId CtId InvId D T : Type) where
  /-- Completion identity `(trialId, invId)` that produced `result`. -/
  completionId : CompletionId KeyId CtId InvId
  /-- Enclosing closure outcome. -/ result : ClosureResult D T

/-- Phase 1: computes `TrialPhase1State` from `ExpandedSk` and `PreparedCt`. -/
def batchPhase1 (P : XiphosPrimitives) (prep : BatchPkePrep P) {KeyId CtId : Type}
    (tid : TrialId KeyId CtId) (expSk : ExpandedSk P.SecVec P.Seed) (pct : PreparedCt P prep) :
    TrialPhase1State P KeyId CtId :=
  let randomness := prep.pkeDecryptPrepared expSk.s pct.pkeCt
  { trialId := tid, expSk, ct := pct.ct, cth := pct.cth, randomness
    provisionalKey := P.H_ss randomness pct.cth, dummyMatSeed := P.H_fb expSk.z pct.cth }

/-- Phase 2 returning the full `DecapTrace` with unconditional fallback and re-encryption. -/
def batchPhase2Trace (P : XiphosPrimitives) {KeyId CtId T : Type}
    (st : TrialPhase1State P KeyId CtId) (inner : ClosureResult P.D T) : DecapTrace P T :=
  let innerOk := inner.isOk
  let selectedMatSeed := ctSelect innerOk st.expSk.matSeed st.dummyMatSeed
  let selectedDiv := ctSelect innerOk (inner.diversifierOr P.zeroDiv) P.zeroDiv
  let derived := XiphosDerivePublicKey P st.expSk.s selectedMatSeed selectedDiv
  let cprime := P.pkeEncrypt (P.H_fo st.randomness derived.pkh).pkeRand derived.pk st.randomness
  let accept := ctAnd innerOk (ctEq P st.ct cprime)
  let output := match inner with | .ok _ value => if accept then some value else none | .err => none
  { randomness := st.randomness, cth := st.cth, provisionalKey := st.provisionalKey
    dummyMatSeed := st.dummyMatSeed, inner, selectedMatSeed, selectedDiv
    derivedPk := derived, reencCt := cprime, accept, output }

/-- Phase 2 returning `Option T` for one closure invocation on `st`. -/
def batchPhase2 (P : XiphosPrimitives) {KeyId CtId T : Type}
    (st : TrialPhase1State P KeyId CtId) (inner : ClosureResult P.D T) : Option T :=
  (batchPhase2Trace P st inner).output

/-- Identity-checked Phase 2: routes any mismatched `CompletionId` `(trialId, invId)` through
`.err`, preventing both cross-trial mispairing and same-trial cross-invocation substitution
(assuming the caller supplies fresh, distinct `InvId` values per invocation). -/
def batchPhase2Checked (P : XiphosPrimitives) {KeyId CtId InvId T : Type}
    [DecidableEq KeyId] [DecidableEq CtId] [DecidableEq InvId]
    (st : TrialPhase1State P KeyId CtId) (invId : InvId)
    (tagged : TaggedClosureResult KeyId CtId InvId P.D T) :
    Option T :=
  batchPhase2 P st (if tagged.completionId = (st.trialId, invId) then tagged.result else .err)

/-- Full batched decapsulation schedule sharing all three reuse boundaries. -/
def batchDecap (P : XiphosPrimitives) (prep : BatchPkePrep P)
    {KeyId CtId InvId T : Type}
    (keys : KeyId → P.Sk) (cts : CtId → P.Ct)
    (closures : KeyId → CtId → InvId → P.K → ClosureResult P.D T) :
    KeyId → CtId → InvId → Option T :=
  let expSks kid := XiphosExpandSecretKey P (keys kid)
  let prepCts cid := prepareCt P prep (cts cid)
  let phase1 kid cid := batchPhase1 P prep ⟨kid, cid⟩ (expSks kid) (prepCts cid)
  fun kid cid inv =>
    let st := phase1 kid cid
    batchPhase2 P st (closures kid cid inv st.provisionalKey)

/-! ## Scalar equivalence -/

section ScalarAndIsolation

variable (P : XiphosPrimitives) (prep : BatchPkePrep P)

/-- Phase 1 recovers the exact same message as `XiphosPkeDecrypt`. -/
theorem batchPhase1_randomness {KeyId CtId : Type} (tid : TrialId KeyId CtId) (sk : P.Sk)
    (ct : P.Ct) :
    (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)).randomness =
      XiphosPkeDecrypt P sk ct :=
  prep.pkeDecryptPrepared_eq (XiphosExpandSecretKey P sk).s ct

/-- Phase 1 computes the exact same provisional key as `XiphosProvisionalKey`. -/
theorem batchPhase1_provisionalKey {KeyId CtId : Type} (tid : TrialId KeyId CtId) (sk : P.Sk)
    (ct : P.Ct) :
    (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)).provisionalKey =
      XiphosProvisionalKey P sk ct := by
  simp [batchPhase1, prepareCt, XiphosProvisionalKey, XiphosPkeDecrypt, prep.pkeDecryptPrepared_eq]

/-- **Trace-level scalar equivalence.** `batchPhase1` then `batchPhase2Trace` yields the exact
same `DecapTrace` as `XiphosDecapTrace`. -/
theorem batchPhase2Trace_eq_xiphosDecapTrace {KeyId CtId T : Type} (tid : TrialId KeyId CtId)
    (sk : P.Sk) (ct : P.Ct) (decrypt : P.K → ClosureResult P.D T) :
    let st := batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)
    batchPhase2Trace P st (decrypt st.provisionalKey) = XiphosDecapTrace P sk ct decrypt := by
  simp only [batchPhase2Trace, batchPhase1, prepareCt, XiphosDecapTrace, prep.pkeDecryptPrepared_eq]; rfl

/-- **Exact scalar equivalence.** Every trial in `batchDecap` equals scalar `XiphosDecap`. -/
theorem batchDecap_eq_scalar_xiphosDecap {KeyId CtId InvId T : Type}
    (keys : KeyId → P.Sk) (cts : CtId → P.Ct)
    (closures : KeyId → CtId → InvId → P.K → ClosureResult P.D T)
    (kid : KeyId) (cid : CtId) (inv : InvId) :
    batchDecap P prep keys cts closures kid cid inv =
      XiphosDecap P (keys kid) (cts cid) (closures kid cid inv) :=
  congrArg DecapTrace.output
    (batchPhase2Trace_eq_xiphosDecapTrace P prep ⟨kid, cid⟩ (keys kid) (cts cid)
      (closures kid cid inv))

/-! ## Shared Phase-1 independence and cross-trial isolation -/

/-- Exact acceptance characterization for `batchPhase2` on a genuine Phase-1 state. -/
theorem batchPhase2_eq_some_iff {KeyId CtId T : Type} (tid : TrialId KeyId CtId)
    (sk : P.Sk) (ct : P.Ct) (inner : ClosureResult P.D T) (v : T) :
    batchPhase2 P (batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct))
        inner = some v ↔
      ∃ d : P.D,
        inner = .ok d v ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk d)).ct := by
  have hdecap := congrArg DecapTrace.output
    (batchPhase2Trace_eq_xiphosDecapTrace P prep tid sk ct (fun _ => inner))
  change (batchPhase2Trace P _ inner).output = some v ↔ _
  rw [hdecap]; exact xiphosDecap_eq_some_iff P sk ct (fun _ => inner) v

/-- **Shared Phase-1 invocation independence.** One accepting closure cannot validate a second
rejecting closure sharing the same `TrialPhase1State`. -/
theorem batch_shared_phase1_independence {KeyId CtId T : Type} (tid : TrialId KeyId CtId)
    (sk : P.Sk) (ct : P.Ct) (c₁ c₂ : P.K → ClosureResult P.D T)
    (h_c2_reject : XiphosDecap P sk ct c₂ = none) :
    let st := batchPhase1 P prep tid (XiphosExpandSecretKey P sk) (prepareCt P prep ct)
    batchPhase2 P st (c₂ st.provisionalKey) = none ∧
      (∀ v₁ : T, batchPhase2 P st (c₁ st.provisionalKey) = some v₁ →
        batchPhase2 P st (c₂ st.provisionalKey) = none) := by
  have h2 : _ = none := (congrArg DecapTrace.output
    (batchPhase2Trace_eq_xiphosDecapTrace P prep tid sk ct c₂)).trans h_c2_reject
  exact ⟨h2, fun _ _ => h2⟩

/-- **Identity-checked Phase 2 rejects mispaired completions.** Any mismatched
`(trialId, invId)` always yields `none`. -/
theorem batch_checked_rejects_mispaired_trial {KeyId CtId InvId T : Type}
    [DecidableEq KeyId] [DecidableEq CtId] [DecidableEq InvId]
    (st : TrialPhase1State P KeyId CtId) (invId : InvId)
    (tagged : TaggedClosureResult KeyId CtId InvId P.D T)
    (h_ne : tagged.completionId ≠ (st.trialId, invId)) :
    batchPhase2Checked P st invId tagged = none := by
  simp [batchPhase2Checked, batchPhase2, batchPhase2Trace, h_ne]

/-- **Identity-checked Phase 2 rejects cross-invocation substitution.** Two closure invocations
sharing the same `(keyId, ctId)` trial identity cannot substitute results when `inv₁ ≠ inv₂`. -/
theorem batch_checked_rejects_wrong_invocation {KeyId CtId InvId T : Type}
    [DecidableEq KeyId] [DecidableEq CtId] [DecidableEq InvId]
    (st : TrialPhase1State P KeyId CtId) (inv₁ inv₂ : InvId) (res : ClosureResult P.D T)
    (h_ne : inv₁ ≠ inv₂) :
    batchPhase2Checked P st inv₂ { completionId := (st.trialId, inv₁), result := res } = none :=
  batch_checked_rejects_mispaired_trial P st inv₂ _ fun h => h_ne (congrArg Prod.snd h)

/-- When `tagged.completionId` matches `(st.trialId, invId)`, `batchPhase2Checked` agrees with
`batchPhase2`. -/
theorem batch_checked_matched_eq_batchPhase2 {KeyId CtId InvId T : Type}
    [DecidableEq KeyId] [DecidableEq CtId] [DecidableEq InvId]
    (st : TrialPhase1State P KeyId CtId) (invId : InvId) (res : ClosureResult P.D T) :
    batchPhase2Checked P st invId { completionId := (st.trialId, invId), result := res } =
      batchPhase2 P st res := by
  simp [batchPhase2Checked]

/-- Self-contained single trial `(sk, ct, decrypt)` in an indexed batch. -/
structure BatchTrial (T : Type) where
  /-- Secret key for this trial. -/ sk : P.Sk
  /-- Candidate ciphertext for this trial. -/ ct : P.Ct
  /-- Enclosing decryption closure for this trial. -/ decrypt : P.K → ClosureResult P.D T

/-- Runs Phase 1 for trial `i` in an indexed trial bag. -/
def runTrialBagPhase1 {I T : Type} (trials : I → BatchTrial P T) (i : I) :
    TrialPhase1State P I I :=
  batchPhase1 P prep ⟨i, i⟩ (XiphosExpandSecretKey P (trials i).sk) (prepareCt P prep (trials i).ct)

/-- Final batch output for trial `i` in an indexed trial bag. -/
def runTrialBag {I T : Type} (trials : I → BatchTrial P T) (i : I) : Option T :=
  let st := runTrialBagPhase1 P prep trials i
  batchPhase2 P st ((trials i).decrypt st.provisionalKey)

/-- Each entry of `runTrialBag` equals scalar `XiphosDecap` on that trial. -/
theorem runTrialBag_eq_scalar {I T : Type} (trials : I → BatchTrial P T) (i : I) :
    runTrialBag P prep trials i =
      XiphosDecap P (trials i).sk (trials i).ct (trials i).decrypt :=
  congrArg DecapTrace.output
    (batchPhase2Trace_eq_xiphosDecapTrace P prep ⟨i, i⟩ (trials i).sk (trials i).ct
      (trials i).decrypt)

/-- **Cross-trial isolation.** Changes to other trials leave trial `j` unchanged, checked Phase 2
rejects any result from `i ≠ j` (regardless of `InvId`), and even unchecked mispairing still
enforces trial `j`'s own FO re-encryption check. -/
theorem batch_cross_trial_isolation {I InvId T : Type} [DecidableEq I] [DecidableEq InvId]
    (trials₁ trials₂ : I → BatchTrial P T) (i j : I)
    (h_same_j : trials₁ j = trials₂ j) (h_ne : i ≠ j) :
    runTrialBag P prep trials₁ j = runTrialBag P prep trials₂ j ∧
    (∀ (inv₁ inv₂ : InvId) (res : ClosureResult P.D T),
      batchPhase2Checked P (runTrialBagPhase1 P prep trials₁ j) inv₂
        { completionId := (⟨i, i⟩, inv₁), result := res } = none) ∧
    (∀ v : T,
      let st_i := runTrialBagPhase1 P prep trials₁ i
      let st_j := runTrialBagPhase1 P prep trials₁ j
      batchPhase2 P st_j ((trials₁ i).decrypt st_i.provisionalKey) = some v ↔
        ∃ d : P.D,
          (trials₁ i).decrypt (XiphosProvisionalKey P (trials₁ i).sk (trials₁ i).ct) = .ok d v ∧
          (trials₁ j).ct =
            (XiphosEncap P (XiphosPkeDecrypt P (trials₁ j).sk (trials₁ j).ct)
              (XiphosSkToPk P (trials₁ j).sk d)).ct) :=
  ⟨by rw [runTrialBag_eq_scalar, runTrialBag_eq_scalar, h_same_j],
   fun _ inv₂ res => batch_checked_rejects_mispaired_trial P _ inv₂ _
     (fun h => h_ne (congrArg (fun c => c.1.keyId) h)),
   fun v => by dsimp only [runTrialBagPhase1]; rw [batchPhase1_provisionalKey, batchPhase2_eq_some_iff]⟩

end ScalarAndIsolation

end Xiphos.Batch
