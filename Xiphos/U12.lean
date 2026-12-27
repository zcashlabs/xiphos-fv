module

public import Xiphos.Spec

@[expose] public section

/-!
# U-12 deferred note-check reordering

This module formalizes the Berik U-12 deferred note-check order
(`ref/xiphos-zcash-prototype/FINDINGS.md`, U-12, and `crates/xiphos-zcash/src/deferred.rs`) and
compares it with the pre-validation order drafted in `docs/draft-str4d-full-pq-privacy.md`.

## The two orders

* `DraftedOrderDecap`: the Xiphos closure performs KDF, `aeadDecrypt`, diversifier extraction,
  AND all classical note checks (`checkNote`) before Xiphos runs the FO re-encryption check.
* `DeferredOrderStage1` / `DeferredOrderStage2` / `DeferredOrderDecap` (U-12):
  * Stage 1 passes only KDF, `aeadDecrypt`, and fixed-offset diversifier extraction
    (`extractDiv`) into `XiphosDecap`, producing `botStage1` or `okStage1 pt`.
  * Stage 2 runs `checkNote pt` only after Stage 1 accepted, yielding `botStage2` or `note n`.

The observable 3-outcome oracle type `U12Outcome` distinguishes `botStage1`, `botStage2`, and
`note n`; `U12Outcome.toResult` projects it to the final wallet output `Option Note`.

## Main results

* `deferredOrder_toResult_eq_draftedOrder`: unconditional functional equivalence — the final
  `Option Note` output of `DeferredOrderDecap` equals `DraftedOrderDecap` on all inputs
  (honest, malformed, wrong diversifier, and invalid note).
* `deferredOrder_stage2_iff_fo_valid` and `deferredOrder_stage2_implies_fo_valid`: Stage 2 is
  reached (`botStage2` or `note`) if and only if AEAD decryption succeeded AND Xiphos FO
  re-encryption accepted `ct` under the recovered diversifier `extractDiv pt`.
* `deferredOrder_botStage1_on_fo_reject`: every F-02 / F-04 ciphertext where AEAD succeeds but
  FO re-encryption fails terminates at `botStage1` without ever invoking `checkNote`.
* `deferredOrder_botStage2_iff`: exact characterization of `botStage2` (AEAD succeeded, FO
  re-encryption accepted, and `checkNote` rejected).

## Scope and boundaries

This module proves deterministic functional equivalence and the exact Stage-1 FO validity
invariant. Cryptographic security against an adversary observing the `botStage2` vs `botStage1`
distinction (zero-`s` leakage in the ROM) is formalized separately in `Xiphos.Security`.
-/

namespace Xiphos.U12

open Xiphos.Spec

/-- Enclosing note-encryption layer attached to a Xiphos KEM instance `P`, mirroring the hybrid
note decryption closure in `docs/draft-str4d-full-pq-privacy.md` and `deferred.rs`. The
classical ECDH shared secret and public transaction context (e.g. `ephemeralKey`, `nf_old`,
`cm*`) are fixed parameters of `kdf` and `checkNote`. -/
structure NoteLayer (P : XiphosPrimitives) where
  /-- Decrypted note plaintext bytes (`564` bytes in Ironwood). -/
  Plaintext : Type
  /-- Validated note and memo output (`DecryptedNote` in `note_encryption.rs`). -/
  Note : Type
  /-- Authenticated note ciphertext (`C^enc`). -/
  EncCt : Type
  /-- Derived symmetric note key (`K^enc`). -/
  SymKey : Type
  /-- Hybrid KDF mapping the provisional Xiphos key `ss^X` to `K^enc`. -/
  kdf : P.K → SymKey
  /-- Authenticated decryption `Sym.Decrypt_{K^enc}(C^enc)` (`sym_decrypt_select` in U-12). -/
  aeadDecrypt : SymKey → EncCt → Option Plaintext
  /-- Fixed-offset diversifier slice from a decrypted plaintext (`plaintext[1..12]`). -/
  extractDiv : Plaintext → P.D
  /-- Classical note checks (lead byte, `pk_d`, `epk`, commitment `cm*`, F:354-370). -/
  checkNote : Plaintext → Option Note

/-- Outcome of U-12 Stage 1 (`decap_note` in `deferred.rs`): either rejected before releasing
plaintext (`botStage1`), or accepted with a plaintext whose `ct^X` passed Xiphos FO validation
(`okStage1`). -/
inductive Stage1Outcome (Plaintext : Type) where
  /-- Either AEAD decryption failed or Xiphos FO re-encryption rejected `ct`. -/
  | botStage1
  /-- Both AEAD decryption and Xiphos FO re-encryption succeeded, releasing `pt` to Stage 2. -/
  | okStage1 (pt : Plaintext)
  deriving DecidableEq, Repr

/-- Observable 3-outcome oracle type for Berik U-12 deferred note decryption:
`botStage1` (constant-time AEAD + Xiphos FO rejection), `botStage2` (Stage 1 accepted, then
non-constant-time Stage 2 `checkNote` rejected), or `note value` (full acceptance). -/
inductive U12Outcome (T : Type) where
  /-- Rejected in Stage 1 (AEAD failure or Xiphos FO re-encryption failure). -/
  | botStage1
  /-- Passed Stage 1 (valid AEAD and valid Xiphos FO re-encryption), rejected by `checkNote`. -/
  | botStage2
  /-- Passed both Stage 1 and Stage 2, releasing the validated note. -/
  | note (value : T)
  deriving DecidableEq, Repr

namespace U12Outcome

/-- Projects the 3-outcome U-12 observable to the final caller-visible `Option T` result,
collapsing both failure stages to `none`. -/
def toResult {T : Type} : U12Outcome T → Option T
  | .botStage1 => none
  | .botStage2 => none
  | .note value => some value

/-- Boolean indicator of whether execution entered Stage 2 (`checkNote`), i.e., the outcome is
`botStage2` or `note`. -/
def reachedStage2 {T : Type} : U12Outcome T → Bool
  | .botStage1 => false
  | .botStage2 => true
  | .note _ => true

/-- `reachedStage2 = true` is equivalent to the outcome not being `botStage1`. -/
theorem reachedStage2_iff_ne_botStage1 {T : Type} (o : U12Outcome T) :
    o.reachedStage2 = true ↔ o ≠ .botStage1 := by
  cases o <;> simp [reachedStage2]

end U12Outcome

/-! ## Drafted order vs. U-12 deferred order -/

/-- Enclosing closure in the drafted pre-validation order (`docs/draft-str4d-full-pq-privacy.md`
and `HybridIvk::try_decrypt`): runs KDF, AEAD decryption, AND `checkNote` inside the closure
before Xiphos FO re-encryption validation. -/
def draftedClosure (P : XiphosPrimitives) (L : NoteLayer P) (cEnc : L.EncCt) :
    P.K → ClosureResult P.D L.Note :=
  fun k =>
    match L.aeadDecrypt (L.kdf k) cEnc with
    | none => .err
    | some pt =>
      match L.checkNote pt with
      | none => .err
      | some n => .ok (L.extractDiv pt) n

/-- Drafted-order hybrid note decapsulation: invokes `XiphosDecap` with `draftedClosure`. -/
def DraftedOrderDecap (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : Option L.Note :=
  XiphosDecap P sk ct (draftedClosure P L cEnc)

/-- Enclosing closure in the U-12 deferred order (`deferred.rs`): runs ONLY KDF, constant-time
selecting AEAD decryption, and fixed-offset diversifier extraction, returning the raw plaintext
as the candidate value without invoking `checkNote`. -/
def deferredStage1Closure (P : XiphosPrimitives) (L : NoteLayer P) (cEnc : L.EncCt) :
    P.K → ClosureResult P.D L.Plaintext :=
  fun k =>
    match L.aeadDecrypt (L.kdf k) cEnc with
    | none => .err
    | some pt => .ok (L.extractDiv pt) pt

/-- Stage 1 of U-12 deferred decapsulation (`HybridIvk::decap_note` in `deferred.rs`): runs
`XiphosDecap` with `deferredStage1Closure`, releasing `okStage1 pt` only after both AEAD
decryption and Xiphos FO re-encryption succeed. -/
def DeferredOrderStage1 (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : Stage1Outcome L.Plaintext :=
  match XiphosDecap P sk ct (deferredStage1Closure P L cEnc) with
  | none => .botStage1
  | some pt => .okStage1 pt

/-- Stage 2 of U-12 deferred decapsulation (`AcceptedPlaintext::check_note` in `deferred.rs`):
invokes `checkNote` only when Stage 1 returned `okStage1 pt`. -/
def DeferredOrderStage2 (P : XiphosPrimitives) (L : NoteLayer P)
    (s1 : Stage1Outcome L.Plaintext) : U12Outcome L.Note :=
  match s1 with
  | .botStage1 => .botStage1
  | .okStage1 pt =>
    match L.checkNote pt with
    | none => .botStage2
    | some n => .note n

/-- Full U-12 deferred note decapsulation (`HybridIvk::try_decrypt_deferred` in `deferred.rs`),
preserving the 3-outcome observable `U12Outcome L.Note`. -/
def DeferredOrderDecap (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : U12Outcome L.Note :=
  DeferredOrderStage2 P L (DeferredOrderStage1 P L sk ct cEnc)

/-! ## Equivalence and Stage-1 validity theorems -/

/-- Stage 1 returns `okStage1 pt` if and only if AEAD decryption on the provisional key succeeds
with `pt` AND `ct` matches the FO re-encryption under `XiphosSkToPk P sk (L.extractDiv pt)`. -/
theorem deferredOrderStage1_eq_ok_iff (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext) :
    DeferredOrderStage1 P L sk ct cEnc = .okStage1 pt ↔
      L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
      ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
  unfold DeferredOrderStage1
  cases h : XiphosDecap P sk ct (deferredStage1Closure P L cEnc) with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro haead hct
    have hsome : XiphosDecap P sk ct (deferredStage1Closure P L cEnc) = some pt := by
      rw [xiphosDecap_eq_some_iff]
      refine ⟨L.extractDiv pt, ?_, hct⟩
      simp [deferredStage1Closure, haead]
    rw [h] at hsome
    cases hsome
  | some pt' =>
    simp only [Stage1Outcome.okStage1.injEq]
    rw [xiphosDecap_eq_some_iff] at h
    rcases h with ⟨d, hcl, hct⟩
    unfold deferredStage1Closure at hcl
    cases haead : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc with
    | none =>
      rw [haead] at hcl
      cases hcl
    | some pt'' =>
      rw [haead] at hcl
      cases hcl
      constructor
      · intro heq
        subst heq
        exact ⟨rfl, hct⟩
      · rintro ⟨hpt, _⟩
        exact Option.some.inj hpt

/-- **Exact Stage-1 validity characterization.** `DeferredOrderDecap` reaches Stage 2
(`botStage2` or `note`) if and only if AEAD decryption succeeded with some plaintext `pt` AND
Xiphos FO re-encryption accepted `ct` under `XiphosSkToPk P sk (L.extractDiv pt)`. -/
theorem deferredOrder_stage2_iff_fo_valid (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) :
    (DeferredOrderDecap P L sk ct cEnc).reachedStage2 = true ↔
      ∃ pt : L.Plaintext,
        L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
          (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
  unfold DeferredOrderDecap DeferredOrderStage2
  cases hs1 : DeferredOrderStage1 P L sk ct cEnc with
  | botStage1 =>
    simp only [U12Outcome.reachedStage2, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro pt haead hct
    have hok : DeferredOrderStage1 P L sk ct cEnc = .okStage1 pt :=
      (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mpr ⟨haead, hct⟩
    rw [hs1] at hok
    cases hok
  | okStage1 pt =>
    have hvalid := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mp hs1
    dsimp only
    cases hchk : L.checkNote pt with
    | none =>
      simp only [U12Outcome.reachedStage2, true_iff]
      exact ⟨pt, hvalid⟩
    | some n =>
      simp only [U12Outcome.reachedStage2, true_iff]
      exact ⟨pt, hvalid⟩

/-- **Stage-1 validity invariant.** Whenever `DeferredOrderDecap` reaches Stage 2 (`botStage2`
or `note`), both AEAD decryption succeeded with some `pt` and the Xiphos FO re-encryption check
accepted `ct` under `L.extractDiv pt`. -/
theorem deferredOrder_stage2_implies_fo_valid (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt)
    (h_stage2 : (DeferredOrderDecap P L sk ct cEnc).reachedStage2 = true) :
    ∃ pt : L.Plaintext,
      L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
      ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (L.extractDiv pt))).ct :=
  (deferredOrder_stage2_iff_fo_valid P L sk ct cEnc).mp h_stage2

/-- **FO-invalid ciphertexts never reach Stage 2 (F-02 and F-04).** If AEAD decryption produces
`pt` whose diversifier fails Xiphos FO re-encryption, `DeferredOrderDecap` returns `botStage1`
and `checkNote` is never executed — even if `checkNote pt` would have succeeded. -/
theorem deferredOrder_botStage1_on_fo_reject (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext)
    (h_aead : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct)
      (XiphosSkToPk P sk (L.extractDiv pt))).ct) :
    DeferredOrderDecap P L sk ct cEnc = .botStage1 := by
  by_contra hnot
  have hs2 : (DeferredOrderDecap P L sk ct cEnc).reachedStage2 = true :=
    (U12Outcome.reachedStage2_iff_ne_botStage1 _).mpr hnot
  rcases deferredOrder_stage2_implies_fo_valid P L sk ct cEnc hs2 with ⟨pt', haead', hct'⟩
  rw [h_aead] at haead'
  cases haead'
  exact h_ne hct'

/-- **Exact characterization of `botStage2`.** `DeferredOrderDecap` produces `botStage2` if and
only if AEAD decryption succeeded with some `pt`, Xiphos FO re-encryption accepted `ct` under
`L.extractDiv pt`, and Stage 2 `checkNote pt` returned `none`. -/
theorem deferredOrder_botStage2_iff (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) :
    DeferredOrderDecap P L sk ct cEnc = .botStage2 ↔
      ∃ pt : L.Plaintext,
        L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
          (XiphosSkToPk P sk (L.extractDiv pt))).ct ∧
        L.checkNote pt = none := by
  unfold DeferredOrderDecap DeferredOrderStage2
  cases hs1 : DeferredOrderStage1 P L sk ct cEnc with
  | botStage1 =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro pt haead hct _
    have hok := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mpr ⟨haead, hct⟩
    rw [hs1] at hok
    cases hok
  | okStage1 pt =>
    have hvalid := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mp hs1
    dsimp only
    cases hchk : L.checkNote pt with
    | none =>
      simp only [true_iff]
      exact ⟨pt, hvalid.1, hvalid.2, hchk⟩
    | some n =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro pt' haead' _ hchk'
      rw [hvalid.1] at haead'
      cases haead'
      rw [hchk] at hchk'
      cases hchk'

/-- **Exact characterization of `DraftedOrderDecap`.** The drafted pre-validation order returns
`some n` if and only if AEAD decryption returns `some pt`, `checkNote pt = some n`, and `ct`
matches the FO re-encryption under `L.extractDiv pt`. -/
theorem draftedOrder_eq_some_iff (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (n : L.Note) :
    DraftedOrderDecap P L sk ct cEnc = some n ↔
      ∃ pt : L.Plaintext,
        L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
        L.checkNote pt = some n ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
          (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
  unfold DraftedOrderDecap
  rw [xiphosDecap_eq_some_iff]
  unfold draftedClosure
  cases haead : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc with
  | none =>
    simp
  | some pt =>
    dsimp only
    cases hchk : L.checkNote pt with
    | none =>
      simp [hchk]
    | some n' =>
      simp only [ClosureResult.ok.injEq, Option.some.injEq]
      constructor
      · rintro ⟨d, ⟨hd, hn⟩, hct⟩
        subst hd
        subst hn
        exact ⟨pt, rfl, hchk, hct⟩
      · rintro ⟨pt', hpt, hn, hct⟩
        cases hpt
        rw [hchk] at hn
        cases hn
        exact ⟨L.extractDiv pt, ⟨rfl, rfl⟩, hct⟩

/-- **Exact characterization of `DeferredOrderDecap` projected via `toResult`.** The final
observable result is `some n` under the exact same conditions as `DraftedOrderDecap`. -/
theorem deferredOrder_toResult_eq_some_iff (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (n : L.Note) :
    (DeferredOrderDecap P L sk ct cEnc).toResult = some n ↔
      ∃ pt : L.Plaintext,
        L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
        L.checkNote pt = some n ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
          (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
  unfold DeferredOrderDecap DeferredOrderStage2
  cases hs1 : DeferredOrderStage1 P L sk ct cEnc with
  | botStage1 =>
    simp only [U12Outcome.toResult, reduceCtorEq, false_iff, not_exists, not_and]
    intro pt haead _ hct
    have hok := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mpr ⟨haead, hct⟩
    rw [hs1] at hok
    cases hok
  | okStage1 pt =>
    have hvalid := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mp hs1
    dsimp only
    cases hchk : L.checkNote pt with
    | none =>
      simp only [U12Outcome.toResult, reduceCtorEq, false_iff, not_exists, not_and]
      intro pt' haead' hchk' _
      rw [hvalid.1] at haead'
      cases haead'
      rw [hchk] at hchk'
      cases hchk'
    | some n' =>
      simp only [U12Outcome.toResult, Option.some.injEq]
      constructor
      · intro hn
        subst hn
        exact ⟨pt, hvalid.1, hchk, hvalid.2⟩
      · rintro ⟨pt', haead', hchk', _⟩
        rw [hvalid.1] at haead'
        cases haead'
        rw [hchk] at hchk'
        exact Option.some.inj hchk'

/-- **Unconditional functional equivalence of Berik U-12 and the drafted order.** On every input
`(sk, ct, cEnc)` — honest, malformed, wrong diversifier, or invalid note — projecting
`DeferredOrderDecap` through `U12Outcome.toResult` produces the exact same `Option Note` as
`DraftedOrderDecap`. -/
theorem deferredOrder_toResult_eq_draftedOrder (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) :
    (DeferredOrderDecap P L sk ct cEnc).toResult = DraftedOrderDecap P L sk ct cEnc := by
  cases hdef : (DeferredOrderDecap P L sk ct cEnc).toResult with
  | some n =>
    have hiff := (deferredOrder_toResult_eq_some_iff P L sk ct cEnc n).mp hdef
    exact ((draftedOrder_eq_some_iff P L sk ct cEnc n).mpr hiff).symm
  | none =>
    cases hdraft : DraftedOrderDecap P L sk ct cEnc with
    | none => rfl
    | some n =>
      have hiff := (draftedOrder_eq_some_iff P L sk ct cEnc n).mp hdraft
      have hsome := (deferredOrder_toResult_eq_some_iff P L sk ct cEnc n).mpr hiff
      rw [hdef] at hsome
      cases hsome

/-- Equivalence when the drafted order reads the diversifier from the parsed note via a function
`noteDiv : L.Note → P.D` that agrees with `L.extractDiv` on every accepted plaintext. -/
theorem deferredOrder_toResult_eq_draftedOrder_noteDiv (P : XiphosPrimitives) (L : NoteLayer P)
    (noteDiv : L.Note → P.D)
    (h_div : ∀ pt n, L.checkNote pt = some n → noteDiv n = L.extractDiv pt)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) :
    (DeferredOrderDecap P L sk ct cEnc).toResult =
      XiphosDecap P sk ct (fun k =>
        match L.aeadDecrypt (L.kdf k) cEnc with
        | none => .err
        | some pt =>
          match L.checkNote pt with
          | none => .err
          | some n => .ok (noteDiv n) n) := by
  rw [deferredOrder_toResult_eq_draftedOrder]
  unfold DraftedOrderDecap
  have hfn : draftedClosure P L cEnc = fun k =>
      match L.aeadDecrypt (L.kdf k) cEnc with
      | none => .err
      | some pt =>
        match L.checkNote pt with
        | none => .err
        | some n => .ok (noteDiv n) n := by
    funext k
    unfold draftedClosure
    cases L.aeadDecrypt (L.kdf k) cEnc with
    | none => rfl
    | some pt =>
      dsimp only
      cases hchk : L.checkNote pt with
      | none => rfl
      | some n =>
        dsimp only
        rw [h_div pt n hchk]
  rw [hfn]

end Xiphos.U12
