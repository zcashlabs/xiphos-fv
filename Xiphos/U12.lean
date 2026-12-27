module

public import Xiphos.Spec

@[expose] public section

/-!
# U-12 deferred note-check reordering

Formalizes the Berik U-12 deferred note-check order (`FINDINGS.md`, U-12; `deferred.rs`) against
the drafted pre-validation order (`docs/draft-str4d-full-pq-privacy.md`). Proves unconditional
functional equivalence under `U12Outcome.toResult`, the exact Stage-1 FO validity invariant,
rejection of FO-invalid ciphertexts at `botStage1` (before `checkNote`), and the exact
characterization of `botStage2`.
-/

namespace Xiphos.U12

open Xiphos.Spec

/-- Enclosing note-encryption layer attached to a Xiphos KEM instance `P`. -/
structure NoteLayer (P : XiphosPrimitives) where
  /-- Decrypted note plaintext bytes. -/ Plaintext : Type
  /-- Validated note and memo output. -/ Note : Type
  /-- Authenticated note ciphertext (`C^enc`). -/ EncCt : Type
  /-- Derived symmetric note key (`K^enc`). -/ SymKey : Type
  /-- Hybrid KDF mapping provisional `ss^X` to `K^enc`. -/ kdf : P.K → SymKey
  /-- Authenticated decryption `Sym.Decrypt_{K^enc}(C^enc)`. -/
  aeadDecrypt : SymKey → EncCt → Option Plaintext
  /-- Fixed-offset diversifier slice from a decrypted plaintext. -/ extractDiv : Plaintext → P.D
  /-- Classical note checks (lead byte, `pk_d`, `epk`, `cm*`). -/ checkNote : Plaintext → Option Note

/-- Outcome of U-12 Stage 1 (`decap_note`): rejected before releasing plaintext or accepted. -/
inductive Stage1Outcome (Plaintext : Type) where
  /-- AEAD or Xiphos FO re-encryption failed. -/ | botStage1
  /-- Both AEAD and Xiphos FO re-encryption succeeded. -/ | okStage1 (pt : Plaintext)
  deriving DecidableEq, Repr

/-- Observable 3-outcome U-12 oracle type (`botStage1`, `botStage2`, or `note value`). -/
inductive U12Outcome (T : Type) where
  /-- Rejected in Stage 1 (AEAD or FO re-encryption). -/ | botStage1
  /-- Passed Stage 1, rejected in Stage 2 (`checkNote`). -/ | botStage2
  /-- Passed both stages, releasing the note. -/ | note (value : T)
  deriving DecidableEq, Repr

namespace U12Outcome

/-- Projects the 3-outcome U-12 observable to the caller-visible `Option T`. -/
def toResult {T : Type} : U12Outcome T → Option T
  | .botStage1 | .botStage2 => none
  | .note value => some value

/-- `true` iff execution entered Stage 2 (`botStage2` or `note`). -/
def reachedStage2 {T : Type} : U12Outcome T → Bool
  | .botStage1 => false
  | .botStage2 | .note _ => true

/-- `reachedStage2 = true` holds iff the outcome is not `botStage1`. -/
theorem reachedStage2_iff_ne_botStage1 {T : Type} (o : U12Outcome T) :
    o.reachedStage2 = true ↔ o ≠ .botStage1 := by cases o <;> simp [reachedStage2]

end U12Outcome

/-! ## Drafted order vs. U-12 deferred order -/

/-- Drafted closure: runs KDF, AEAD, and `checkNote` before Xiphos FO validation. -/
def draftedClosure (P : XiphosPrimitives) (L : NoteLayer P) (cEnc : L.EncCt) :
    P.K → ClosureResult P.D L.Note := fun k =>
  match L.aeadDecrypt (L.kdf k) cEnc with
  | none => .err
  | some pt => match L.checkNote pt with | none => .err | some n => .ok (L.extractDiv pt) n

/-- Drafted-order hybrid note decapsulation. -/
def DraftedOrderDecap (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : Option L.Note :=
  XiphosDecap P sk ct (draftedClosure P L cEnc)

/-- U-12 Stage-1 closure: runs only KDF, AEAD, and fixed-offset diversifier extraction. -/
def deferredStage1Closure (P : XiphosPrimitives) (L : NoteLayer P) (cEnc : L.EncCt) :
    P.K → ClosureResult P.D L.Plaintext := fun k =>
  match L.aeadDecrypt (L.kdf k) cEnc with
  | none => .err
  | some pt => .ok (L.extractDiv pt) pt

/-- U-12 Stage 1 (`decap_note`): releases `okStage1 pt` only after AEAD and FO succeed. -/
def DeferredOrderStage1 (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : Stage1Outcome L.Plaintext :=
  match XiphosDecap P sk ct (deferredStage1Closure P L cEnc) with
  | none => .botStage1
  | some pt => .okStage1 pt

/-- U-12 Stage 2 (`check_note`): runs `checkNote` only when Stage 1 returned `okStage1 pt`. -/
def DeferredOrderStage2 (P : XiphosPrimitives) (L : NoteLayer P)
    (s1 : Stage1Outcome L.Plaintext) : U12Outcome L.Note :=
  match s1 with
  | .botStage1 => .botStage1
  | .okStage1 pt => match L.checkNote pt with | none => .botStage2 | some n => .note n

/-- Full U-12 deferred note decapsulation preserving the 3-outcome observable. -/
def DeferredOrderDecap (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) : U12Outcome L.Note :=
  DeferredOrderStage2 P L (DeferredOrderStage1 P L sk ct cEnc)

/-! ## Equivalence and Stage-1 validity theorems -/

/-- Exact characterization of Stage-1 acceptance (`okStage1 pt`). -/
theorem deferredOrderStage1_eq_ok_iff (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext) :
    DeferredOrderStage1 P L sk ct cEnc = .okStage1 pt ↔
      L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
      ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
  have hdecap : XiphosDecap P sk ct (deferredStage1Closure P L cEnc) = some pt ↔
      L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
      ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
    rw [xiphosDecap_eq_some_iff]
    cases ha : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc with
    | none => simp [deferredStage1Closure, ha]
    | some val =>
      simp only [deferredStage1Closure, ha, ClosureResult.ok.injEq, Option.some.injEq]
      exact ⟨fun ⟨d, ⟨hd, hv⟩, hct⟩ => ⟨hv, by subst hd; subst hv; exact hct⟩,
        fun ⟨hv, hct⟩ => ⟨L.extractDiv pt, ⟨by subst hv; rfl, hv⟩, hct⟩⟩
  unfold DeferredOrderStage1
  cases h : XiphosDecap P sk ct (deferredStage1Closure P L cEnc) with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hr; rw [← hdecap] at hr; simp [h] at hr
  | some pt' =>
    rw [← hdecap, h]; simp [eq_comm]

/-- Outcome of `DeferredOrderDecap` in terms of AEAD, FO validity, and `checkNote`. -/
private theorem deferredOrder_eq_some_of_okStage1 (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext)
    (h : DeferredOrderStage1 P L sk ct cEnc = .okStage1 pt) :
    L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
      ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (L.extractDiv pt))).ct :=
  (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mp h

/-- **Exact Stage-1 validity characterization.** Stage 2 is reached iff AEAD succeeded with `pt`
and FO re-encryption accepted `ct` under `L.extractDiv pt`. -/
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
    refine ⟨by simp [U12Outcome.reachedStage2], fun ⟨pt, hr⟩ => ?_⟩
    have hok := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mpr hr; simp [hs1] at hok
  | okStage1 pt =>
    dsimp only; cases L.checkNote pt <;>
      exact iff_of_true rfl ⟨pt, deferredOrder_eq_some_of_okStage1 P L sk ct cEnc pt hs1⟩

/-- **Stage-1 validity invariant.** Reaching Stage 2 implies AEAD and FO re-encryption succeeded. -/
theorem deferredOrder_stage2_implies_fo_valid (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt)
    (h_stage2 : (DeferredOrderDecap P L sk ct cEnc).reachedStage2 = true) :
    ∃ pt : L.Plaintext,
      L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
      ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (L.extractDiv pt))).ct :=
  (deferredOrder_stage2_iff_fo_valid P L sk ct cEnc).mp h_stage2

/-- **FO-invalid ciphertexts terminate at `botStage1` (F-02 and F-04).** `checkNote` never runs. -/
theorem deferredOrder_botStage1_on_fo_reject (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (pt : L.Plaintext)
    (h_aead : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt)
    (h_ne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct)
      (XiphosSkToPk P sk (L.extractDiv pt))).ct) :
    DeferredOrderDecap P L sk ct cEnc = .botStage1 := by
  by_contra hnot
  rcases deferredOrder_stage2_implies_fo_valid P L sk ct cEnc
      ((U12Outcome.reachedStage2_iff_ne_botStage1 _).mpr hnot) with ⟨_, ha', hct'⟩
  rw [h_aead] at ha'; cases ha'; exact h_ne hct'

/-- **Exact characterization of `botStage2`.** AEAD and FO succeeded, and `checkNote` rejected. -/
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
    refine ⟨by simp, fun ⟨pt, ha, hct, _⟩ => ?_⟩
    have hok := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mpr ⟨ha, hct⟩; simp [hs1] at hok
  | okStage1 pt =>
    have hv := deferredOrder_eq_some_of_okStage1 P L sk ct cEnc pt hs1
    dsimp only; cases hc : L.checkNote pt with
    | none => exact iff_of_true rfl ⟨pt, hv.1, hv.2, hc⟩
    | some _ => exact ⟨by simp, fun ⟨_, ha, _, hc'⟩ => by rw [hv.1] at ha; cases ha; simp [hc] at hc'⟩

/-- **Exact characterization of `DraftedOrderDecap`.** -/
theorem draftedOrder_eq_some_iff (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) (n : L.Note) :
    DraftedOrderDecap P L sk ct cEnc = some n ↔
      ∃ pt : L.Plaintext,
        L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc = some pt ∧
        L.checkNote pt = some n ∧
        ct = (XiphosEncap P (XiphosPkeDecrypt P sk ct)
          (XiphosSkToPk P sk (L.extractDiv pt))).ct := by
  unfold DraftedOrderDecap; rw [xiphosDecap_eq_some_iff]; unfold draftedClosure
  cases ha : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sk ct)) cEnc with
  | none => simp
  | some pt => cases hc : L.checkNote pt <;> simp [hc]

/-- **Exact characterization of `(DeferredOrderDecap ...).toResult`.** -/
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
    refine ⟨by simp [U12Outcome.toResult], fun ⟨pt, ha, _, hct⟩ => ?_⟩
    have hok := (deferredOrderStage1_eq_ok_iff P L sk ct cEnc pt).mpr ⟨ha, hct⟩; simp [hs1] at hok
  | okStage1 pt =>
    have hv := deferredOrder_eq_some_of_okStage1 P L sk ct cEnc pt hs1
    dsimp only; cases hc : L.checkNote pt with
    | none => exact ⟨by simp [U12Outcome.toResult],
        fun ⟨_, ha, hc', _⟩ => by rw [hv.1] at ha; cases ha; simp [hc] at hc'⟩
    | some n' => exact ⟨fun h => (Option.some.inj h) ▸ ⟨pt, hv.1, hc, hv.2⟩,
        fun ⟨_, ha, hc', _⟩ => by rw [hv.1] at ha; cases ha; rw [hc] at hc'; exact hc'⟩

/-- **Unconditional functional equivalence of U-12 and the drafted order.** -/
theorem deferredOrder_toResult_eq_draftedOrder (P : XiphosPrimitives) (L : NoteLayer P)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) :
    (DeferredOrderDecap P L sk ct cEnc).toResult = DraftedOrderDecap P L sk ct cEnc :=
  Option.ext fun n =>
    (deferredOrder_toResult_eq_some_iff P L sk ct cEnc n).trans
      (draftedOrder_eq_some_iff P L sk ct cEnc n).symm

/-- Equivalence when the drafted order reads the diversifier from `noteDiv n = L.extractDiv pt`. -/
theorem deferredOrder_toResult_eq_draftedOrder_noteDiv (P : XiphosPrimitives) (L : NoteLayer P)
    (noteDiv : L.Note → P.D)
    (h_div : ∀ pt n, L.checkNote pt = some n → noteDiv n = L.extractDiv pt)
    (sk : P.Sk) (ct : P.Ct) (cEnc : L.EncCt) :
    (DeferredOrderDecap P L sk ct cEnc).toResult =
      XiphosDecap P sk ct (fun k =>
        match L.aeadDecrypt (L.kdf k) cEnc with
        | none => .err
        | some pt => match L.checkNote pt with | none => .err | some n => .ok (noteDiv n) n) := by
  rw [deferredOrder_toResult_eq_draftedOrder]; unfold DraftedOrderDecap
  congr 1; funext k; unfold draftedClosure
  cases L.aeadDecrypt (L.kdf k) cEnc with
  | none => rfl
  | some pt =>
    dsimp only; cases hc : L.checkNote pt with
    | none => rfl
    | some n => dsimp only; rw [h_div pt n hc]

end Xiphos.U12
