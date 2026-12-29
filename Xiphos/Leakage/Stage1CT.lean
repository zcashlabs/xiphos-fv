module

public import Xiphos.Kopis.Bridge
public import Xiphos.Kopis.PKE
public import Xiphos.Kopis.Ring
public import Xiphos.Kopis.Serialize
public import Xiphos.Leakage.ConstantTime
public import Xiphos.Spec
public import Xiphos.U12

@[expose] public section

/-!
# Constant-time instrumentation of Xiphos + Berik U-12 Stage 1

Instruments Stage-1 Xiphos + Berik U-12 decapsulation (`DeferredOrderStage1`) in the shallow
`CTComp` trace model, proves non-interference (`stage1_u12_isCT`), and instantiates arithmetic and
ciphertext equality concretely over Kopis `R_10`/`R_13` rings (`kopis768_stage1_u12_isCT`,
`kopis1024_stage1_u12_isCT`). Every `fixedLoop` in `polyMapCT`, `polyMulCT`, `vecDotCT`,
`matVecMulCT`, `compressToR10CT`, `compressToRTCT`, `decodeMsgPolyCT`, and `ctEqBytes` computes
and returns its accumulator; leaf primitives (`SHAKE256`, `BLAKE2b`, `ChaCha20-Poly1305`,
`genMat`/`genSecret`, and bit-packers) are modeled explicitly as trusted constant-time contracts
via `trustedFixedCostOp` and `emitPure` (see `Xiphos.Leakage.ConstantTime` for scope).
-/

namespace Xiphos.Leakage

open Xiphos Xiphos.Kopis Xiphos.Spec Xiphos.U12

/-! ## Public operation tags -/

/-- Operation tag for Poly1305 authentication-tag computation. -/ def opPoly1305 : Nat := 1
/-- Operation tag for ChaCha20 stream encryption/decryption. -/ def opChaCha20 : Nat := 2
/-- Operation tag for `XiphosExpandSecretKey`. -/ def opExpandSk : Nat := 3
/-- Operation tag for `H_ct`. -/ def opHCt : Nat := 4
/-- Operation tag for `H_ss`. -/ def opHSs : Nat := 5
/-- Operation tag for `H_fb`. -/ def opHFb : Nat := 6
/-- Operation tag for the enclosing hybrid KDF. -/ def opKdf : Nat := 7
/-- Operation tag for fixed-offset diversifier extraction. -/ def opExtractDiv : Nat := 8
/-- Operation tag for `H_div`. -/ def opHDiv : Nat := 9
/-- Operation tag for `H_pk`. -/ def opHPk : Nat := 10
/-- Operation tag for `H_fo`. -/ def opHFo : Nat := 11
/-- Operation tag for Kopis `PkeDecrypt`. -/ def opPkeDecrypt : Nat := 12
/-- Operation tag for Kopis `derivePkFromRho`. -/ def opDerivePk : Nat := 13
/-- Operation tag for Kopis `PkeEncrypt`. -/ def opPkeEncrypt : Nat := 14
/-- Operation tag for Poly1305 authentication-tag comparison. -/ def opTagEq : Nat := 15

/-- Emit a public-cost operation event and return pure value `x`. -/
def emitPure {α : Type} (tag cost : Nat) (x : α) : CTComp α :=
  CTComp.bind (emit (LeakEvent.varTimeOp tag cost)) fun _ => CTComp.pure x

/-! ## AEAD decryption: `symDecryptSelect` vs. `symDecryptBranching` -/

/-- AEAD primitive bundle separating Poly1305 tag check from ChaCha20 stream decryption, with
public cost models parameterized solely by `EncCt` and a traced, non-branching constant-time tag
comparison `tagEqCT` (use `AeadCTBundle.ofPoly1305Bytes` for 16-byte tags backed by `ctEqBytes`). -/
structure AeadCTBundle (SymKey EncCt Plaintext Tag : Type) where
  /-- Public timing cost of Poly1305 tag verification. -/ poly1305Cost : EncCt → Nat
  /-- Public timing cost of ChaCha20 stream decryption. -/ chacha20Cost : EncCt → Nat
  /-- Compute expected authentication tag under `k`. -/ computeTag : SymKey → EncCt → Tag
  /-- Extract wire tag carried in `cEnc`. -/ receivedTag : EncCt → Tag
  /-- Unauthenticated ChaCha20 stream decryption under `k`. -/ chacha20Decrypt : SymKey → EncCt → Plaintext
  /-- Public all-zero fallback plaintext emitted on tag failure. -/ zeroPlaintext : Plaintext
  /-- Decidable equality on authentication tags. -/ decEqTag : DecidableEq Tag
  /-- Instrumented traced constant-time authentication-tag equality check. -/
  tagEqCT : EncCt → Tag → Tag → CTComp Bool
  /-- Value agreement for `tagEqCT`. -/
  tagEqCT_val : ∀ cEnc t₁ t₂, (tagEqCT cEnc t₁ t₂).1 = @decide (t₁ = t₂) (decEqTag t₁ t₂)
  /-- Trace invariance for `tagEqCT`: trace depends solely on `cEnc`. -/
  tagEqCT_ct : ∀ cEnc t₁ t₁' t₂ t₂', (tagEqCT cEnc t₁ t₂).2 = (tagEqCT cEnc t₁' t₂').2
  /-- `tagEqCT` emits no `.branch` events. -/
  tagEqCT_noBranch : ∀ cEnc t₁ t₂ b, LeakEvent.branch b ∉ (tagEqCT cEnc t₁ t₂).2

/-- Construct an `AeadCTBundle` for 16-byte Poly1305 tags using traced byte-wise `ctEqBytes`. -/
def AeadCTBundle.ofPoly1305Bytes {SymKey EncCt Plaintext : Type}
    (poly1305Cost chacha20Cost : EncCt → Nat)
    (computeTag : SymKey → EncCt → Vector UInt8 16)
    (receivedTag : EncCt → Vector UInt8 16)
    (chacha20Decrypt : SymKey → EncCt → Plaintext)
    (zeroPlaintext : Plaintext) :
    AeadCTBundle SymKey EncCt Plaintext (Vector UInt8 16) where
  poly1305Cost; chacha20Cost; computeTag; receivedTag; chacha20Decrypt; zeroPlaintext
  decEqTag := inferInstance
  tagEqCT _ a b := ctEqBytes a b
  tagEqCT_val _ a b := ctEqBytes_fst a b
  tagEqCT_ct _ a a' b b' := (ctEqBytes_snd a b).trans (ctEqBytes_snd a' b').symm
  tagEqCT_noBranch _ a b flag := by
    rw [ctEqBytes_snd]
    have hno : ∀ (k : Nat) (hk : k ≤ 16),
        LeakEvent.branch flag ∉ fixedLoopTraceAux 16 (fun _ => []) k hk := by
      intro k hk
      induction k with
      | zero => simp [fixedLoopTraceAux]
      | succ k ih =>
        simp only [fixedLoopTraceAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨ih (Nat.le_of_succ_le hk), by simp⟩
    exact hno 16 (Nat.le_refl 16)

section Aead
variable {SymKey EncCt Plaintext Tag : Type} (B : AeadCTBundle SymKey EncCt Plaintext Tag)

/-- Pure tag-validity check for an `AeadCTBundle`. -/
def aeadTagValid (k : SymKey) (cEnc : EncCt) : Bool :=
  @decide (B.computeTag k cEnc = B.receivedTag cEnc) (B.decEqTag _ _)

/-- Reference functional AEAD decryption corresponding to `B`. -/
def aeadDecryptOf (k : SymKey) (cEnc : EncCt) : Option Plaintext :=
  if aeadTagValid B k cEnc then some (B.chacha20Decrypt k cEnc) else none

/-- **Branchless AEAD decryption (`sym_decrypt_select`).** Runs Poly1305 and ChaCha20
unconditionally, compares the tag via traced `B.tagEqCT`, and masks the plaintext via `ctSelect`. -/
def symDecryptSelectMasked (k : SymKey) (cEnc : EncCt) : CTComp (Bool × Plaintext) :=
  CTComp.bind (emit (LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc))) fun _ =>
  CTComp.bind (emit (LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc))) fun _ =>
  CTComp.bind (B.tagEqCT cEnc (B.computeTag k cEnc) (B.receivedTag cEnc)) fun ok =>
  CTComp.bind (ctSelect ok (B.chacha20Decrypt k cEnc) B.zeroPlaintext) fun outPt =>
    CTComp.pure (ok, outPt)

/-- **Branchless `Option`-valued AEAD decryption.** Same trace as `symDecryptSelectMasked`. -/
def symDecryptSelect (k : SymKey) (cEnc : EncCt) : CTComp (Option Plaintext) :=
  CTComp.bind (symDecryptSelectMasked B k cEnc) fun p => ctSelect p.1 (some p.2) none

/-- Exact public leakage trace of `symDecryptSelect` / `symDecryptSelectMasked`, including the
traced `B.tagEqCT` comparison trace evaluated at the public tag witness `B.receivedTag cEnc`. -/
def symDecryptSelectTrace (cEnc : EncCt) : Trace :=
  [LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc),
   LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc)] ++
    (B.tagEqCT cEnc (B.receivedTag cEnc) (B.receivedTag cEnc)).2

/-- `symDecryptSelectMasked` always emits `symDecryptSelectTrace`. -/
theorem symDecryptSelectMasked_snd (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelectMasked B k cEnc).2 = symDecryptSelectTrace B cEnc := by
  simp only [symDecryptSelectMasked, symDecryptSelectTrace, emit, ctSelect,
    CTComp.bind_snd, CTComp.pure_snd, List.append_nil, List.nil_append, List.cons_append]
  rw [B.tagEqCT_ct cEnc (B.computeTag k cEnc) (B.receivedTag cEnc)
    (B.receivedTag cEnc) (B.receivedTag cEnc)]

/-- `symDecryptSelect` always emits `symDecryptSelectTrace`. -/
theorem symDecryptSelect_snd (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelect B k cEnc).2 = symDecryptSelectTrace B cEnc := by
  simp [symDecryptSelect, symDecryptSelectMasked_snd, ctSelect]

/-- **`sym_decrypt_select` (masked) is constant-time.** Trace depends only on `cEnc`. -/
theorem sym_decrypt_select_masked_isCT : IsCT (fun cEnc k => symDecryptSelectMasked B k cEnc) :=
  IsCT.of_eq_trace (symDecryptSelectTrace B) fun cEnc k => symDecryptSelectMasked_snd B k cEnc

/-- **`sym_decrypt_select` is constant-time.** Trace depends only on `cEnc`. -/
theorem sym_decrypt_select_isCT : IsCT (fun cEnc k => symDecryptSelect B k cEnc) :=
  IsCT.of_eq_trace (symDecryptSelectTrace B) fun cEnc k => symDecryptSelect_snd B k cEnc

/-- Functional correctness of `symDecryptSelect` against `aeadDecryptOf`. -/
theorem symDecryptSelect_fst (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelect B k cEnc).1 = aeadDecryptOf B k cEnc := by
  simp only [symDecryptSelect, symDecryptSelectMasked, aeadDecryptOf, aeadTagValid,
    CTComp.bind_fst, B.tagEqCT_val, ctSelect_fst, CTComp.pure_fst]
  by_cases h : B.computeTag k cEnc = B.receivedTag cEnc <;> simp [h]

/-- **Standard branching AEAD decryption (`sym_decrypt_branching`).** Models Rust
`chacha20poly1305`: runs Poly1305 and traced `B.tagEqCT`, then runs ChaCha20 only when the tag
check succeeds. -/
def symDecryptBranching (k : SymKey) (cEnc : EncCt) : CTComp (Option Plaintext) :=
  CTComp.bind (emit (LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc))) fun _ =>
  CTComp.bind (B.tagEqCT cEnc (B.computeTag k cEnc) (B.receivedTag cEnc)) fun ok =>
  branchIf ok
    (CTComp.bind (emit (LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc))) fun _ =>
      CTComp.pure (some (B.chacha20Decrypt k cEnc)))
    (CTComp.pure none)

/-- `symDecryptSelect` and `symDecryptBranching` compute the exact same `Option Plaintext`. -/
theorem sym_decrypt_select_val_eq_branching (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelect B k cEnc).1 = (symDecryptBranching B k cEnc).1 := by
  rw [symDecryptSelect_fst]
  simp only [symDecryptBranching, aeadDecryptOf, aeadTagValid,
    CTComp.bind_fst, B.tagEqCT_val, branchIf_fst, CTComp.pure_fst]
  by_cases h : B.computeTag k cEnc = B.receivedTag cEnc <;> simp [h]

/-- Exact leakage trace of `symDecryptBranching` on a **valid** tag (executes ChaCha20). -/
theorem symDecryptBranching_snd_valid (k : SymKey) (cEnc : EncCt)
    (hok : aeadTagValid B k cEnc = true) :
    (symDecryptBranching B k cEnc).2 =
      LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc) ::
        (B.tagEqCT cEnc (B.receivedTag cEnc) (B.receivedTag cEnc)).2 ++
          [LeakEvent.branch true,
           LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc)] := by
  simp only [symDecryptBranching, aeadTagValid] at hok ⊢
  simp only [CTComp.bind_snd, emit, B.tagEqCT_val, hok, branchIf_true_snd, CTComp.pure_snd,
    List.nil_append, List.append_nil, List.cons_append]
  rw [B.tagEqCT_ct cEnc (B.computeTag k cEnc) (B.receivedTag cEnc)
    (B.receivedTag cEnc) (B.receivedTag cEnc)]

/-- Exact leakage trace of `symDecryptBranching` on an **invalid** tag (skips ChaCha20). -/
theorem symDecryptBranching_snd_invalid (k : SymKey) (cEnc : EncCt)
    (hbad : aeadTagValid B k cEnc = false) :
    (symDecryptBranching B k cEnc).2 =
      LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc) ::
        (B.tagEqCT cEnc (B.receivedTag cEnc) (B.receivedTag cEnc)).2 ++
          [LeakEvent.branch false] := by
  simp only [symDecryptBranching, aeadTagValid] at hbad ⊢
  simp only [CTComp.bind_snd, emit, B.tagEqCT_val, hbad, branchIf_false_snd, CTComp.pure_snd,
    List.nil_append, List.cons_append]
  rw [B.tagEqCT_ct cEnc (B.computeTag k cEnc) (B.receivedTag cEnc)
    (B.receivedTag cEnc) (B.receivedTag cEnc)]

/-- Predicate detecting whether a trace took the valid-tag ChaCha20 branch. -/
def traceTookValidTagBranch (t : Trace) : Bool := t.contains (LeakEvent.branch true)

/-- The branching trace contains `.branch true` iff the AEAD tag is valid. -/
theorem branching_trace_has_branch_true_iff (k : SymKey) (cEnc : EncCt) :
    traceTookValidTagBranch (symDecryptBranching B k cEnc).2 = true ↔
      aeadTagValid B k cEnc = true := by
  cases h : aeadTagValid B k cEnc with
  | true =>
    simp [symDecryptBranching_snd_valid B k cEnc h, traceTookValidTagBranch]
  | false =>
    have hnb := B.tagEqCT_noBranch cEnc (B.receivedTag cEnc) (B.receivedTag cEnc) true
    simp [symDecryptBranching_snd_invalid B k cEnc h, traceTookValidTagBranch, hnb]

/-- **General negative theorem.** Whenever valid and invalid keys exist for `cEnc`,
`symDecryptBranching` is **not** constant-time. -/
theorem branching_aead_not_isCT_of_witness (cEnc : EncCt) (kGood kBad : SymKey)
    (hGood : aeadTagValid B kGood cEnc = true) (hBad : aeadTagValid B kBad cEnc = false) :
    ¬ IsCT (fun c k => symDecryptBranching B k c) :=
  not_isCT_of_mem_event_diff cEnc kGood kBad (e := LeakEvent.branch true)
    (by rw [symDecryptBranching_snd_valid B kGood cEnc hGood]; simp)
    (by rw [symDecryptBranching_snd_invalid B kBad cEnc hBad];
        simp [B.tagEqCT_noBranch cEnc (B.receivedTag cEnc) (B.receivedTag cEnc) true])

end Aead

/-- Concrete minimal witness bundle demonstrating `branching_aead_not_isCT`, using traced
`emitPure opTagEq 16` for authentication-tag comparison. -/
def toyAeadCTBundle : AeadCTBundle Bool Unit Unit Bool where
  poly1305Cost _ := 16; chacha20Cost _ := 64; computeTag k _ := k; receivedTag _ := true
  chacha20Decrypt _ _ := (); zeroPlaintext := (); decEqTag := inferInstance
  tagEqCT _ a b := emitPure opTagEq 16 (decide (a = b))
  tagEqCT_val _ _ _ := rfl
  tagEqCT_ct _ _ _ _ _ := rfl
  tagEqCT_noBranch _ _ _ _ := by simp [emitPure, emit]

/-- **Concrete negative theorem (`branching_aead_not_isCT`).** Standard branching AEAD decryption
is provably **not** constant-time. -/
theorem branching_aead_not_isCT :
    ¬ IsCT (fun c k => symDecryptBranching toyAeadCTBundle k c) :=
  branching_aead_not_isCT_of_witness toyAeadCTBundle () true false rfl rfl

/-! ## Abstract Stage-1 Xiphos + Berik U-12 constant-time instrumentation -/

/-- Public inputs visible to the Stage-1 leakage adversary: `(ct, encCt, epk)`. -/
structure Stage1Pub (P : XiphosPrimitives) (L : NoteLayer P) (Epk : Type) where
  /-- KEM ciphertext `ct_X`. -/ ct : P.Ct
  /-- Authenticated note ciphertext `C^enc`. -/ encCt : L.EncCt
  /-- Ephemeral public key `epk` from the note bundle. -/ epk : Epk

/-- Secret input passed to Stage 1 (`sk`). -/
structure Stage1Sec (P : XiphosPrimitives) where
  /-- Recipient Xiphos secret key `sk`. -/ sk : P.Sk

/-- Internal Stage-1 secrets exposed explicitly for `stage1_u12_core_isCT`. -/
structure Stage1CoreSec (P : XiphosPrimitives) (L : NoteLayer P) where
  /-- Expanded secret vector `s`. -/ s : P.SecVec
  /-- Implicit-rejection fallback seed `z`. -/ z : P.Seed
  /-- Secret base matrix seed `mat_seed`. -/ matSeed : P.Seed
  /-- Recovered PKE message `m`. -/ m : P.Msg
  /-- Provisional shared secret `k`. -/ k : P.K
  /-- Enclosing AEAD tag-validity bit `inner.ok`. -/ innerOk : Bool
  /-- Decrypted (or zero-masked) note plaintext. -/ pt : L.Plaintext

/-- Instrumented constant-time primitives for Stage-1 Xiphos + Berik U-12 execution. -/
structure Stage1CTOps (P : XiphosPrimitives) (L : NoteLayer P) (Epk : Type) where
  /-- Default plaintext used to mask failed AEAD decryption before `extractDiv`. -/
  zeroPlaintext : L.Plaintext
  /-- Instrumented `XiphosExpandSecretKey`. -/ expandSkCT : Stage1Pub P L Epk → P.Sk → CTComp (ExpandedSk P.SecVec P.Seed)
  /-- Instrumented Kopis `PkeDecrypt`. -/ pkeDecryptCT : Stage1Pub P L Epk → P.SecVec → P.Ct → CTComp P.Msg
  /-- Instrumented `H_ct`. -/ hCtCT : Stage1Pub P L Epk → P.Ct → CTComp P.CtHash
  /-- Instrumented `H_ss`. -/ hSsCT : Stage1Pub P L Epk → P.Msg → P.CtHash → CTComp P.K
  /-- Instrumented `H_fb`. -/ hFbCT : Stage1Pub P L Epk → P.Seed → P.CtHash → CTComp P.Seed
  /-- Instrumented hybrid KDF. -/ kdfCT : Stage1Pub P L Epk → P.K → CTComp L.SymKey
  /-- Instrumented branchless AEAD decryption. -/ symDecryptCT : Stage1Pub P L Epk → L.SymKey → L.EncCt → CTComp (Option L.Plaintext)
  /-- Instrumented fixed-offset diversifier extraction. -/ extractDivCT : Stage1Pub P L Epk → L.Plaintext → CTComp P.D
  /-- Instrumented `H_div`. -/ hDivCT : Stage1Pub P L Epk → P.Seed → P.D → CTComp P.Seed
  /-- Instrumented Kopis `derivePkFromRho`. -/ derivePkFromRhoCT : Stage1Pub P L Epk → P.SecVec → P.Seed → CTComp P.Pk
  /-- Instrumented `H_pk`. -/ hPkCT : Stage1Pub P L Epk → P.Pk → CTComp P.PkHash
  /-- Instrumented `H_fo`. -/ hFoCT : Stage1Pub P L Epk → P.Msg → P.PkHash → CTComp (FoOutput P.FoHead P.PkeRand)
  /-- Instrumented Kopis `PkeEncrypt`. -/ pkeEncryptCT : Stage1Pub P L Epk → P.PkeRand → P.Pk → P.Msg → CTComp P.Ct
  /-- Instrumented ciphertext equality check (backed by `ctEqBytes` in `kopisStage1CTOps`). -/
  ctEqCt : Stage1Pub P L Epk → P.Ct → P.Ct → CTComp Bool
  /-- Value agreement for `expandSkCT`. -/ expandSkCT_val : ∀ pub sk, (expandSkCT pub sk).1 = P.expandSk sk
  /-- Value agreement for `pkeDecryptCT`. -/ pkeDecryptCT_val : ∀ pub s ct, (pkeDecryptCT pub s ct).1 = P.pkeDecrypt s ct
  /-- Value agreement for `hCtCT`. -/ hCtCT_val : ∀ pub ct, (hCtCT pub ct).1 = P.H_ct ct
  /-- Value agreement for `hSsCT`. -/ hSsCT_val : ∀ pub m cth, (hSsCT pub m cth).1 = P.H_ss m cth
  /-- Value agreement for `hFbCT`. -/ hFbCT_val : ∀ pub z cth, (hFbCT pub z cth).1 = P.H_fb z cth
  /-- Value agreement for `kdfCT`. -/ kdfCT_val : ∀ pub k, (kdfCT pub k).1 = L.kdf k
  /-- Value agreement for `symDecryptCT`. -/ symDecryptCT_val : ∀ pub k cEnc, (symDecryptCT pub k cEnc).1 = L.aeadDecrypt k cEnc
  /-- Value agreement for `extractDivCT`. -/ extractDivCT_val : ∀ pub pt, (extractDivCT pub pt).1 = L.extractDiv pt
  /-- Value agreement for `hDivCT`. -/ hDivCT_val : ∀ pub ms d, (hDivCT pub ms d).1 = P.H_div ms d
  /-- Value agreement for `derivePkFromRhoCT`. -/ derivePkFromRhoCT_val : ∀ pub s rho, (derivePkFromRhoCT pub s rho).1 = P.derivePkFromRho s rho
  /-- Value agreement for `hPkCT`. -/ hPkCT_val : ∀ pub pk, (hPkCT pub pk).1 = P.H_pk pk
  /-- Value agreement for `hFoCT`. -/ hFoCT_val : ∀ pub m pkh, (hFoCT pub m pkh).1 = P.H_fo m pkh
  /-- Value agreement for `pkeEncryptCT`. -/ pkeEncryptCT_val : ∀ pub r pk m, (pkeEncryptCT pub r pk m).1 = P.pkeEncrypt r pk m
  /-- Value agreement for `ctEqCt`. -/ ctEqCt_val : ∀ pub c₁ c₂, (ctEqCt pub c₁ c₂).1 = @decide (c₁ = c₂) (P.decEqCt c₁ c₂)
  /-- Trace invariance for `expandSkCT`. -/ expandSkCT_ct : ∀ pub sk₁ sk₂, (expandSkCT pub sk₁).2 = (expandSkCT pub sk₂).2
  /-- Trace invariance for `pkeDecryptCT`. -/ pkeDecryptCT_ct : ∀ pub s₁ s₂ ct, (pkeDecryptCT pub s₁ ct).2 = (pkeDecryptCT pub s₂ ct).2
  /-- Trace invariance for `hSsCT`. -/ hSsCT_ct : ∀ pub m₁ m₂ cth₁ cth₂, (hSsCT pub m₁ cth₁).2 = (hSsCT pub m₂ cth₂).2
  /-- Trace invariance for `hFbCT`. -/ hFbCT_ct : ∀ pub z₁ z₂ cth₁ cth₂, (hFbCT pub z₁ cth₁).2 = (hFbCT pub z₂ cth₂).2
  /-- Trace invariance for `kdfCT`. -/ kdfCT_ct : ∀ pub k₁ k₂, (kdfCT pub k₁).2 = (kdfCT pub k₂).2
  /-- Trace invariance for `symDecryptCT`. -/ symDecryptCT_ct : ∀ pub k₁ k₂ cEnc, (symDecryptCT pub k₁ cEnc).2 = (symDecryptCT pub k₂ cEnc).2
  /-- Trace invariance for `extractDivCT`. -/ extractDivCT_ct : ∀ pub pt₁ pt₂, (extractDivCT pub pt₁).2 = (extractDivCT pub pt₂).2
  /-- Trace invariance for `hDivCT`. -/ hDivCT_ct : ∀ pub ms₁ ms₂ d₁ d₂, (hDivCT pub ms₁ d₁).2 = (hDivCT pub ms₂ d₂).2
  /-- Trace invariance for `derivePkFromRhoCT`. -/ derivePkFromRhoCT_ct : ∀ pub s₁ s₂ rho₁ rho₂,
    (derivePkFromRhoCT pub s₁ rho₁).2 = (derivePkFromRhoCT pub s₂ rho₂).2
  /-- Trace invariance for `hPkCT`. -/ hPkCT_ct : ∀ pub pk₁ pk₂, (hPkCT pub pk₁).2 = (hPkCT pub pk₂).2
  /-- Trace invariance for `hFoCT`. -/ hFoCT_ct : ∀ pub m₁ m₂ pkh₁ pkh₂, (hFoCT pub m₁ pkh₁).2 = (hFoCT pub m₂ pkh₂).2
  /-- Trace invariance for `pkeEncryptCT`. -/ pkeEncryptCT_ct : ∀ pub r₁ r₂ pk₁ pk₂ m₁ m₂,
    (pkeEncryptCT pub r₁ pk₁ m₁).2 = (pkeEncryptCT pub r₂ pk₂ m₂).2
  /-- Trace invariance for `ctEqCt`. -/ ctEqCt_ct : ∀ pub c₁ c₁' c₂ c₂',
    (ctEqCt pub c₁ c₂).2 = (ctEqCt pub c₁' c₂').2

section AbstractStage1
variable {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type} (ops : Stage1CTOps P L Epk)

/-- Instrumented constant-time Stage-1 selection + key reconstruction + FO re-encryption core. -/
def stage1U12CoreCT (pub : Stage1Pub P L Epk) (sec : Stage1CoreSec P L) :
    CTComp (Stage1Outcome L.Plaintext) :=
  CTComp.bind (ops.hCtCT pub pub.ct) fun cth =>
  CTComp.bind (ops.hFbCT pub sec.z cth) fun dummyMatSeed =>
  CTComp.bind (ctSelect sec.innerOk sec.pt ops.zeroPlaintext) fun ptOrZero =>
  CTComp.bind (ops.extractDivCT pub ptOrZero) fun candDiv =>
  CTComp.bind (ctSelect sec.innerOk sec.matSeed dummyMatSeed) fun selectedMatSeed =>
  CTComp.bind (ctSelect sec.innerOk candDiv P.zeroDiv) fun selectedDiv =>
  CTComp.bind (ops.hDivCT pub selectedMatSeed selectedDiv) fun rhoD =>
  CTComp.bind (ops.derivePkFromRhoCT pub sec.s rhoD) fun pkD =>
  CTComp.bind (ops.hPkCT pub pkD) fun pkhD =>
  CTComp.bind (ops.hFoCT pub sec.m pkhD) fun fo =>
  CTComp.bind (ops.pkeEncryptCT pub fo.pkeRand pkD sec.m) fun cprime =>
  CTComp.bind (ops.ctEqCt pub pub.ct cprime) fun matchCt =>
  CTComp.bind (ctAndCT sec.innerOk matchCt) fun accept =>
    ctSelect accept (.okStage1 ptOrZero) .botStage1

/-- **Complete Stage-1 Xiphos + Berik U-12 instrumented execution.** -/
def stage1U12CT (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
    CTComp (Stage1Outcome L.Plaintext) :=
  CTComp.bind (ops.expandSkCT pub sec.sk) fun exp =>
  CTComp.bind (ops.pkeDecryptCT pub exp.s pub.ct) fun m =>
  CTComp.bind (ops.hCtCT pub pub.ct) fun cth =>
  CTComp.bind (ops.hSsCT pub m cth) fun k =>
  CTComp.bind (ops.hFbCT pub exp.z cth) fun dummyMatSeed =>
  CTComp.bind (ops.kdfCT pub k) fun symKey =>
  CTComp.bind (ops.symDecryptCT pub symKey pub.encCt) fun innerOpt =>
  CTComp.bind (ctSelect innerOpt.isSome (innerOpt.getD ops.zeroPlaintext) ops.zeroPlaintext)
    fun ptOrZero =>
  CTComp.bind (ops.extractDivCT pub ptOrZero) fun candDiv =>
  CTComp.bind (ctSelect innerOpt.isSome exp.matSeed dummyMatSeed) fun selectedMatSeed =>
  CTComp.bind (ctSelect innerOpt.isSome candDiv P.zeroDiv) fun selectedDiv =>
  CTComp.bind (ops.hDivCT pub selectedMatSeed selectedDiv) fun rhoD =>
  CTComp.bind (ops.derivePkFromRhoCT pub exp.s rhoD) fun pkD =>
  CTComp.bind (ops.hPkCT pub pkD) fun pkhD =>
  CTComp.bind (ops.hFoCT pub m pkhD) fun fo =>
  CTComp.bind (ops.pkeEncryptCT pub fo.pkeRand pkD m) fun cprime =>
  CTComp.bind (ops.ctEqCt pub pub.ct cprime) fun matchCt =>
  CTComp.bind (ctAndCT innerOpt.isSome matchCt) fun accept =>
    ctSelect accept (.okStage1 ptOrZero) .botStage1

/-- **Stage-1 core constant-time non-interference.** -/
theorem stage1_u12_core_isCT : IsCT (stage1U12CoreCT ops) := fun pub sec₁ sec₂ => by
  simp only [stage1U12CoreCT, CTComp.bind_snd, ctSelect_snd, ctAndCT_snd,
    List.nil_append, List.append_nil]
  rw [ops.hFbCT_ct pub sec₁.z sec₂.z _ _, ops.extractDivCT_ct pub _ _, ops.hDivCT_ct pub _ _ _ _,
    ops.derivePkFromRhoCT_ct pub sec₁.s sec₂.s _ _, ops.hPkCT_ct pub _ _,
    ops.hFoCT_ct pub sec₁.m sec₂.m _ _, ops.pkeEncryptCT_ct pub _ _ _ _ sec₁.m sec₂.m,
    ops.ctEqCt_ct pub pub.ct pub.ct _ _]

/-- **Stage-1 Xiphos + Berik U-12 constant-time non-interference (`stage1_u12_isCT`).** -/
theorem stage1_u12_isCT : IsCT (stage1U12CT ops) := fun pub sec₁ sec₂ => by
  simp only [stage1U12CT, CTComp.bind_snd, ctSelect_snd, ctAndCT_snd,
    List.nil_append, List.append_nil]
  rw [ops.expandSkCT_ct pub sec₁.sk sec₂.sk, ops.pkeDecryptCT_ct pub _ _ pub.ct,
    ops.hSsCT_ct pub _ _ _ _, ops.hFbCT_ct pub _ _ _ _, ops.kdfCT_ct pub _ _,
    ops.symDecryptCT_ct pub _ _ pub.encCt, ops.extractDivCT_ct pub _ _, ops.hDivCT_ct pub _ _ _ _,
    ops.derivePkFromRhoCT_ct pub _ _ _ _, ops.hPkCT_ct pub _ _, ops.hFoCT_ct pub _ _ _ _,
    ops.pkeEncryptCT_ct pub _ _ _ _ _ _, ops.ctEqCt_ct pub pub.ct pub.ct _ _]

/-- Stage-1 trace equals `publicTrace (stage1U12CT ops) defaultSec pub` for every secret key. -/
theorem stage1U12CT_trace_eq_publicTrace (defaultSec : Stage1Sec P)
    (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
    (stage1U12CT ops pub sec).2 = publicTrace (stage1U12CT ops) defaultSec pub :=
  (stage1_u12_isCT ops).trace_eq_publicTrace defaultSec pub sec

/-- **Exact functional equivalence.** `(stage1U12CT ops pub sec).1` equals `DeferredOrderStage1`. -/
theorem stage1U12CT_val_eq (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
    (stage1U12CT ops pub sec).1 = DeferredOrderStage1 P L sec.sk pub.ct pub.encCt := by
  simp only [stage1U12CT, CTComp.bind_fst, ctSelect_fst, ctAndCT_fst,
    ops.expandSkCT_val, ops.pkeDecryptCT_val, ops.hCtCT_val, ops.hSsCT_val, ops.hFbCT_val,
    ops.kdfCT_val, ops.symDecryptCT_val, ops.extractDivCT_val, ops.hDivCT_val,
    ops.derivePkFromRhoCT_val, ops.hPkCT_val, ops.hFoCT_val, ops.pkeEncryptCT_val,
    ops.ctEqCt_val]
  let : DecidableEq P.Ct := P.decEqCt
  have hprov : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sec.sk pub.ct)) pub.encCt =
      L.aeadDecrypt (L.kdf (P.H_ss (P.pkeDecrypt (P.expandSk sec.sk).s pub.ct)
        (P.H_ct pub.ct))) pub.encCt := rfl
  have hbot_of : ∀ h : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sec.sk pub.ct)) pub.encCt = none ∨
      ∃ pt, L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sec.sk pub.ct)) pub.encCt = some pt ∧
        pub.ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sec.sk pub.ct)
          (XiphosSkToPk P sec.sk (L.extractDiv pt))).ct,
      DeferredOrderStage1 P L sec.sk pub.ct pub.encCt = .botStage1 := fun h => by
    cases hres : DeferredOrderStage1 P L sec.sk pub.ct pub.encCt with
    | botStage1 => rfl
    | okStage1 pt' =>
      have ⟨ha', hct'⟩ := (deferredOrderStage1_eq_ok_iff P L sec.sk pub.ct pub.encCt pt').mp hres
      rcases h with hnone | ⟨_, ha, hne⟩
      · rw [hnone] at ha'; cases ha'
      · rw [ha] at ha'; cases ha'; exact absurd hct' hne
  cases h : L.aeadDecrypt (L.kdf (P.H_ss (P.pkeDecrypt (P.expandSk sec.sk).s pub.ct)
      (P.H_ct pub.ct))) pub.encCt with
  | none => rw [hbot_of (Or.inl (hprov.trans h))]; rfl
  | some pt =>
    by_cases hct : pub.ct = (XiphosEncap P (XiphosPkeDecrypt P sec.sk pub.ct)
        (XiphosSkToPk P sec.sk (L.extractDiv pt))).ct
    · rw [(deferredOrderStage1_eq_ok_iff P L sec.sk pub.ct pub.encCt pt).mpr ⟨hprov.trans h, hct⟩]
      exact ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨rfl, decide_eq_true hct⟩)
    · rw [hbot_of (Or.inr ⟨pt, hprov.trans h, hct⟩)]
      exact ite_eq_right (fun hc => hct (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2))

end AbstractStage1

/-! ## Concrete Kopis `R_10` / `R_13` constant-time arithmetic and codecs -/

private theorem fixedLoopValAux_sum_eq_finset {R : Type} [AddCommMonoid R] (n : Nat)
    (f : Fin n → R) :
    ∀ (k : Nat) (hk : k ≤ n),
      fixedLoopValAux n (0 : R) (fun i acc => acc + f i) k hk =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i
  | 0, _ => by simp [fixedLoopValAux]
  | k + 1, hk => by
    simp only [fixedLoopValAux]
    rw [fixedLoopValAux_sum_eq_finset n f k (Nat.le_of_succ_le hk)]
    have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]

private theorem fixedLoopVal_sum_eq_univ {R : Type} [AddCommMonoid R] (n : Nat)
    (f : Fin n → R) :
    fixedLoopValAux n (0 : R) (fun i acc => acc + f i) n (Nat.le_refl n) = ∑ i : Fin n, f i := by
  rw [fixedLoopValAux_sum_eq_finset]; congr 1; ext i; simp

private theorem fixedLoopValAux_update_fn {α : Type} {n : Nat} (init : α) (g : Fin n → α) :
    ∀ (k : Nat) (hk : k ≤ n) (j : Fin n),
      fixedLoopValAux n (fun _ => init) (fun i acc => Function.update acc i (g i)) k hk j =
      if j.val < k then g j else init
  | 0, _, _ => by simp [fixedLoopValAux]
  | k + 1, hk, j => by
    simp only [fixedLoopValAux]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp
    · have : j.val ≠ k := fun e => hjk (Fin.ext e)
      rw [Function.update_of_ne hjk, fixedLoopValAux_update_fn init g k (Nat.le_of_succ_le hk) j]
      by_cases hlt : j.val < k
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬ j.val < k + 1 by omega]

private theorem fixedLoopValAux_polyUpdate {S : Type} [Zero S] {n : Nat} (g : Fin n → S) :
    ∀ (k : Nat) (hk : k ≤ n) (j : Fin n),
      (fixedLoopValAux n (0 : Poly S n)
        (fun i acc => ⟨Function.update acc.coeff i (g i)⟩) k hk).coeff j =
      if j.val < k then g j else 0
  | 0, _, _ => by simp [fixedLoopValAux]
  | k + 1, hk, j => by
    simp only [fixedLoopValAux]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp
    · have : j.val ≠ k := fun e => hjk (Fin.ext e)
      rw [Function.update_of_ne hjk, fixedLoopValAux_polyUpdate g k (Nat.le_of_succ_le hk) j]
      by_cases hlt : j.val < k
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · simp [hlt, show ¬ j.val < k + 1 by omega]

/-- Constant-time polynomial coefficient map returning its `fixedLoop` accumulator directly. -/
def polyMapCT {R S : Type} [Zero S] {n : Nat} (φ : R → S) (f : Poly R n) : CTComp (Poly S n) :=
  fixedLoop n (0 : Poly S n) fun i acc =>
    CTComp.pure ⟨Function.update acc.coeff i (φ (f.coeff i))⟩

/-- Trace of `polyMapCT` depends solely on the public degree `n`. -/
theorem polyMapCT_snd {R S : Type} [Zero S] {n : Nat} (φ : R → S) (f : Poly R n) :
    (polyMapCT φ f).2 = fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n) :=
  fixedLoopAux_snd_eq n _ _ (fun _ => []) (fun _ _ => rfl) n (Nat.le_refl n)

/-- Value of the `fixedLoop` accumulator returned by `polyMapCT` equals `Poly.map φ f`. -/
theorem polyMapCT_fst {R S : Type} [Zero S] {n : Nat} (φ : R → S) (f : Poly R n) :
    (polyMapCT φ f).1 = f.map φ := by
  rw [polyMapCT, fixedLoop_fst]
  simp only [CTComp.pure_fst]
  ext j
  rw [fixedLoopValAux_polyUpdate (fun i => φ (f.coeff i)) n (Nat.le_refl n) j]
  simp [j.isLt]

section RingCT
variable {R : Type} [CommRing R] {n ℓ : Nat}

/-- Constant-time single-coefficient negacyclic convolution term using `ctSelect`. -/
def negacyclicTermCT (f g : Poly R n) (k i : Fin n) : CTComp R :=
  let idxPos : Fin n := ⟨(k.val - i.val) % n, Nat.mod_lt _ k.pos⟩
  let idxNeg : Fin n := ⟨(n + k.val - i.val) % n, Nat.mod_lt _ k.pos⟩
  ctSelect (decide (i.val ≤ k.val)) (f.coeff i * g.coeff idxPos) (-(f.coeff i * g.coeff idxNeg))

/-- Constant-time single-coefficient evaluation of negacyclic polynomial multiplication. -/
def polyMulCoeffCT (f g : Poly R n) (k : Fin n) : CTComp R :=
  fixedLoop n (0 : R) fun i acc =>
    CTComp.bind (negacyclicTermCT f g k i) fun term => CTComp.pure (acc + term)

/-- Constant-time negacyclic polynomial multiplication in `R[X] / (X^n + 1)`, returning the
`fixedLoop` accumulator directly. -/
def polyMulCT (f g : Poly R n) : CTComp (Poly R n) :=
  fixedLoop n (0 : Poly R n) fun k acc =>
    CTComp.bind (polyMulCoeffCT f g k) fun ck =>
      CTComp.pure ⟨Function.update acc.coeff k ck⟩

/-- Exact trace of `polyMulCoeffCT` depends solely on `n`. -/
theorem polyMulCoeffCT_snd (f g : Poly R n) (k : Fin n) :
    (polyMulCoeffCT f g k).2 = fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n) :=
  fixedLoopAux_snd_eq n (0 : R) _ (fun _ => []) (fun _ _ => rfl) n (Nat.le_refl n)

/-- Value projection of `polyMulCoeffCT` equals `(f * g).coeff k` identically. -/
theorem polyMulCoeffCT_fst (f g : Poly R n) (k : Fin n) :
    (polyMulCoeffCT f g k).1 = (f * g).coeff k := by
  rw [polyMulCoeffCT, fixedLoop_fst]
  have heq : (fun i acc => (CTComp.bind (negacyclicTermCT f g k i) fun term =>
        CTComp.pure (acc + term)).1) =
      fun i acc => acc + (if h : i.val ≤ k.val then f.coeff i * g.coeff ⟨k.val - i.val, by omega⟩
        else -(f.coeff i * g.coeff ⟨n + k.val - i.val, by omega⟩)) := by
    funext i acc
    simp only [CTComp.bind_fst, CTComp.pure_fst, negacyclicTermCT, ctSelect_fst, decide_eq_true_eq]
    have := k.isLt; have := i.isLt
    by_cases h : i.val ≤ k.val
    · simp only [h, ↓reduceDIte, ↓reduceIte, Nat.mod_eq_of_lt (by omega : k.val - i.val < n)]
    · simp only [h, ↓reduceDIte, ↓reduceIte, Nat.mod_eq_of_lt (by omega : n + k.val - i.val < n)]
  rw [heq, fixedLoopVal_sum_eq_univ, Poly.mul_coeff]

/-- Exact trace of `polyMulCT` depends solely on `n`. -/
theorem polyMulCT_snd (f g : Poly R n) :
    (polyMulCT f g).2 =
      fixedLoopTraceAux n (fun _ => fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n))
        n (Nat.le_refl n) :=
  fixedLoopAux_snd_eq n (0 : Poly R n) _ _ (fun k _ => by simp [polyMulCoeffCT_snd]) n
    (Nat.le_refl n)

/-- **`polyMulCT` is constant-time** for any coefficient ring (including `R_10` and `R_13`). -/
theorem polyMulCT_isCT :
    IsCT (fun (_ : Unit) (fg : Poly R n × Poly R n) => polyMulCT fg.1 fg.2) :=
  IsCT.of_eq_trace (fun _ => _) fun _ fg => polyMulCT_snd fg.1 fg.2

/-- Value of the `fixedLoop` accumulator returned by `polyMulCT` equals `f * g`. -/
theorem polyMulCT_fst (f g : Poly R n) : (polyMulCT f g).1 = f * g := by
  rw [polyMulCT, fixedLoop_fst]
  have heq : (fun (k : Fin n) (acc : Poly R n) => (CTComp.bind (polyMulCoeffCT f g k) fun ck =>
        CTComp.pure (⟨Function.update acc.coeff k ck⟩ : Poly R n)).1) =
      fun k acc => ⟨Function.update acc.coeff k ((f * g).coeff k)⟩ := by
    funext k acc; simp [polyMulCoeffCT_fst]
  rw [heq]
  ext j
  rw [fixedLoopValAux_polyUpdate (fun k => (f * g).coeff k) n (Nat.le_refl n) j]
  simp [j.isLt]

/-- Constant-time module inner product `vecDot u v` using fixed `ℓ` loops over `polyMulCT`. -/
def vecDotCT [NeZero n] (u v : VecR R n ℓ) : CTComp (Poly R n) :=
  fixedLoop ℓ (0 : Poly R n) fun i acc =>
    CTComp.bind (polyMulCT (u i) (v i)) fun prod => CTComp.pure (acc + prod)

/-- Exact trace of `vecDotCT` depends solely on `(n, ℓ)`. -/
theorem vecDotCT_snd [NeZero n] (u v : VecR R n ℓ) :
    (vecDotCT u v).2 =
      fixedLoopTraceAux ℓ
        (fun _ => fixedLoopTraceAux n
          (fun _ => fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n)) n (Nat.le_refl n))
        ℓ (Nat.le_refl ℓ) :=
  fixedLoopAux_snd_eq ℓ (0 : Poly R n) _ _ (fun _ _ => by simp [polyMulCT_snd]) ℓ (Nat.le_refl ℓ)

/-- Value projection of `vecDotCT` equals `Xiphos.Kopis.vecDot u v` identically. -/
theorem vecDotCT_fst [NeZero n] (u v : VecR R n ℓ) : (vecDotCT u v).1 = vecDot u v := by
  rw [vecDotCT, fixedLoop_fst]
  simp only [CTComp.bind_fst, CTComp.pure_fst, polyMulCT_fst]
  exact fixedLoopVal_sum_eq_univ ℓ fun i => u i * v i

/-- Constant-time matrix-vector product `matVecMul A s` using fixed `ℓ × ℓ` loops. -/
def matVecMulCT [NeZero n] (A : MatR R n ℓ) (s : VecR R n ℓ) : CTComp (VecR R n ℓ) :=
  fixedLoop ℓ (fun _ => (0 : Poly R n)) fun i acc =>
    CTComp.bind (vecDotCT (A i) s) fun rowDot => CTComp.pure (Function.update acc i rowDot)

/-- Exact trace of `matVecMulCT` depends solely on `(n, ℓ)`. -/
theorem matVecMulCT_snd [NeZero n] (A : MatR R n ℓ) (s : VecR R n ℓ) :
    (matVecMulCT A s).2 =
      fixedLoopTraceAux ℓ
        (fun _ => fixedLoopTraceAux ℓ
          (fun _ => fixedLoopTraceAux n
            (fun _ => fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n)) n (Nat.le_refl n))
          ℓ (Nat.le_refl ℓ))
        ℓ (Nat.le_refl ℓ) :=
  fixedLoopAux_snd_eq ℓ _ _ _ (fun _ _ => by simp [vecDotCT_snd]) ℓ (Nat.le_refl ℓ)

/-- Value projection of `matVecMulCT` equals `Xiphos.Kopis.matVecMul A s` identically. -/
theorem matVecMulCT_fst [NeZero n] (A : MatR R n ℓ) (s : VecR R n ℓ) :
    (matVecMulCT A s).1 = matVecMul A s := by
  rw [matVecMulCT, fixedLoop_fst]
  have heq : (fun (i : Fin ℓ) (acc : VecR R n ℓ) =>
      (CTComp.bind (vecDotCT (A i) s) fun rowDot =>
        CTComp.pure (Function.update acc i rowDot)).1) =
    fun (i : Fin ℓ) (acc : VecR R n ℓ) => Function.update acc i (vecDot (A i) s) := by
    funext i acc; simp [vecDotCT_fst]
  rw [heq]; funext j
  rw [fixedLoopValAux_update_fn (0 : Poly R n) (fun i => vecDot (A i) s) ℓ (Nat.le_refl ℓ) j]
  simp [j.isLt, matVecMul, vecDot]

end RingCT

/-- Constant-time `CompressToR10` across all `ℓ` polynomials of degree `n`, returning the
`fixedLoop` accumulator directly. -/
def compressToR10CT (params : XiphosParams) (v : VecR (ZMod params.q) params.n params.ℓ) :
    CTComp (VecR (ZMod params.p) params.n params.ℓ) :=
  fixedLoop params.ℓ (fun _ => (0 : PolyP params)) fun i acc =>
    CTComp.bind (polyMapCT (compressToRpCoeff params) (v i)) fun p =>
      CTComp.pure (Function.update acc i p)

/-- Trace of `compressToR10CT` depends solely on `params`. -/
theorem compressToR10CT_snd (params : XiphosParams) (v : VecR (ZMod params.q) params.n params.ℓ) :
    (compressToR10CT params v).2 =
      fixedLoopTraceAux params.ℓ
        (fun _ => fixedLoopTraceAux params.n (fun _ => []) params.n (Nat.le_refl params.n))
        params.ℓ (Nat.le_refl params.ℓ) :=
  fixedLoopAux_snd_eq params.ℓ _ _ _ (fun _ _ => by simp [polyMapCT_snd])
    params.ℓ (Nat.le_refl params.ℓ)

/-- Value of the `fixedLoop` accumulator returned by `compressToR10CT` equals
`Xiphos.Kopis.compressToR10 params v`. -/
theorem compressToR10CT_fst (params : XiphosParams) (v : VecR (ZMod params.q) params.n params.ℓ) :
    (compressToR10CT params v).1 = compressToR10 params v := by
  rw [compressToR10CT, fixedLoop_fst]
  have heq : (fun (i : Fin params.ℓ) (acc : VecR (ZMod params.p) params.n params.ℓ) =>
      (CTComp.bind (polyMapCT (compressToRpCoeff params) (v i)) fun p =>
        CTComp.pure (Function.update acc i p)).1) =
    fun i acc => Function.update acc i (compressToR10 params v i) := by
    funext i acc; simp [polyMapCT_fst, compressToR10, vecMap]
  rw [heq]; funext j
  rw [fixedLoopValAux_update_fn (0 : PolyP params) (compressToR10 params v)
    params.ℓ (Nat.le_refl params.ℓ) j]
  simp [j.isLt]
/-- Constant-time `CompressToRt` over `R_p`. -/
def compressToRTCT (params : XiphosParams) (r : PolyP params) : CTComp (PolyT params) :=
  polyMapCT (compressToRTCoeff params) r
/-- Trace of `compressToRTCT` depends solely on `params.n`. -/
theorem compressToRTCT_snd (params : XiphosParams) (r : PolyP params) :
    (compressToRTCT params r).2 =
      fixedLoopTraceAux params.n (fun _ => []) params.n (Nat.le_refl params.n) := polyMapCT_snd _ _
/-- Value of `compressToRTCT` equals `Xiphos.Kopis.compressToRT params r`. -/
theorem compressToRTCT_fst (params : XiphosParams) (r : PolyP params) :
    (compressToRTCT params r).1 = compressToRT params r := polyMapCT_fst _ _
/-- Constant-time `DecodeMsg` over `R_p`. -/
def decodeMsgPolyCT (params : XiphosParams) (x : PolyP params) : CTComp (Poly2 params) :=
  polyMapCT (decodeMsgCoeff params) x
/-- Trace of `decodeMsgPolyCT` depends solely on `params.n`. -/
theorem decodeMsgPolyCT_snd (params : XiphosParams) (x : PolyP params) :
    (decodeMsgPolyCT params x).2 =
      fixedLoopTraceAux params.n (fun _ => []) params.n (Nat.le_refl params.n) := polyMapCT_snd _ _
/-- Value of `decodeMsgPolyCT` equals `Xiphos.Kopis.decodeMsgPoly params x`. -/
theorem decodeMsgPolyCT_fst (params : XiphosParams) (x : PolyP params) :
    (decodeMsgPolyCT params x).1 = decodeMsgPoly params x := polyMapCT_fst _ _

/-- **Trusted constant-time leaf contract.** Wraps an uninstrumented leaf primitive (such as
`SHAKE256`, `BLAKE2b`, `ChaCha20-Poly1305`, `genMat`/`genSecret`, or fixed-length bit-packers) and
emits `n` public loop indices representing its assumed constant-time contract. This does **not**
verify the primitive's internal implementation; compiled code is audited externally. -/
def trustedFixedCostOp {α β : Type} (n : Nat) (f : α → β) (x : α) : CTComp β :=
  CTComp.bind (fixedLoop n () fun _ _ => CTComp.pure ()) fun _ => CTComp.pure (f x)

/-- Trace of `trustedFixedCostOp n f x` depends solely on the public count `n`. -/
theorem trustedFixedCostOp_snd {α β : Type} (n : Nat) (f : α → β) (x : α) :
    (trustedFixedCostOp n f x).2 = fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n) := by
  simp only [trustedFixedCostOp, CTComp.bind_snd, CTComp.pure_snd, List.append_nil]
  exact fixedLoopAux_snd_eq n () _ (fun _ => []) (fun _ _ => rfl) n (Nat.le_refl n)

/-- Value projection of `trustedFixedCostOp n f x` equals `f x`. -/
@[simp] theorem trustedFixedCostOp_fst {α β : Type} (n : Nat) (f : α → β) (x : α) :
    (trustedFixedCostOp n f x).1 = f x := rfl

/-- Trace of `trustedFixedCostOp` is independent of its input value. -/
theorem trustedFixedCostOp_ct {α β : Type} (n : Nat) (f : α → β) (x₁ x₂ : α) :
    (trustedFixedCostOp n f x₁).2 = (trustedFixedCostOp n f x₂).2 :=
  (trustedFixedCostOp_snd n f x₁).trans (trustedFixedCostOp_snd n f x₂).symm

/-- Constant-time Kopis `serialize`/`deserialize` codec bundle wrapping `KopisCodec`. -/
structure KopisCodecCT (params : XiphosParams) extends KopisCodec params where
  /-- Constant-time public-key serialization. -/ serializePkCT : VecR (ZMod params.p) params.n params.ℓ × Bytes 32 → CTComp (Bytes params.pkSize)
  /-- Constant-time public-key deserialization. -/ deserializePkCT : Bytes params.pkSize → CTComp (VecR (ZMod params.p) params.n params.ℓ × Bytes 32)
  /-- Constant-time ciphertext serialization. -/ serializeCtCT : PkeCiphertext params → CTComp (Bytes params.ctSize)
  /-- Constant-time ciphertext deserialization. -/ deserializeCtCT : Bytes params.ctSize → CTComp (PkeCiphertext params)
  /-- Constant-time message serialization. -/ serializeMsgCT : Poly2 params → CTComp (Bytes 32)
  /-- Constant-time message deserialization. -/ deserializeMsgCT : Bytes 32 → CTComp (Poly2 params)
  /-- Value agreement for `serializePkCT`. -/ serializePkCT_val : ∀ x, (serializePkCT x).1 = serializePk x
  /-- Value agreement for `deserializePkCT`. -/ deserializePkCT_val : ∀ b, (deserializePkCT b).1 = deserializePk b
  /-- Value agreement for `serializeCtCT`. -/ serializeCtCT_val : ∀ c, (serializeCtCT c).1 = serializeCt c
  /-- Value agreement for `deserializeCtCT`. -/ deserializeCtCT_val : ∀ b, (deserializeCtCT b).1 = deserializeCt b
  /-- Value agreement for `serializeMsgCT`. -/ serializeMsgCT_val : ∀ m, (serializeMsgCT m).1 = serializeMsg m
  /-- Value agreement for `deserializeMsgCT`. -/ deserializeMsgCT_val : ∀ b, (deserializeMsgCT b).1 = deserializeMsg b
  /-- Trace invariance for `serializePkCT`. -/ serializePkCT_ct : ∀ x₁ x₂, (serializePkCT x₁).2 = (serializePkCT x₂).2
  /-- Trace invariance for `deserializePkCT`. -/ deserializePkCT_ct : ∀ b₁ b₂, (deserializePkCT b₁).2 = (deserializePkCT b₂).2
  /-- Trace invariance for `serializeCtCT`. -/ serializeCtCT_ct : ∀ c₁ c₂, (serializeCtCT c₁).2 = (serializeCtCT c₂).2
  /-- Trace invariance for `deserializeCtCT`. -/ deserializeCtCT_ct : ∀ b₁ b₂, (deserializeCtCT b₁).2 = (deserializeCtCT b₂).2
  /-- Trace invariance for `serializeMsgCT`. -/ serializeMsgCT_ct : ∀ m₁ m₂, (serializeMsgCT m₁).2 = (serializeMsgCT m₂).2
  /-- Trace invariance for `deserializeMsgCT`. -/ deserializeMsgCT_ct : ∀ b₁ b₂, (deserializeMsgCT b₁).2 = (deserializeMsgCT b₂).2

/-- Lift any pure `KopisCodec` into a fixed-length constant-time `KopisCodecCT`. -/
def mkKopisCodecCT {params : XiphosParams} (codec : KopisCodec params) : KopisCodecCT params :=
  { codec with
    serializePkCT := trustedFixedCostOp params.pkSize codec.serializePk
    deserializePkCT := trustedFixedCostOp params.pkSize codec.deserializePk
    serializeCtCT := trustedFixedCostOp params.ctSize codec.serializeCt
    deserializeCtCT := trustedFixedCostOp params.ctSize codec.deserializeCt
    serializeMsgCT := trustedFixedCostOp 32 codec.serializeMsg
    deserializeMsgCT := trustedFixedCostOp 32 codec.deserializeMsg
    serializePkCT_val := fun _ => rfl
    deserializePkCT_val := fun _ => rfl
    serializeCtCT_val := fun _ => rfl
    deserializeCtCT_val := fun _ => rfl
    serializeMsgCT_val := fun _ => rfl
    deserializeMsgCT_val := fun _ => rfl
    serializePkCT_ct := trustedFixedCostOp_ct _ _
    deserializePkCT_ct := trustedFixedCostOp_ct _ _
    serializeCtCT_ct := trustedFixedCostOp_ct _ _
    deserializeCtCT_ct := trustedFixedCostOp_ct _ _
    serializeMsgCT_ct := trustedFixedCostOp_ct _ _
    deserializeMsgCT_ct := trustedFixedCostOp_ct _ _ }

/-- Concrete constant-time Kopis-768 codec (`992`-byte pk, `1088`-byte ct, `32`-byte msg). -/
def kopis768CodecCT : KopisCodecCT xiphos768Params := mkKopisCodecCT kopis768Codec
/-- Concrete constant-time Kopis-1024 codec (`1312`-byte pk, `1472`-byte ct, `32`-byte msg). -/
def kopis1024CodecCT : KopisCodecCT xiphos1024Params := mkKopisCodecCT kopis1024Codec

section KopisOps
variable (params : XiphosParams) (S : KopisSamplers params (Bytes 32)) (codec : KopisCodecCT params)

/-- Constant-time Kopis `pkeDerivePublicKey` over `R_13` and `R_10`. -/
def kopisDerivePkCT (s : VecR (ZMod params.q) params.n params.ℓ) (rho : Bytes 32) :
    CTComp (Bytes params.pkSize) :=
  CTComp.bind (trustedFixedCostOp (params.ℓ * params.ℓ) S.genMat rho) fun A =>
  CTComp.bind (matVecMulCT (matTranspose A) s) fun prod =>
  CTComp.bind (compressToR10CT params prod) fun vecB =>
    codec.serializePkCT (vecB, rho)

/-- Functional equivalence of `kopisDerivePkCT`. -/
theorem kopisDerivePkCT_fst (s : VecR (ZMod params.q) params.n params.ℓ) (rho : Bytes 32) :
    (kopisDerivePkCT params S codec s rho).1 =
      codec.serializePk ((pkeDerivePublicKey params S s rho).vecB, rho) := by
  simp only [kopisDerivePkCT, CTComp.bind_fst, trustedFixedCostOp_fst, matVecMulCT_fst,
    compressToR10CT_fst, codec.serializePkCT_val, pkeDerivePublicKey, pkeKeyGenFromSamples]

/-- Constant-time trace invariance of `kopisDerivePkCT`. -/
theorem kopisDerivePkCT_ct (s₁ s₂ : VecR (ZMod params.q) params.n params.ℓ) (rho₁ rho₂ : Bytes 32) :
    (kopisDerivePkCT params S codec s₁ rho₁).2 = (kopisDerivePkCT params S codec s₂ rho₂).2 := by
  simp only [kopisDerivePkCT, CTComp.bind_snd, trustedFixedCostOp_snd, matVecMulCT_snd,
    compressToR10CT_snd]
  rw [codec.serializePkCT_ct]

/-- Constant-time Kopis `PkeEncrypt` over `R_13`, `R_10`, and `R_T`. -/
def kopisPkeEncryptCT (r : Bytes 32) (pkBytes : Bytes params.pkSize) (msgBytes : Bytes 32) :
    CTComp (Bytes params.ctSize) :=
  CTComp.bind (codec.deserializePkCT pkBytes) fun u =>
  CTComp.bind (trustedFixedCostOp (params.ℓ * params.ℓ) S.genMat u.2) fun A =>
  CTComp.bind (trustedFixedCostOp params.ℓ S.genSecret r) fun s' =>
  CTComp.bind (codec.deserializeMsgCT msgBytes) fun m =>
  CTComp.bind (matVecMulCT A s') fun as' =>
  CTComp.bind (compressToR10CT params as') fun bPrime =>
  CTComp.bind (vecDotCT u.1 (vecMap (castQP params) s')) fun v =>
  CTComp.bind (compressToRTCT params (v - encodeMsgPoly params m)) fun cm =>
    codec.serializeCtCT ⟨bPrime, cm⟩

/-- Functional equivalence of `kopisPkeEncryptCT`. -/
theorem kopisPkeEncryptCT_fst (r : Bytes 32) (pkBytes : Bytes params.pkSize) (msgBytes : Bytes 32) :
    (kopisPkeEncryptCT params S codec r pkBytes msgBytes).1 =
      let u := codec.deserializePk pkBytes
      codec.serializeCt (pkeEncrypt params S ⟨S.genMat u.2, u.1⟩
        (codec.deserializeMsg msgBytes) r) := by
  simp only [kopisPkeEncryptCT, CTComp.bind_fst, codec.deserializePkCT_val, trustedFixedCostOp_fst,
    codec.deserializeMsgCT_val, matVecMulCT_fst, compressToR10CT_fst, vecDotCT_fst,
    compressToRTCT_fst, codec.serializeCtCT_val, pkeEncrypt, pkeEncryptFromNonce]

/-- Constant-time trace invariance of `kopisPkeEncryptCT`. -/
theorem kopisPkeEncryptCT_ct (r₁ r₂ : Bytes 32) (pk₁ pk₂ : Bytes params.pkSize) (m₁ m₂ : Bytes 32) :
    (kopisPkeEncryptCT params S codec r₁ pk₁ m₁).2 =
      (kopisPkeEncryptCT params S codec r₂ pk₂ m₂).2 := by
  simp only [kopisPkeEncryptCT, CTComp.bind_snd, trustedFixedCostOp_snd, matVecMulCT_snd,
    compressToR10CT_snd, vecDotCT_snd, compressToRTCT_snd]
  rw [codec.deserializePkCT_ct pk₁ pk₂, codec.deserializeMsgCT_ct m₁ m₂, codec.serializeCtCT_ct]

/-- Constant-time Kopis `PkeDecrypt` over `R_10`. -/
def kopisPkeDecryptCT (s : VecR (ZMod params.q) params.n params.ℓ) (ctBytes : Bytes params.ctSize) :
    CTComp (Bytes 32) :=
  CTComp.bind (codec.deserializeCtCT ctBytes) fun ct =>
  CTComp.bind (vecDotCT ct.vecBPrime (vecMap (castQP params) s)) fun v =>
  CTComp.bind (decodeMsgPolyCT params (v - shiftLeftFromTPoly params ct.cm)) fun msg =>
    codec.serializeMsgCT msg

/-- Functional equivalence of `kopisPkeDecryptCT`. -/
theorem kopisPkeDecryptCT_fst (s : VecR (ZMod params.q) params.n params.ℓ)
    (ctBytes : Bytes params.ctSize) :
    (kopisPkeDecryptCT params codec s ctBytes).1 =
      codec.serializeMsg (pkeDecrypt params s (codec.deserializeCt ctBytes)) := by
  simp only [kopisPkeDecryptCT, CTComp.bind_fst, codec.deserializeCtCT_val, vecDotCT_fst,
    decodeMsgPolyCT_fst, codec.serializeMsgCT_val, pkeDecrypt]

/-- Constant-time trace invariance of `kopisPkeDecryptCT`. -/
theorem kopisPkeDecryptCT_ct (s₁ s₂ : VecR (ZMod params.q) params.n params.ℓ)
    (ctBytes : Bytes params.ctSize) :
    (kopisPkeDecryptCT params codec s₁ ctBytes).2 =
      (kopisPkeDecryptCT params codec s₂ ctBytes).2 := by
  simp only [kopisPkeDecryptCT, CTComp.bind_snd, vecDotCT_snd, decodeMsgPolyCT_snd]
  rw [codec.serializeMsgCT_ct]

end KopisOps

/-- Build a concrete `NoteLayer` backed by branchless `symDecryptSelect`. -/
def noteLayerOfAead {P : XiphosPrimitives} {SymKey EncCt Plaintext Tag Note : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : P.K → SymKey) (extractDiv : Plaintext → P.D) (checkNote : Plaintext → Option Note) :
    NoteLayer P :=
  { Plaintext, Note, EncCt, SymKey, kdf, aeadDecrypt := aeadDecryptOf B, extractDiv, checkNote }

/-- **Concrete Kopis Stage-1 `Stage1CTOps` instantiation.** -/
def kopisStage1CTOps (params : XiphosParams) (codec : KopisCodecCT params)
    (H : KopisHashOracles params) {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (kdf : Bytes 32 → SymKey)
    (extractDiv : Plaintext → Bytes params.divLen) (checkNote : Plaintext → Option Note) :
    Stage1CTOps (kopisXiphosPrimitives params codec.toKopisCodec H)
      (noteLayerOfAead (P := kopisXiphosPrimitives params codec.toKopisCodec H)
        B kdf extractDiv checkNote) Epk where
  zeroPlaintext := B.zeroPlaintext
  expandSkCT _ sk :=
    CTComp.bind (emit (LeakEvent.varTimeOp opExpandSk params.skSize)) fun _ =>
      let t := H.H_kg sk
      CTComp.bind (trustedFixedCostOp params.ℓ H.samplers.genSecret t.2.1) fun s =>
        CTComp.pure { s, z := t.2.2, matSeed := t.1 }
  pkeDecryptCT _ s ct := kopisPkeDecryptCT params codec s ct
  hCtCT _ ct := emitPure opHCt params.ctSize (H.H_ct ct)
  hSsCT _ m cth := emitPure opHSs 64 (H.H_ss m cth)
  hFbCT _ z cth := emitPure opHFb 64 (H.H_fb z cth)
  kdfCT _ k := emitPure opKdf 32 (kdf k)
  symDecryptCT _ symKey cEnc := symDecryptSelect B symKey cEnc
  extractDivCT _ pt := emitPure opExtractDiv params.divLen (extractDiv pt)
  hDivCT _ ms d := emitPure opHDiv (32 + params.divLen) (H.H_div ms d)
  derivePkFromRhoCT _ s rho := kopisDerivePkCT params H.samplers codec s rho
  hPkCT _ pk := emitPure opHPk params.pkSize (H.H_pk pk)
  hFoCT _ m pkh := emitPure opHFo 64 (H.H_fo m pkh)
  pkeEncryptCT _ r pk m := kopisPkeEncryptCT params H.samplers codec r pk m
  ctEqCt _ c₁ c₂ := ctEqBytes c₁ c₂
  expandSkCT_val _ _ := rfl
  pkeDecryptCT_val _ s ct := kopisPkeDecryptCT_fst params codec s ct
  hCtCT_val _ _ := rfl; hSsCT_val _ _ _ := rfl; hFbCT_val _ _ _ := rfl; kdfCT_val _ _ := rfl
  symDecryptCT_val _ k cEnc := symDecryptSelect_fst B k cEnc
  extractDivCT_val _ _ := rfl; hDivCT_val _ _ _ := rfl
  derivePkFromRhoCT_val _ s rho := kopisDerivePkCT_fst params H.samplers codec s rho
  hPkCT_val _ _ := rfl; hFoCT_val _ _ _ := rfl
  pkeEncryptCT_val _ r pk m := kopisPkeEncryptCT_fst params H.samplers codec r pk m
  ctEqCt_val _ c₁ c₂ :=
    (ctEqBytes_fst (len := params.ctSize) c₁ c₂).trans (Bool.eq_iff_iff.mpr (by simp; rfl))
  expandSkCT_ct _ _ _ := by simp [trustedFixedCostOp_snd]
  pkeDecryptCT_ct _ s₁ s₂ ct := kopisPkeDecryptCT_ct params codec s₁ s₂ ct
  hSsCT_ct _ _ _ _ _ := rfl; hFbCT_ct _ _ _ _ _ := rfl; kdfCT_ct _ _ _ := rfl
  symDecryptCT_ct _ k₁ k₂ cEnc := sym_decrypt_select_isCT B cEnc k₁ k₂
  extractDivCT_ct _ _ _ := rfl; hDivCT_ct _ _ _ _ _ := rfl
  derivePkFromRhoCT_ct _ s₁ s₂ rho₁ rho₂ := kopisDerivePkCT_ct params H.samplers codec s₁ s₂ rho₁ rho₂
  hPkCT_ct _ _ _ := rfl; hFoCT_ct _ _ _ _ _ := rfl
  pkeEncryptCT_ct _ r₁ r₂ pk₁ pk₂ m₁ m₂ := kopisPkeEncryptCT_ct params H.samplers codec r₁ r₂ pk₁ pk₂ m₁ m₂
  ctEqCt_ct _ c₁ c₁' c₂ c₂' := (ctEqBytes_snd c₁ c₂).trans (ctEqBytes_snd c₁' c₂').symm

/-- **Concrete Kopis Stage-1 functional equivalence** for every `XiphosParams`. -/
theorem kopis_stage1_u12_val_eq (params : XiphosParams) (codec : KopisCodecCT params)
    (H : KopisHashOracles params) {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (kdf : Bytes 32 → SymKey)
    (extractDiv : Plaintext → Bytes params.divLen) (checkNote : Plaintext → Option Note)
    (pub : Stage1Pub (kopisXiphosPrimitives params codec.toKopisCodec H)
      (noteLayerOfAead (P := kopisXiphosPrimitives params codec.toKopisCodec H)
        B kdf extractDiv checkNote) Epk)
    (sec : Stage1Sec (kopisXiphosPrimitives params codec.toKopisCodec H)) :
    (stage1U12CT (kopisStage1CTOps params codec H B kdf extractDiv checkNote) pub sec).1 =
      DeferredOrderStage1 (kopisXiphosPrimitives params codec.toKopisCodec H)
        (noteLayerOfAead (P := kopisXiphosPrimitives params codec.toKopisCodec H)
          B kdf extractDiv checkNote) sec.sk pub.ct pub.encCt :=
  stage1U12CT_val_eq _ pub sec

/-- **Concrete Kopis Stage-1 constant-time non-interference** for every `XiphosParams`. -/
theorem kopis_stage1_u12_isCT (params : XiphosParams) (codec : KopisCodecCT params)
    (H : KopisHashOracles params) {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (kdf : Bytes 32 → SymKey)
    (extractDiv : Plaintext → Bytes params.divLen) (checkNote : Plaintext → Option Note) :
    IsCT (stage1U12CT (kopisStage1CTOps params codec H B kdf extractDiv checkNote (Epk := Epk))) :=
  stage1_u12_isCT _

/-- **Xiphos-768 (`R_10`/`R_13`) concrete Stage-1 constant-time non-interference.** -/
theorem kopis768_stage1_u12_isCT (H : KopisHashOracles xiphos768Params)
    {SymKey EncCt Plaintext Tag Note Epk : Type} (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey) (extractDiv : Plaintext → Bytes 11)
    (checkNote : Plaintext → Option Note) :
    IsCT (stage1U12CT
      (kopisStage1CTOps xiphos768Params kopis768CodecCT H B kdf extractDiv checkNote (Epk := Epk))) :=
  kopis_stage1_u12_isCT xiphos768Params kopis768CodecCT H B kdf extractDiv checkNote

/-- **Xiphos-1024 (`R_10`/`R_13`) concrete Stage-1 constant-time non-interference.** -/
theorem kopis1024_stage1_u12_isCT (H : KopisHashOracles xiphos1024Params)
    {SymKey EncCt Plaintext Tag Note Epk : Type} (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey) (extractDiv : Plaintext → Bytes 11)
    (checkNote : Plaintext → Option Note) :
    IsCT (stage1U12CT
      (kopisStage1CTOps xiphos1024Params kopis1024CodecCT H B kdf extractDiv checkNote (Epk := Epk))) :=
  kopis_stage1_u12_isCT xiphos1024Params kopis1024CodecCT H B kdf extractDiv checkNote

end Xiphos.Leakage
