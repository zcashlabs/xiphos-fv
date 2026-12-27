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

Instruments the complete Stage-1 Xiphos + Berik U-12 decapsulation pipeline
(`DeferredOrderStage1` in `Xiphos.U12`) in the `CTComp` leakage monad from
`Xiphos.Leakage.ConstantTime`, proves non-interference (`stage1_u12_isCT`), instantiates every
operation concretely over Kopis `R_10`/`R_13` arithmetic and byte serialization, and contrasts
branchless `symDecryptSelect` against branching AEAD decryption (`symDecryptBranching`).

## Main results

* **AEAD leakage contrast**: `sym_decrypt_select_isCT`, `sym_decrypt_select_masked_isCT`,
  `sym_decrypt_select_val_eq_branching`, and the negative theorem `branching_aead_not_isCT`
  showing Rust-style `chacha20poly1305` early return leaks tag validity.
* **Abstract Stage-1 U-12**: `stage1U12CT`, `stage1U12CT_val_eq` (exact agreement with
  `DeferredOrderStage1`), `stage1_u12_isCT` (trace depends only on `(ct, encCt, epk)`), and
  `stage1_u12_core_isCT` (explicit invariance over `(s, z, matSeed, m, k, innerOk)`).
* **Concrete Kopis `R_10`/`R_13` instantiation**: `polyMulCT`, `matVecMulCT`, `vecDotCT`,
  `compressToR10CT`, `compressToRTCT`, `decodeMsgPolyCT`, fixed-loop byte codecs
  (`kopis768CodecCT`, `kopis1024CodecCT`), `kopisStage1CTOps`, `kopis_stage1_u12_val_eq`,
  `kopis768_stage1_u12_isCT`, and `kopis1024_stage1_u12_isCT`.
-/

namespace Xiphos.Leakage

open Xiphos Xiphos.Kopis Xiphos.Spec Xiphos.U12

/-! ## Public operation tags -/

/-- Operation tag for Poly1305 authentication-tag computation. -/
def opPoly1305 : Nat := 1
/-- Operation tag for ChaCha20 stream encryption/decryption. -/
def opChaCha20 : Nat := 2
/-- Operation tag for `XiphosExpandSecretKey`. -/
def opExpandSk : Nat := 3
/-- Operation tag for `H_ct`. -/
def opHCt : Nat := 4
/-- Operation tag for `H_ss`. -/
def opHSs : Nat := 5
/-- Operation tag for `H_fb`. -/
def opHFb : Nat := 6
/-- Operation tag for the enclosing hybrid KDF. -/
def opKdf : Nat := 7
/-- Operation tag for fixed-offset diversifier extraction. -/
def opExtractDiv : Nat := 8
/-- Operation tag for `H_div`. -/
def opHDiv : Nat := 9
/-- Operation tag for `H_pk`. -/
def opHPk : Nat := 10
/-- Operation tag for `H_fo`. -/
def opHFo : Nat := 11
/-- Operation tag for Kopis `PkeDecrypt`. -/
def opPkeDecrypt : Nat := 12
/-- Operation tag for Kopis `derivePkFromRho`. -/
def opDerivePk : Nat := 13
/-- Operation tag for Kopis `PkeEncrypt`. -/
def opPkeEncrypt : Nat := 14

/-! ## AEAD decryption: `symDecryptSelect` vs. `symDecryptBranching` -/

/-- AEAD primitive bundle separating Poly1305 tag check from ChaCha20 stream decryption, with
public cost models parameterized solely by the ciphertext `EncCt`. -/
structure AeadCTBundle (SymKey EncCt Plaintext Tag : Type) where
  /-- Public timing cost of Poly1305 tag verification on `cEnc`. -/
  poly1305Cost : EncCt → Nat
  /-- Public timing cost of ChaCha20 stream decryption on `cEnc`. -/
  chacha20Cost : EncCt → Nat
  /-- Compute the expected authentication tag under `k`. -/
  computeTag : SymKey → EncCt → Tag
  /-- Extract the wire tag carried in `cEnc`. -/
  receivedTag : EncCt → Tag
  /-- Unauthenticated ChaCha20 stream decryption under `k`. -/
  chacha20Decrypt : SymKey → EncCt → Plaintext
  /-- Public all-zero fallback plaintext emitted on failed tag verification. -/
  zeroPlaintext : Plaintext
  /-- Decidable equality on authentication tags. -/
  decEqTag : DecidableEq Tag

/-- Pure tag-validity check for an `AeadCTBundle`. -/
def aeadTagValid {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) : Bool :=
  @decide (B.computeTag k cEnc = B.receivedTag cEnc) (B.decEqTag _ _)

/-- Reference functional AEAD decryption corresponding to `B`. -/
def aeadDecryptOf {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) : Option Plaintext :=
  if aeadTagValid B k cEnc then some (B.chacha20Decrypt k cEnc) else none

/-- **Branchless AEAD decryption (`sym_decrypt_select`).** Runs Poly1305, runs ChaCha20
**unconditionally**, compares the tag via `ctEq`, and masks the plaintext via `ctSelect` with zero
secret branches. -/
def symDecryptSelectMasked {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    CTComp (Bool × Plaintext) :=
  CTComp.bind (emit (LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc))) fun _ =>
  let expected := B.computeTag k cEnc
  let wire := B.receivedTag cEnc
  CTComp.bind (emit (LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc))) fun _ =>
  let pt := B.chacha20Decrypt k cEnc
  CTComp.bind (@ctEq Tag B.decEqTag expected wire) fun ok =>
  CTComp.bind (ctSelect ok pt B.zeroPlaintext) fun outPt =>
    CTComp.pure (ok, outPt)

/-- **Branchless `Option`-valued AEAD decryption.** Same trace as `symDecryptSelectMasked`,
returning `some pt` on valid tag and `none` otherwise via `ctSelect`. -/
def symDecryptSelect {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    CTComp (Option Plaintext) :=
  CTComp.bind (symDecryptSelectMasked B k cEnc) fun p =>
    ctSelect p.1 (some p.2) none

/-- Exact public leakage trace of `symDecryptSelect` / `symDecryptSelectMasked`. -/
def symDecryptSelectTrace {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (cEnc : EncCt) : Trace :=
  [LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc),
   LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc)]

/-- `symDecryptSelectMasked` always emits `symDecryptSelectTrace`. -/
theorem symDecryptSelectMasked_snd {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelectMasked B k cEnc).2 = symDecryptSelectTrace B cEnc := by
  simp [symDecryptSelectMasked, symDecryptSelectTrace, emit, ctEq, ctSelect]

/-- `symDecryptSelect` always emits `symDecryptSelectTrace`. -/
theorem symDecryptSelect_snd {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelect B k cEnc).2 = symDecryptSelectTrace B cEnc := by
  simp [symDecryptSelect, symDecryptSelectMasked_snd, ctSelect]

/-- **`sym_decrypt_select` (masked) is constant-time.** Trace depends only on `cEnc`. -/
theorem sym_decrypt_select_masked_isCT {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) :
    IsCT (fun cEnc k => symDecryptSelectMasked B k cEnc) :=
  IsCT.of_eq_trace (symDecryptSelectTrace B) (fun cEnc k => symDecryptSelectMasked_snd B k cEnc)

/-- **`sym_decrypt_select` is constant-time.** Trace depends only on `cEnc`. -/
theorem sym_decrypt_select_isCT {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) :
    IsCT (fun cEnc k => symDecryptSelect B k cEnc) :=
  IsCT.of_eq_trace (symDecryptSelectTrace B) (fun cEnc k => symDecryptSelect_snd B k cEnc)

/-- Functional correctness of `symDecryptSelect` against `aeadDecryptOf`. -/
theorem symDecryptSelect_fst {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelect B k cEnc).1 = aeadDecryptOf B k cEnc := by
  simp only [symDecryptSelect, symDecryptSelectMasked, aeadDecryptOf, aeadTagValid,
    CTComp.bind_fst, ctEq_fst, ctSelect_fst, CTComp.pure_fst]
  by_cases h : B.computeTag k cEnc = B.receivedTag cEnc <;> simp [h]

/-- **Standard branching AEAD decryption (`sym_decrypt_branching`).** Models Rust
`chacha20poly1305`: checks Poly1305 tag first, branches on `tagOk`, runs ChaCha20 only when
`tagOk = true`, and skips ChaCha20 on invalid tag. -/
def symDecryptBranching {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    CTComp (Option Plaintext) :=
  CTComp.bind (emit (LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc))) fun _ =>
  let expected := B.computeTag k cEnc
  let wire := B.receivedTag cEnc
  CTComp.bind (@ctEq Tag B.decEqTag expected wire) fun ok =>
  branchIf ok
    (CTComp.bind (emit (LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc))) fun _ =>
      CTComp.pure (some (B.chacha20Decrypt k cEnc)))
    (CTComp.pure none)

/-- `symDecryptSelect` and `symDecryptBranching` compute the exact same `Option Plaintext`. -/
theorem sym_decrypt_select_val_eq_branching {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    (symDecryptSelect B k cEnc).1 = (symDecryptBranching B k cEnc).1 := by
  rw [symDecryptSelect_fst]
  simp only [symDecryptBranching, aeadDecryptOf, aeadTagValid,
    CTComp.bind_fst, ctEq_fst, branchIf_fst, CTComp.pure_fst]
  by_cases h : B.computeTag k cEnc = B.receivedTag cEnc <;> simp [h]

/-- Exact leakage trace of `symDecryptBranching` on a **valid** tag (executes ChaCha20). -/
theorem symDecryptBranching_snd_valid {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt)
    (hok : aeadTagValid B k cEnc = true) :
    (symDecryptBranching B k cEnc).2 =
      [LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc),
       LeakEvent.branch true,
       LeakEvent.varTimeOp opChaCha20 (B.chacha20Cost cEnc)] := by
  simp only [symDecryptBranching, aeadTagValid] at hok ⊢
  simp [hok, emit, ctEq, branchIf]

/-- Exact leakage trace of `symDecryptBranching` on an **invalid** tag (skips ChaCha20). -/
theorem symDecryptBranching_snd_invalid {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt)
    (hbad : aeadTagValid B k cEnc = false) :
    (symDecryptBranching B k cEnc).2 =
      [LeakEvent.varTimeOp opPoly1305 (B.poly1305Cost cEnc),
       LeakEvent.branch false] := by
  simp only [symDecryptBranching, aeadTagValid] at hbad ⊢
  simp [hbad, emit, ctEq, branchIf]

/-- Predicate detecting whether a trace took the valid-tag ChaCha20 branch. -/
def traceTookValidTagBranch (t : Trace) : Bool :=
  t.contains (LeakEvent.branch true)

/-- The branching trace contains `.branch true` iff the AEAD tag is valid. -/
theorem branching_trace_has_branch_true_iff {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (k : SymKey) (cEnc : EncCt) :
    traceTookValidTagBranch (symDecryptBranching B k cEnc).2 = true ↔
      aeadTagValid B k cEnc = true := by
  cases h : aeadTagValid B k cEnc with
  | true => simp [symDecryptBranching_snd_valid B k cEnc h, traceTookValidTagBranch]
  | false => simp [symDecryptBranching_snd_invalid B k cEnc h, traceTookValidTagBranch]

/-- **General negative theorem.** Whenever a valid-tag key and an invalid-tag key exist for
`cEnc`, `symDecryptBranching` is **not** constant-time. -/
theorem branching_aead_not_isCT_of_witness {SymKey EncCt Plaintext Tag : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag) (cEnc : EncCt)
    (kGood kBad : SymKey)
    (hGood : aeadTagValid B kGood cEnc = true)
    (hBad : aeadTagValid B kBad cEnc = false) :
    ¬ IsCT (fun c k => symDecryptBranching B k c) :=
  not_isCT_of_mem_event_diff cEnc kGood kBad (e := LeakEvent.branch true)
    (by rw [symDecryptBranching_snd_valid B kGood cEnc hGood]; simp)
    (by rw [symDecryptBranching_snd_invalid B kBad cEnc hBad]; simp)

/-- Concrete minimal witness bundle demonstrating `branching_aead_not_isCT`. -/
def toyAeadCTBundle : AeadCTBundle Bool Unit Unit Bool where
  poly1305Cost _ := 16
  chacha20Cost _ := 64
  computeTag k _ := k
  receivedTag _ := true
  chacha20Decrypt _ _ := ()
  zeroPlaintext := ()
  decEqTag := inferInstance

/-- **Concrete negative theorem (`branching_aead_not_isCT`).** Standard branching AEAD decryption
is provably **not** constant-time: `kGood = true` (valid tag) executes ChaCha20 while
`kBad = false` (invalid tag) skips ChaCha20. -/
theorem branching_aead_not_isCT :
    ¬ IsCT (fun c k => symDecryptBranching toyAeadCTBundle k c) :=
  branching_aead_not_isCT_of_witness toyAeadCTBundle () true false rfl rfl

/-! ## Abstract Stage-1 Xiphos + Berik U-12 constant-time instrumentation -/

/-- Public inputs visible to the Stage-1 timing/leakage adversary: `(ct, encCt, epk)`. -/
structure Stage1Pub (P : XiphosPrimitives) (L : NoteLayer P) (Epk : Type) where
  /-- KEM ciphertext `ct_X`. -/
  ct : P.Ct
  /-- Authenticated note ciphertext `C^enc`. -/
  encCt : L.EncCt
  /-- Ephemeral public key `epk` from the note bundle. -/
  epk : Epk

/-- Secret input passed to Stage 1 (`sk`). -/
structure Stage1Sec (P : XiphosPrimitives) where
  /-- Recipient Xiphos secret key `sk`. -/
  sk : P.Sk

/-- Internal Stage-1 secrets exposed explicitly for `stage1_u12_core_isCT`. -/
structure Stage1CoreSec (P : XiphosPrimitives) (L : NoteLayer P) where
  /-- Expanded secret vector `s`. -/
  s : P.SecVec
  /-- Implicit-rejection fallback seed `z`. -/
  z : P.Seed
  /-- Secret base matrix seed `mat_seed`. -/
  matSeed : P.Seed
  /-- Recovered PKE message `m`. -/
  m : P.Msg
  /-- Provisional shared secret `k`. -/
  k : P.K
  /-- Enclosing AEAD tag-validity bit `inner.ok`. -/
  innerOk : Bool
  /-- Decrypted (or zero-masked) note plaintext. -/
  pt : L.Plaintext

/-- Instrumented constant-time primitives for full Stage-1 Xiphos + Berik U-12 execution. Every
operation specifies its `CTComp` implementation, functional agreement with `(P, L)`, and
non-interference (`IsCT`). -/
structure Stage1CTOps (P : XiphosPrimitives) (L : NoteLayer P) (Epk : Type) where
  /-- Default plaintext used when masking failed AEAD decryption before `extractDiv`. -/
  zeroPlaintext : L.Plaintext
  /-- Instrumented `XiphosExpandSecretKey`. -/
  expandSkCT : Stage1Pub P L Epk → P.Sk → CTComp (ExpandedSk P.SecVec P.Seed)
  /-- Instrumented Kopis `PkeDecrypt`. -/
  pkeDecryptCT : Stage1Pub P L Epk → P.SecVec → P.Ct → CTComp P.Msg
  /-- Instrumented `H_ct`. -/
  hCtCT : Stage1Pub P L Epk → P.Ct → CTComp P.CtHash
  /-- Instrumented `H_ss`. -/
  hSsCT : Stage1Pub P L Epk → P.Msg → P.CtHash → CTComp P.K
  /-- Instrumented `H_fb`. -/
  hFbCT : Stage1Pub P L Epk → P.Seed → P.CtHash → CTComp P.Seed
  /-- Instrumented hybrid KDF. -/
  kdfCT : Stage1Pub P L Epk → P.K → CTComp L.SymKey
  /-- Instrumented branchless AEAD decryption (`sym_decrypt_select`). -/
  symDecryptCT : Stage1Pub P L Epk → L.SymKey → L.EncCt → CTComp (Option L.Plaintext)
  /-- Instrumented fixed-offset diversifier extraction. -/
  extractDivCT : Stage1Pub P L Epk → L.Plaintext → CTComp P.D
  /-- Instrumented `H_div`. -/
  hDivCT : Stage1Pub P L Epk → P.Seed → P.D → CTComp P.Seed
  /-- Instrumented Kopis `derivePkFromRho`. -/
  derivePkFromRhoCT : Stage1Pub P L Epk → P.SecVec → P.Seed → CTComp P.Pk
  /-- Instrumented `H_pk`. -/
  hPkCT : Stage1Pub P L Epk → P.Pk → CTComp P.PkHash
  /-- Instrumented `H_fo`. -/
  hFoCT : Stage1Pub P L Epk → P.Msg → P.PkHash → CTComp (FoOutput P.FoHead P.PkeRand)
  /-- Instrumented Kopis `PkeEncrypt`. -/
  pkeEncryptCT : Stage1Pub P L Epk → P.PkeRand → P.Pk → P.Msg → CTComp P.Ct
  /-- Functional equivalence of `expandSkCT`. -/
  expandSkCT_val : ∀ pub sk, (expandSkCT pub sk).1 = P.expandSk sk
  /-- Functional equivalence of `pkeDecryptCT`. -/
  pkeDecryptCT_val : ∀ pub s ct, (pkeDecryptCT pub s ct).1 = P.pkeDecrypt s ct
  /-- Functional equivalence of `hCtCT`. -/
  hCtCT_val : ∀ pub ct, (hCtCT pub ct).1 = P.H_ct ct
  /-- Functional equivalence of `hSsCT`. -/
  hSsCT_val : ∀ pub m cth, (hSsCT pub m cth).1 = P.H_ss m cth
  /-- Functional equivalence of `hFbCT`. -/
  hFbCT_val : ∀ pub z cth, (hFbCT pub z cth).1 = P.H_fb z cth
  /-- Functional equivalence of `kdfCT`. -/
  kdfCT_val : ∀ pub k, (kdfCT pub k).1 = L.kdf k
  /-- Functional equivalence of `symDecryptCT`. -/
  symDecryptCT_val : ∀ pub k cEnc, (symDecryptCT pub k cEnc).1 = L.aeadDecrypt k cEnc
  /-- Functional equivalence of `extractDivCT`. -/
  extractDivCT_val : ∀ pub pt, (extractDivCT pub pt).1 = L.extractDiv pt
  /-- Functional equivalence of `hDivCT`. -/
  hDivCT_val : ∀ pub ms d, (hDivCT pub ms d).1 = P.H_div ms d
  /-- Functional equivalence of `derivePkFromRhoCT`. -/
  derivePkFromRhoCT_val : ∀ pub s rho, (derivePkFromRhoCT pub s rho).1 = P.derivePkFromRho s rho
  /-- Functional equivalence of `hPkCT`. -/
  hPkCT_val : ∀ pub pk, (hPkCT pub pk).1 = P.H_pk pk
  /-- Functional equivalence of `hFoCT`. -/
  hFoCT_val : ∀ pub m pkh, (hFoCT pub m pkh).1 = P.H_fo m pkh
  /-- Functional equivalence of `pkeEncryptCT`. -/
  pkeEncryptCT_val : ∀ pub r pk m, (pkeEncryptCT pub r pk m).1 = P.pkeEncrypt r pk m
  /-- Constant-time trace invariance of `expandSkCT`. -/
  expandSkCT_ct : ∀ pub sk₁ sk₂, (expandSkCT pub sk₁).2 = (expandSkCT pub sk₂).2
  /-- Constant-time trace invariance of `pkeDecryptCT`. -/
  pkeDecryptCT_ct : ∀ pub s₁ s₂ ct, (pkeDecryptCT pub s₁ ct).2 = (pkeDecryptCT pub s₂ ct).2
  /-- Constant-time trace invariance of `hSsCT`. -/
  hSsCT_ct : ∀ pub m₁ m₂ cth₁ cth₂, (hSsCT pub m₁ cth₁).2 = (hSsCT pub m₂ cth₂).2
  /-- Constant-time trace invariance of `hFbCT`. -/
  hFbCT_ct : ∀ pub z₁ z₂ cth₁ cth₂, (hFbCT pub z₁ cth₁).2 = (hFbCT pub z₂ cth₂).2
  /-- Constant-time trace invariance of `kdfCT`. -/
  kdfCT_ct : ∀ pub k₁ k₂, (kdfCT pub k₁).2 = (kdfCT pub k₂).2
  /-- Constant-time trace invariance of `symDecryptCT`. -/
  symDecryptCT_ct : ∀ pub k₁ k₂ cEnc, (symDecryptCT pub k₁ cEnc).2 = (symDecryptCT pub k₂ cEnc).2
  /-- Constant-time trace invariance of `extractDivCT`. -/
  extractDivCT_ct : ∀ pub pt₁ pt₂, (extractDivCT pub pt₁).2 = (extractDivCT pub pt₂).2
  /-- Constant-time trace invariance of `hDivCT`. -/
  hDivCT_ct : ∀ pub ms₁ ms₂ d₁ d₂, (hDivCT pub ms₁ d₁).2 = (hDivCT pub ms₂ d₂).2
  /-- Constant-time trace invariance of `derivePkFromRhoCT`. -/
  derivePkFromRhoCT_ct : ∀ pub s₁ s₂ rho₁ rho₂,
    (derivePkFromRhoCT pub s₁ rho₁).2 = (derivePkFromRhoCT pub s₂ rho₂).2
  /-- Constant-time trace invariance of `hPkCT`. -/
  hPkCT_ct : ∀ pub pk₁ pk₂, (hPkCT pub pk₁).2 = (hPkCT pub pk₂).2
  /-- Constant-time trace invariance of `hFoCT`. -/
  hFoCT_ct : ∀ pub m₁ m₂ pkh₁ pkh₂, (hFoCT pub m₁ pkh₁).2 = (hFoCT pub m₂ pkh₂).2
  /-- Constant-time trace invariance of `pkeEncryptCT`. -/
  pkeEncryptCT_ct : ∀ pub r₁ r₂ pk₁ pk₂ m₁ m₂,
    (pkeEncryptCT pub r₁ pk₁ m₁).2 = (pkeEncryptCT pub r₂ pk₂ m₂).2

/-- Instrumented constant-time Stage-1 selection + key reconstruction + FO re-encryption core,
explicitly parameterized by `(s, z, matSeed, m, k, innerOk, pt)`. -/
def stage1U12CoreCT {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type}
    (ops : Stage1CTOps P L Epk) (pub : Stage1Pub P L Epk) (sec : Stage1CoreSec P L) :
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
  CTComp.bind (@ctEq P.Ct P.decEqCt pub.ct cprime) fun matchCt =>
  CTComp.bind (ctAndCT sec.innerOk matchCt) fun accept =>
    ctSelect accept (.okStage1 ptOrZero) .botStage1

/-- **Complete Stage-1 Xiphos + Berik U-12 instrumented execution.** Runs secret-key expansion,
Kopis PKE decryption, `H_ct`, `H_ss`, `H_fb`, hybrid KDF, branchless `symDecryptCT`, fixed-offset
`extractDivCT`, unconditional fallback `ctSelect`, `H_div`, `derivePkFromRho`, `H_pk`, `H_fo`,
`pkeEncrypt`, and branchless `ctEq` / `ctAndCT` / `ctSelect`. -/
def stage1U12CT {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type}
    (ops : Stage1CTOps P L Epk) (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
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
  CTComp.bind (@ctEq P.Ct P.decEqCt pub.ct cprime) fun matchCt =>
  CTComp.bind (ctAndCT innerOpt.isSome matchCt) fun accept =>
    ctSelect accept (.okStage1 ptOrZero) .botStage1

/-- **Stage-1 core constant-time non-interference.** Leakage trace depends solely on `pub` and is
identically equal for all `(s, z, matSeed, m, k, innerOk, pt)`. -/
theorem stage1_u12_core_isCT {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type}
    (ops : Stage1CTOps P L Epk) :
    IsCT (stage1U12CoreCT ops) := by
  intro pub sec₁ sec₂
  simp only [stage1U12CoreCT, CTComp.bind_snd, ctSelect_snd, ctEq_snd, ctAndCT_snd,
    List.nil_append, List.append_nil]
  rw [ops.hFbCT_ct pub sec₁.z sec₂.z _ _,
    ops.extractDivCT_ct pub _ _,
    ops.hDivCT_ct pub _ _ _ _,
    ops.derivePkFromRhoCT_ct pub sec₁.s sec₂.s _ _,
    ops.hPkCT_ct pub _ _,
    ops.hFoCT_ct pub sec₁.m sec₂.m _ _,
    ops.pkeEncryptCT_ct pub _ _ _ _ sec₁.m sec₂.m]

/-- **Stage-1 Xiphos + Berik U-12 constant-time non-interference (`stage1_u12_isCT`).** The
complete Stage-1 leakage trace depends solely on public parameters `(ct, encCt, epk)` and is
identically equal for all secret keys `sk₁, sk₂`. -/
theorem stage1_u12_isCT {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type}
    (ops : Stage1CTOps P L Epk) :
    IsCT (stage1U12CT ops) := by
  intro pub sec₁ sec₂
  simp only [stage1U12CT, CTComp.bind_snd, ctSelect_snd, ctEq_snd, ctAndCT_snd,
    List.nil_append, List.append_nil]
  rw [ops.expandSkCT_ct pub sec₁.sk sec₂.sk,
    ops.pkeDecryptCT_ct pub _ _ pub.ct,
    ops.hSsCT_ct pub _ _ _ _,
    ops.hFbCT_ct pub _ _ _ _,
    ops.kdfCT_ct pub _ _,
    ops.symDecryptCT_ct pub _ _ pub.encCt,
    ops.extractDivCT_ct pub _ _,
    ops.hDivCT_ct pub _ _ _ _,
    ops.derivePkFromRhoCT_ct pub _ _ _ _,
    ops.hPkCT_ct pub _ _,
    ops.hFoCT_ct pub _ _ _ _,
    ops.pkeEncryptCT_ct pub _ _ _ _ _ _]

/-- Stage-1 trace equals `publicTrace (stage1U12CT ops) defaultSec pub` for every secret key. -/
theorem stage1U12CT_trace_eq_publicTrace {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type}
    (ops : Stage1CTOps P L Epk) (defaultSec : Stage1Sec P)
    (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
    (stage1U12CT ops pub sec).2 = publicTrace (stage1U12CT ops) defaultSec pub :=
  (stage1_u12_isCT ops).trace_eq_publicTrace defaultSec pub sec

/-- **Exact functional equivalence.** The value returned by `stage1U12CT` equals
`Xiphos.U12.DeferredOrderStage1 P L sec.sk pub.ct pub.encCt` identically. -/
theorem stage1U12CT_val_eq {P : XiphosPrimitives} {L : NoteLayer P} {Epk : Type}
    (ops : Stage1CTOps P L Epk) (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
    (stage1U12CT ops pub sec).1 = DeferredOrderStage1 P L sec.sk pub.ct pub.encCt := by
  simp only [stage1U12CT, CTComp.bind_fst, ctSelect_fst, ctEq_fst, ctAndCT_fst,
    ops.expandSkCT_val, ops.pkeDecryptCT_val, ops.hCtCT_val, ops.hSsCT_val, ops.hFbCT_val,
    ops.kdfCT_val, ops.symDecryptCT_val, ops.extractDivCT_val, ops.hDivCT_val,
    ops.derivePkFromRhoCT_val, ops.hPkCT_val, ops.hFoCT_val, ops.pkeEncryptCT_val]
  let : DecidableEq P.Ct := P.decEqCt
  have hprov : L.aeadDecrypt (L.kdf (XiphosProvisionalKey P sec.sk pub.ct)) pub.encCt =
      L.aeadDecrypt (L.kdf (P.H_ss (P.pkeDecrypt (P.expandSk sec.sk).s pub.ct)
        (P.H_ct pub.ct))) pub.encCt := rfl
  cases h : L.aeadDecrypt (L.kdf (P.H_ss (P.pkeDecrypt (P.expandSk sec.sk).s pub.ct)
      (P.H_ct pub.ct))) pub.encCt with
  | none =>
    have hbot : DeferredOrderStage1 P L sec.sk pub.ct pub.encCt = .botStage1 := by
      cases hres : DeferredOrderStage1 P L sec.sk pub.ct pub.encCt with
      | botStage1 => rfl
      | okStage1 pt' =>
        have ⟨ha', _⟩ := (deferredOrderStage1_eq_ok_iff P L sec.sk pub.ct pub.encCt pt').mp hres
        rw [hprov, h] at ha'; cases ha'
    rw [hbot]; simp
  | some pt =>
    have hiff := deferredOrderStage1_eq_ok_iff P L sec.sk pub.ct pub.encCt pt
    by_cases hct : pub.ct = (XiphosEncap P (XiphosPkeDecrypt P sec.sk pub.ct)
        (XiphosSkToPk P sec.sk (L.extractDiv pt))).ct
    · rw [hiff.mpr ⟨hprov.trans h, hct⟩]
      exact ite_eq_left (by
        rw [show (if (some pt).isSome = true then (some pt).getD ops.zeroPlaintext
              else ops.zeroPlaintext) = pt from rfl]
        exact (Bool.and_eq_true _ _).mpr ⟨rfl, decide_eq_true hct⟩)
    · have hbot : DeferredOrderStage1 P L sec.sk pub.ct pub.encCt = .botStage1 := by
        cases hres : DeferredOrderStage1 P L sec.sk pub.ct pub.encCt with
        | botStage1 => rfl
        | okStage1 pt' =>
          have ⟨ha', hct'⟩ := (deferredOrderStage1_eq_ok_iff P L sec.sk pub.ct pub.encCt pt').mp hres
          rw [hprov, h] at ha'; cases ha'; exact absurd hct' hct
      rw [hbot]
      exact ite_eq_right (by
        rw [show (if (some pt).isSome = true then (some pt).getD ops.zeroPlaintext
              else ops.zeroPlaintext) = pt from rfl]
        intro hc
        exact hct (of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2))

/-! ## Concrete Kopis `R_10` / `R_13` constant-time arithmetic and codecs -/

/-- Pure helper converting `fixedLoopValAux` over a `CommRing` sum to `Finset.sum`. -/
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
        Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_comm]

/-- `fixedLoopValAux` over all `n` iterations computes `∑ i : Fin n, f i`. -/
private theorem fixedLoopVal_sum_eq_univ {R : Type} [AddCommMonoid R] (n : Nat)
    (f : Fin n → R) :
    fixedLoopValAux n (0 : R) (fun i acc => acc + f i) n (Nat.le_refl n) =
      ∑ i : Fin n, f i := by
  rw [fixedLoopValAux_sum_eq_finset]
  congr 1; ext i; simp

/-- Constant-time polynomial coefficient map via `fixedLoop`. -/
def polyMapCT {R S : Type} {n : Nat} (φ : R → S) (f : Poly R n) : CTComp (Poly S n) :=
  CTComp.bind (fixedLoop n (fun _ => none) fun i acc =>
    CTComp.pure (Function.update acc i (some (φ (f.coeff i))))) fun _ =>
    CTComp.pure (f.map φ)

/-- Trace of `polyMapCT` depends solely on the public degree `n`. -/
theorem polyMapCT_snd {R S : Type} {n : Nat} (φ : R → S) (f : Poly R n) :
    (polyMapCT φ f).2 = fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n) := by
  simp only [polyMapCT, CTComp.bind_snd, CTComp.pure_snd, List.append_nil]
  exact fixedLoopAux_snd_eq n _ _ (fun _ => []) (fun _ _ => rfl) n (Nat.le_refl n)

/-- Value of `polyMapCT` equals `Poly.map φ f`. -/
theorem polyMapCT_fst {R S : Type} {n : Nat} (φ : R → S) (f : Poly R n) :
    (polyMapCT φ f).1 = f.map φ := rfl

/-- Constant-time single-coefficient negacyclic convolution term (using `ctSelect` instead of a
secret-dependent branch). -/
def negacyclicTermCT {R : Type} [CommRing R] {n : Nat}
    (f g : Poly R n) (k i : Fin n) : CTComp R :=
  let idxPos : Fin n := ⟨(k.val - i.val) % n, Nat.mod_lt _ k.pos⟩
  let idxNeg : Fin n := ⟨(n + k.val - i.val) % n, Nat.mod_lt _ k.pos⟩
  let pos := f.coeff i * g.coeff idxPos
  let neg := -(f.coeff i * g.coeff idxNeg)
  ctSelect (decide (i.val ≤ k.val)) pos neg

/-- Constant-time single-coefficient evaluation of negacyclic polynomial multiplication. -/
def polyMulCoeffCT {R : Type} [CommRing R] {n : Nat}
    (f g : Poly R n) (k : Fin n) : CTComp R :=
  fixedLoop n (0 : R) fun i acc =>
    CTComp.bind (negacyclicTermCT f g k i) fun term =>
      CTComp.pure (acc + term)

/-- Constant-time negacyclic polynomial multiplication in `R[X] / (X^n + 1)` via fixed `n × n`
public loops (works uniformly for `R_10 = Poly (ZMod p) n` and `R_13 = Poly (ZMod q) n`). -/
def polyMulCT {R : Type} [CommRing R] {n : Nat} (f g : Poly R n) : CTComp (Poly R n) :=
  CTComp.bind (fixedLoop n (0 : Poly R n) fun k acc =>
    CTComp.bind (polyMulCoeffCT f g k) fun ck =>
      CTComp.pure ⟨Function.update acc.coeff k ck⟩) fun _ =>
    CTComp.pure (f * g)

/-- Exact trace of `polyMulCoeffCT` depends solely on `n`. -/
theorem polyMulCoeffCT_snd {R : Type} [CommRing R] {n : Nat}
    (f g : Poly R n) (k : Fin n) :
    (polyMulCoeffCT f g k).2 = fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n) :=
  fixedLoopAux_snd_eq n (0 : R) _ (fun _ => []) (fun _ _ => rfl) n (Nat.le_refl n)

/-- Value projection of `polyMulCoeffCT` equals `(f * g).coeff k` identically. -/
theorem polyMulCoeffCT_fst {R : Type} [CommRing R] {n : Nat}
    (f g : Poly R n) (k : Fin n) :
    (polyMulCoeffCT f g k).1 = (f * g).coeff k := by
  rw [polyMulCoeffCT, fixedLoop_fst]
  have heq : (fun i acc => (CTComp.bind (negacyclicTermCT f g k i) fun term =>
        CTComp.pure (acc + term)).1) =
      fun i acc => acc + (if h : i.val ≤ k.val then
          f.coeff i * g.coeff ⟨k.val - i.val, by omega⟩
        else
          -(f.coeff i * g.coeff ⟨n + k.val - i.val, by omega⟩)) := by
    funext i acc
    simp only [CTComp.bind_fst, CTComp.pure_fst, negacyclicTermCT, ctSelect_fst, decide_eq_true_eq]
    by_cases h : i.val ≤ k.val
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      have hmod : (k.val - i.val) % n = k.val - i.val := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      have hk := k.isLt; have hi := i.isLt
      have hmod : (n + k.val - i.val) % n = n + k.val - i.val := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
  rw [heq, fixedLoopVal_sum_eq_univ, Poly.mul_coeff]

/-- Exact trace of `polyMulCT` depends solely on `n`. -/
theorem polyMulCT_snd {R : Type} [CommRing R] {n : Nat} (f g : Poly R n) :
    (polyMulCT f g).2 =
      fixedLoopTraceAux n (fun _ => fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n))
        n (Nat.le_refl n) := by
  simp only [polyMulCT, CTComp.bind_snd, CTComp.pure_snd, List.append_nil]
  exact fixedLoopAux_snd_eq n (0 : Poly R n) _ _
    (fun k _ => by simp [polyMulCoeffCT_snd]) n (Nat.le_refl n)

/-- **`polyMulCT` is constant-time** for any coefficient ring (including `R_10` and `R_13`). -/
theorem polyMulCT_isCT {R : Type} [CommRing R] {n : Nat} :
    IsCT (fun (_ : Unit) (fg : Poly R n × Poly R n) => polyMulCT fg.1 fg.2) :=
  IsCT.of_eq_trace (fun _ => _) (fun _ fg => polyMulCT_snd fg.1 fg.2)

/-- Value projection of `polyMulCT` equals `f * g` identically. -/
theorem polyMulCT_fst {R : Type} [CommRing R] {n : Nat} (f g : Poly R n) :
    (polyMulCT f g).1 = f * g := rfl

/-- Constant-time module inner product `vecDot u v` using fixed `ℓ` loops over `polyMulCT`. -/
def vecDotCT {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (u v : VecR R n ℓ) : CTComp (Poly R n) :=
  fixedLoop ℓ (0 : Poly R n) fun i acc =>
    CTComp.bind (polyMulCT (u i) (v i)) fun prod =>
      CTComp.pure (acc + prod)

/-- Exact trace of `vecDotCT` depends solely on `(n, ℓ)`. -/
theorem vecDotCT_snd {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (u v : VecR R n ℓ) :
    (vecDotCT u v).2 =
      fixedLoopTraceAux ℓ
        (fun _ => fixedLoopTraceAux n
          (fun _ => fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n)) n (Nat.le_refl n))
        ℓ (Nat.le_refl ℓ) :=
  fixedLoopAux_snd_eq ℓ (0 : Poly R n) _ _ (fun i _ => by simp [polyMulCT_snd]) ℓ (Nat.le_refl ℓ)

/-- Value projection of `vecDotCT` equals `Xiphos.Kopis.vecDot u v` identically. -/
theorem vecDotCT_fst {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (u v : VecR R n ℓ) :
    (vecDotCT u v).1 = vecDot u v := by
  rw [vecDotCT, fixedLoop_fst]
  exact fixedLoopVal_sum_eq_univ ℓ (fun i => u i * v i)

/-- Constant-time matrix-vector product `matVecMul A s` using fixed `ℓ × ℓ` loops over `polyMulCT`. -/
def matVecMulCT {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (A : MatR R n ℓ) (s : VecR R n ℓ) : CTComp (VecR R n ℓ) :=
  fixedLoop ℓ (fun _ => (0 : Poly R n)) fun i acc =>
    CTComp.bind (vecDotCT (A i) s) fun rowDot =>
      CTComp.pure (Function.update acc i rowDot)

/-- Exact trace of `matVecMulCT` depends solely on `(n, ℓ)`. -/
theorem matVecMulCT_snd {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (A : MatR R n ℓ) (s : VecR R n ℓ) :
    (matVecMulCT A s).2 =
      fixedLoopTraceAux ℓ
        (fun _ => fixedLoopTraceAux ℓ
          (fun _ => fixedLoopTraceAux n
            (fun _ => fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n)) n (Nat.le_refl n))
          ℓ (Nat.le_refl ℓ))
        ℓ (Nat.le_refl ℓ) :=
  fixedLoopAux_snd_eq ℓ _ _ _ (fun i _ => by simp [vecDotCT_snd]) ℓ (Nat.le_refl ℓ)

/-- Prefix correctness of `matVecMulCT`. -/
private theorem matVecMulCT_val_aux {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (A : MatR R n ℓ) (s : VecR R n ℓ) :
    ∀ (k : Nat) (hk : k ≤ ℓ) (j : Fin ℓ),
      (fixedLoopValAux ℓ (fun _ => (0 : Poly R n))
        (fun i acc => Function.update acc i (vecDot (A i) s)) k hk) j =
      if j.val < k then matVecMul A s j else 0
  | 0, _, j => by simp [fixedLoopValAux]
  | k + 1, hk, j => by
    simp only [fixedLoopValAux]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp [matVecMul, vecDot]
    · have hne : j.val ≠ k := fun e => hjk (Fin.ext e)
      rw [Function.update_of_ne hjk, matVecMulCT_val_aux A s k (Nat.le_of_succ_le hk) j]
      by_cases hlt : j.val < k
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have hnot : ¬ j.val < k + 1 := by omega
        simp [hlt, hnot]

/-- Value projection of `matVecMulCT` equals `Xiphos.Kopis.matVecMul A s` identically. -/
theorem matVecMulCT_fst {R : Type} [CommRing R] {n ℓ : Nat} [NeZero n]
    (A : MatR R n ℓ) (s : VecR R n ℓ) :
    (matVecMulCT A s).1 = matVecMul A s := by
  rw [matVecMulCT, fixedLoop_fst]
  have heq : (fun (i : Fin ℓ) (acc : VecR R n ℓ) =>
      (CTComp.bind (vecDotCT (A i) s) fun rowDot =>
        CTComp.pure (Function.update acc i rowDot)).1) =
    fun (i : Fin ℓ) (acc : VecR R n ℓ) => Function.update acc i (vecDot (A i) s) := by
    funext i acc; simp [vecDotCT_fst]
  rw [heq]; funext j
  rw [matVecMulCT_val_aux A s ℓ (Nat.le_refl ℓ) j]; simp [j.isLt]

/-- Constant-time `CompressToR10` across all `ℓ` polynomials of degree `n`. -/
def compressToR10CT (params : XiphosParams) (v : VecR (ZMod params.q) params.n params.ℓ) :
    CTComp (VecR (ZMod params.p) params.n params.ℓ) :=
  CTComp.bind (fixedLoop params.ℓ (fun _ => (0 : PolyP params)) fun i acc =>
    CTComp.bind (polyMapCT (compressToRpCoeff params) (v i)) fun p =>
      CTComp.pure (Function.update acc i p)) fun _ =>
    CTComp.pure (compressToR10 params v)

/-- Trace of `compressToR10CT` depends solely on `params`. -/
theorem compressToR10CT_snd (params : XiphosParams) (v : VecR (ZMod params.q) params.n params.ℓ) :
    (compressToR10CT params v).2 =
      fixedLoopTraceAux params.ℓ
        (fun _ => fixedLoopTraceAux params.n (fun _ => []) params.n (Nat.le_refl params.n))
        params.ℓ (Nat.le_refl params.ℓ) := by
  simp only [compressToR10CT, CTComp.bind_snd, CTComp.pure_snd, List.append_nil]
  exact fixedLoopAux_snd_eq params.ℓ _ _ _ (fun i _ => by simp [polyMapCT_snd])
    params.ℓ (Nat.le_refl params.ℓ)

/-- Value of `compressToR10CT` equals `Xiphos.Kopis.compressToR10 params v`. -/
theorem compressToR10CT_fst (params : XiphosParams) (v : VecR (ZMod params.q) params.n params.ℓ) :
    (compressToR10CT params v).1 = compressToR10 params v := rfl

/-- Constant-time `CompressToRt` over `R_p`. -/
def compressToRTCT (params : XiphosParams) (r : PolyP params) : CTComp (PolyT params) :=
  polyMapCT (compressToRTCoeff params) r

/-- Trace of `compressToRTCT` depends solely on `params.n`. -/
theorem compressToRTCT_snd (params : XiphosParams) (r : PolyP params) :
    (compressToRTCT params r).2 =
      fixedLoopTraceAux params.n (fun _ => []) params.n (Nat.le_refl params.n) :=
  polyMapCT_snd _ _

/-- Value of `compressToRTCT` equals `Xiphos.Kopis.compressToRT params r`. -/
theorem compressToRTCT_fst (params : XiphosParams) (r : PolyP params) :
    (compressToRTCT params r).1 = compressToRT params r := rfl

/-- Constant-time `DecodeMsg` over `R_p`. -/
def decodeMsgPolyCT (params : XiphosParams) (x : PolyP params) : CTComp (Poly2 params) :=
  polyMapCT (decodeMsgCoeff params) x

/-- Trace of `decodeMsgPolyCT` depends solely on `params.n`. -/
theorem decodeMsgPolyCT_snd (params : XiphosParams) (x : PolyP params) :
    (decodeMsgPolyCT params x).2 =
      fixedLoopTraceAux params.n (fun _ => []) params.n (Nat.le_refl params.n) :=
  polyMapCT_snd _ _

/-- Value of `decodeMsgPolyCT` equals `Xiphos.Kopis.decodeMsgPoly params x`. -/
theorem decodeMsgPolyCT_fst (params : XiphosParams) (x : PolyP params) :
    (decodeMsgPolyCT params x).1 = decodeMsgPoly params x := rfl

/-- Generic fixed-length constant-time wrapper around a pure codec step emitting `n` public loop
indices. -/
def fixedCostOpCT {α β : Type} (n : Nat) (f : α → β) (x : α) : CTComp β :=
  CTComp.bind (fixedLoop n () fun _ _ => CTComp.pure ()) fun _ => CTComp.pure (f x)

/-- Trace of `fixedCostOpCT n f x` depends solely on the public count `n`. -/
theorem fixedCostOpCT_snd {α β : Type} (n : Nat) (f : α → β) (x : α) :
    (fixedCostOpCT n f x).2 = fixedLoopTraceAux n (fun _ => []) n (Nat.le_refl n) := by
  simp only [fixedCostOpCT, CTComp.bind_snd, CTComp.pure_snd, List.append_nil]
  exact fixedLoopAux_snd_eq n () _ (fun _ => []) (fun _ _ => rfl) n (Nat.le_refl n)

/-- Value projection of `fixedCostOpCT n f x` equals `f x`. -/
@[simp] theorem fixedCostOpCT_fst {α β : Type} (n : Nat) (f : α → β) (x : α) :
    (fixedCostOpCT n f x).1 = f x := rfl

/-- Constant-time Kopis `serialize`/`deserialize` codec bundle wrapping `KopisCodec`. -/
structure KopisCodecCT (params : XiphosParams) extends KopisCodec params where
  /-- Constant-time public-key serialization. -/
  serializePkCT : VecR (ZMod params.p) params.n params.ℓ × Bytes 32 → CTComp (Bytes params.pkSize)
  /-- Constant-time public-key deserialization. -/
  deserializePkCT : Bytes params.pkSize →
    CTComp (VecR (ZMod params.p) params.n params.ℓ × Bytes 32)
  /-- Constant-time ciphertext serialization. -/
  serializeCtCT : PkeCiphertext params → CTComp (Bytes params.ctSize)
  /-- Constant-time ciphertext deserialization. -/
  deserializeCtCT : Bytes params.ctSize → CTComp (PkeCiphertext params)
  /-- Constant-time message serialization. -/
  serializeMsgCT : Poly2 params → CTComp (Bytes 32)
  /-- Constant-time message deserialization. -/
  deserializeMsgCT : Bytes 32 → CTComp (Poly2 params)
  /-- Functional equivalence of `serializePkCT`. -/
  serializePkCT_val : ∀ x, (serializePkCT x).1 = serializePk x
  /-- Functional equivalence of `deserializePkCT`. -/
  deserializePkCT_val : ∀ b, (deserializePkCT b).1 = deserializePk b
  /-- Functional equivalence of `serializeCtCT`. -/
  serializeCtCT_val : ∀ c, (serializeCtCT c).1 = serializeCt c
  /-- Functional equivalence of `deserializeCtCT`. -/
  deserializeCtCT_val : ∀ b, (deserializeCtCT b).1 = deserializeCt b
  /-- Functional equivalence of `serializeMsgCT`. -/
  serializeMsgCT_val : ∀ m, (serializeMsgCT m).1 = serializeMsg m
  /-- Functional equivalence of `deserializeMsgCT`. -/
  deserializeMsgCT_val : ∀ b, (deserializeMsgCT b).1 = deserializeMsg b
  /-- Constant-time trace invariance of `serializePkCT`. -/
  serializePkCT_ct : ∀ x₁ x₂, (serializePkCT x₁).2 = (serializePkCT x₂).2
  /-- Constant-time trace invariance of `deserializePkCT`. -/
  deserializePkCT_ct : ∀ b₁ b₂, (deserializePkCT b₁).2 = (deserializePkCT b₂).2
  /-- Constant-time trace invariance of `serializeCtCT`. -/
  serializeCtCT_ct : ∀ c₁ c₂, (serializeCtCT c₁).2 = (serializeCtCT c₂).2
  /-- Constant-time trace invariance of `deserializeCtCT`. -/
  deserializeCtCT_ct : ∀ b₁ b₂, (deserializeCtCT b₁).2 = (deserializeCtCT b₂).2
  /-- Constant-time trace invariance of `serializeMsgCT`. -/
  serializeMsgCT_ct : ∀ m₁ m₂, (serializeMsgCT m₁).2 = (serializeMsgCT m₂).2
  /-- Constant-time trace invariance of `deserializeMsgCT`. -/
  deserializeMsgCT_ct : ∀ b₁ b₂, (deserializeMsgCT b₁).2 = (deserializeMsgCT b₂).2

/-- Concrete constant-time Kopis-768 serialization codec (`992`-byte pk, `1088`-byte ct, `32`-byte
message). -/
def kopis768CodecCT : KopisCodecCT xiphos768Params :=
  { kopis768Codec with
    serializePkCT := fixedCostOpCT 992 serializePk768
    deserializePkCT := fixedCostOpCT 992 deserializePk768
    serializeCtCT := fixedCostOpCT 1088 serializeCt768
    deserializeCtCT := fixedCostOpCT 1088 deserializeCt768
    serializeMsgCT := fixedCostOpCT 32 serializeElem1
    deserializeMsgCT := fixedCostOpCT 32 deserializeElem1
    serializePkCT_val := fun _ => rfl
    deserializePkCT_val := fun _ => rfl
    serializeCtCT_val := fun _ => rfl
    deserializeCtCT_val := fun _ => rfl
    serializeMsgCT_val := fun _ => rfl
    deserializeMsgCT_val := fun _ => rfl
    serializePkCT_ct := fun x₁ x₂ =>
      (fixedCostOpCT_snd 992 serializePk768 x₁).trans (fixedCostOpCT_snd 992 serializePk768 x₂).symm
    deserializePkCT_ct := fun b₁ b₂ =>
      (fixedCostOpCT_snd 992 deserializePk768 b₁).trans (fixedCostOpCT_snd 992 deserializePk768 b₂).symm
    serializeCtCT_ct := fun c₁ c₂ =>
      (fixedCostOpCT_snd 1088 serializeCt768 c₁).trans (fixedCostOpCT_snd 1088 serializeCt768 c₂).symm
    deserializeCtCT_ct := fun b₁ b₂ =>
      (fixedCostOpCT_snd 1088 deserializeCt768 b₁).trans (fixedCostOpCT_snd 1088 deserializeCt768 b₂).symm
    serializeMsgCT_ct := fun m₁ m₂ =>
      (fixedCostOpCT_snd 32 serializeElem1 m₁).trans (fixedCostOpCT_snd 32 serializeElem1 m₂).symm
    deserializeMsgCT_ct := fun b₁ b₂ =>
      (fixedCostOpCT_snd 32 deserializeElem1 b₁).trans (fixedCostOpCT_snd 32 deserializeElem1 b₂).symm }

/-- Concrete constant-time Kopis-1024 serialization codec (`1312`-byte pk, `1472`-byte ct,
`32`-byte message). -/
def kopis1024CodecCT : KopisCodecCT xiphos1024Params :=
  { kopis1024Codec with
    serializePkCT := fixedCostOpCT 1312 serializePk1024
    deserializePkCT := fixedCostOpCT 1312 deserializePk1024
    serializeCtCT := fixedCostOpCT 1472 serializeCt1024
    deserializeCtCT := fixedCostOpCT 1472 deserializeCt1024
    serializeMsgCT := fixedCostOpCT 32 serializeElem1
    deserializeMsgCT := fixedCostOpCT 32 deserializeElem1
    serializePkCT_val := fun _ => rfl
    deserializePkCT_val := fun _ => rfl
    serializeCtCT_val := fun _ => rfl
    deserializeCtCT_val := fun _ => rfl
    serializeMsgCT_val := fun _ => rfl
    deserializeMsgCT_val := fun _ => rfl
    serializePkCT_ct := fun x₁ x₂ =>
      (fixedCostOpCT_snd 1312 serializePk1024 x₁).trans (fixedCostOpCT_snd 1312 serializePk1024 x₂).symm
    deserializePkCT_ct := fun b₁ b₂ =>
      (fixedCostOpCT_snd 1312 deserializePk1024 b₁).trans (fixedCostOpCT_snd 1312 deserializePk1024 b₂).symm
    serializeCtCT_ct := fun c₁ c₂ =>
      (fixedCostOpCT_snd 1472 serializeCt1024 c₁).trans (fixedCostOpCT_snd 1472 serializeCt1024 c₂).symm
    deserializeCtCT_ct := fun b₁ b₂ =>
      (fixedCostOpCT_snd 1472 deserializeCt1024 b₁).trans (fixedCostOpCT_snd 1472 deserializeCt1024 b₂).symm
    serializeMsgCT_ct := fun m₁ m₂ =>
      (fixedCostOpCT_snd 32 serializeElem1 m₁).trans (fixedCostOpCT_snd 32 serializeElem1 m₂).symm
    deserializeMsgCT_ct := fun b₁ b₂ =>
      (fixedCostOpCT_snd 32 deserializeElem1 b₁).trans (fixedCostOpCT_snd 32 deserializeElem1 b₂).symm }

/-- Constant-time Kopis `pkeDerivePublicKey` over `R_13` (`matVecMulCT`) and `R_10`
(`compressToR10CT`). -/
def kopisDerivePkCT (params : XiphosParams) (S : KopisSamplers params (Bytes 32))
    (codec : KopisCodecCT params) (s : VecR (ZMod params.q) params.n params.ℓ)
    (rho : Bytes 32) : CTComp (Bytes params.pkSize) :=
  CTComp.bind (fixedCostOpCT (params.ℓ * params.ℓ) S.genMat rho) fun A =>
  CTComp.bind (matVecMulCT (matTranspose A) s) fun prod =>
  CTComp.bind (compressToR10CT params prod) fun vecB =>
    codec.serializePkCT (vecB, rho)

/-- Functional equivalence of `kopisDerivePkCT` with `kopisParamPrimitives.derivePkFromRho`. -/
theorem kopisDerivePkCT_fst (params : XiphosParams) (S : KopisSamplers params (Bytes 32))
    (codec : KopisCodecCT params) (s : VecR (ZMod params.q) params.n params.ℓ)
    (rho : Bytes 32) :
    (kopisDerivePkCT params S codec s rho).1 =
      codec.serializePk ((pkeDerivePublicKey params S s rho).vecB, rho) := by
  simp only [kopisDerivePkCT, CTComp.bind_fst, fixedCostOpCT_fst, matVecMulCT_fst,
    compressToR10CT_fst, codec.serializePkCT_val, pkeDerivePublicKey, pkeKeyGenFromSamples]

/-- Constant-time trace invariance of `kopisDerivePkCT`. -/
theorem kopisDerivePkCT_ct (params : XiphosParams) (S : KopisSamplers params (Bytes 32))
    (codec : KopisCodecCT params) (s₁ s₂ : VecR (ZMod params.q) params.n params.ℓ)
    (rho₁ rho₂ : Bytes 32) :
    (kopisDerivePkCT params S codec s₁ rho₁).2 = (kopisDerivePkCT params S codec s₂ rho₂).2 := by
  simp only [kopisDerivePkCT, CTComp.bind_snd, fixedCostOpCT_snd, matVecMulCT_snd,
    compressToR10CT_snd]
  rw [codec.serializePkCT_ct]

/-- Constant-time Kopis `PkeEncrypt` over `R_13` (`matVecMulCT`), `R_10` (`compressToR10CT`,
`vecDotCT`), and `R_T` (`compressToRTCT`). -/
def kopisPkeEncryptCT (params : XiphosParams) (S : KopisSamplers params (Bytes 32))
    (codec : KopisCodecCT params) (r : Bytes 32) (pkBytes : Bytes params.pkSize)
    (msgBytes : Bytes 32) : CTComp (Bytes params.ctSize) :=
  CTComp.bind (codec.deserializePkCT pkBytes) fun u =>
  CTComp.bind (fixedCostOpCT (params.ℓ * params.ℓ) S.genMat u.2) fun A =>
  CTComp.bind (fixedCostOpCT params.ℓ S.genSecret r) fun s' =>
  CTComp.bind (codec.deserializeMsgCT msgBytes) fun m =>
  CTComp.bind (matVecMulCT A s') fun as' =>
  CTComp.bind (compressToR10CT params as') fun bPrime =>
  CTComp.bind (vecDotCT u.1 (vecMap (castQP params) s')) fun v =>
  CTComp.bind (compressToRTCT params (v - encodeMsgPoly params m)) fun cm =>
    codec.serializeCtCT ⟨bPrime, cm⟩

/-- Functional equivalence of `kopisPkeEncryptCT` with `kopisParamPrimitives.pkeEncrypt`. -/
theorem kopisPkeEncryptCT_fst (params : XiphosParams) (S : KopisSamplers params (Bytes 32))
    (codec : KopisCodecCT params) (r : Bytes 32) (pkBytes : Bytes params.pkSize)
    (msgBytes : Bytes 32) :
    (kopisPkeEncryptCT params S codec r pkBytes msgBytes).1 =
      let u := codec.deserializePk pkBytes
      codec.serializeCt (pkeEncrypt params S ⟨S.genMat u.2, u.1⟩
        (codec.deserializeMsg msgBytes) r) := by
  simp only [kopisPkeEncryptCT, CTComp.bind_fst, codec.deserializePkCT_val, fixedCostOpCT_fst,
    codec.deserializeMsgCT_val, matVecMulCT_fst, compressToR10CT_fst, vecDotCT_fst,
    compressToRTCT_fst, codec.serializeCtCT_val, pkeEncrypt, pkeEncryptFromNonce]

/-- Constant-time trace invariance of `kopisPkeEncryptCT`. -/
theorem kopisPkeEncryptCT_ct (params : XiphosParams) (S : KopisSamplers params (Bytes 32))
    (codec : KopisCodecCT params) (r₁ r₂ : Bytes 32) (pk₁ pk₂ : Bytes params.pkSize)
    (m₁ m₂ : Bytes 32) :
    (kopisPkeEncryptCT params S codec r₁ pk₁ m₁).2 =
      (kopisPkeEncryptCT params S codec r₂ pk₂ m₂).2 := by
  simp only [kopisPkeEncryptCT, CTComp.bind_snd, fixedCostOpCT_snd, matVecMulCT_snd,
    compressToR10CT_snd, vecDotCT_snd, compressToRTCT_snd]
  rw [codec.deserializePkCT_ct pk₁ pk₂, codec.deserializeMsgCT_ct m₁ m₂, codec.serializeCtCT_ct]

/-- Constant-time Kopis `PkeDecrypt` over `R_10` (`vecDotCT`, `shiftLeftFromTPoly`,
`decodeMsgPolyCT`). -/
def kopisPkeDecryptCT (params : XiphosParams) (codec : KopisCodecCT params)
    (s : VecR (ZMod params.q) params.n params.ℓ) (ctBytes : Bytes params.ctSize) :
    CTComp (Bytes 32) :=
  CTComp.bind (codec.deserializeCtCT ctBytes) fun ct =>
  CTComp.bind (vecDotCT ct.vecBPrime (vecMap (castQP params) s)) fun v =>
  CTComp.bind (decodeMsgPolyCT params (v - shiftLeftFromTPoly params ct.cm)) fun msg =>
    codec.serializeMsgCT msg

/-- Functional equivalence of `kopisPkeDecryptCT` with `kopisParamPrimitives.pkeDecrypt`. -/
theorem kopisPkeDecryptCT_fst (params : XiphosParams) (codec : KopisCodecCT params)
    (s : VecR (ZMod params.q) params.n params.ℓ) (ctBytes : Bytes params.ctSize) :
    (kopisPkeDecryptCT params codec s ctBytes).1 =
      codec.serializeMsg (pkeDecrypt params s (codec.deserializeCt ctBytes)) := by
  simp only [kopisPkeDecryptCT, CTComp.bind_fst, codec.deserializeCtCT_val, vecDotCT_fst,
    decodeMsgPolyCT_fst, codec.serializeMsgCT_val, pkeDecrypt]

/-- Constant-time trace invariance of `kopisPkeDecryptCT`. -/
theorem kopisPkeDecryptCT_ct (params : XiphosParams) (codec : KopisCodecCT params)
    (s₁ s₂ : VecR (ZMod params.q) params.n params.ℓ) (ctBytes : Bytes params.ctSize) :
    (kopisPkeDecryptCT params codec s₁ ctBytes).2 =
      (kopisPkeDecryptCT params codec s₂ ctBytes).2 := by
  simp only [kopisPkeDecryptCT, CTComp.bind_snd, vecDotCT_snd, decodeMsgPolyCT_snd]
  rw [codec.serializeMsgCT_ct]

/-- Build a concrete `NoteLayer` backed by an `AeadCTBundle` (branchless `symDecryptSelect`). -/
def noteLayerOfAead {P : XiphosPrimitives} {SymKey EncCt Plaintext Tag Note : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : P.K → SymKey) (extractDiv : Plaintext → P.D) (checkNote : Plaintext → Option Note) :
    NoteLayer P where
  Plaintext := Plaintext
  Note := Note
  EncCt := EncCt
  SymKey := SymKey
  kdf := kdf
  aeadDecrypt := aeadDecryptOf B
  extractDiv := extractDiv
  checkNote := checkNote

/-- **Concrete Kopis Stage-1 `Stage1CTOps` instantiation.** Wires `kopisDerivePkCT`,
`kopisPkeEncryptCT`, `kopisPkeDecryptCT`, `symDecryptSelect`, and public-cost hash wrappers
directly into `kopisXiphosPrimitives params codec.toKopisCodec H`. -/
def kopisStage1CTOps (params : XiphosParams) (codec : KopisCodecCT params)
    (H : KopisHashOracles params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey)
    (extractDiv : Plaintext → Bytes params.divLen)
    (checkNote : Plaintext → Option Note) :
    Stage1CTOps (kopisXiphosPrimitives params codec.toKopisCodec H)
      (noteLayerOfAead (P := kopisXiphosPrimitives params codec.toKopisCodec H)
        B kdf extractDiv checkNote) Epk where
  zeroPlaintext := B.zeroPlaintext
  expandSkCT _ sk :=
    CTComp.bind (emit (LeakEvent.varTimeOp opExpandSk params.skSize)) fun _ =>
      let t := H.H_kg sk
      CTComp.bind (fixedCostOpCT params.ℓ H.samplers.genSecret t.2.1) fun s =>
        CTComp.pure { s := s, z := t.2.2, matSeed := t.1 }
  pkeDecryptCT _ s ct := kopisPkeDecryptCT params codec s ct
  hCtCT _ ct :=
    CTComp.bind (emit (LeakEvent.varTimeOp opHCt params.ctSize)) fun _ =>
      CTComp.pure (H.H_ct ct)
  hSsCT _ m cth :=
    CTComp.bind (emit (LeakEvent.varTimeOp opHSs 64)) fun _ =>
      CTComp.pure (H.H_ss m cth)
  hFbCT _ z cth :=
    CTComp.bind (emit (LeakEvent.varTimeOp opHFb 64)) fun _ =>
      CTComp.pure (H.H_fb z cth)
  kdfCT _ k :=
    CTComp.bind (emit (LeakEvent.varTimeOp opKdf 32)) fun _ =>
      CTComp.pure (kdf k)
  symDecryptCT _ symKey cEnc := symDecryptSelect B symKey cEnc
  extractDivCT _ pt :=
    CTComp.bind (emit (LeakEvent.varTimeOp opExtractDiv params.divLen)) fun _ =>
      CTComp.pure (extractDiv pt)
  hDivCT _ ms d :=
    CTComp.bind (emit (LeakEvent.varTimeOp opHDiv (32 + params.divLen))) fun _ =>
      CTComp.pure (H.H_div ms d)
  derivePkFromRhoCT _ s rho := kopisDerivePkCT params H.samplers codec s rho
  hPkCT _ pk :=
    CTComp.bind (emit (LeakEvent.varTimeOp opHPk params.pkSize)) fun _ =>
      CTComp.pure (H.H_pk pk)
  hFoCT _ m pkh :=
    CTComp.bind (emit (LeakEvent.varTimeOp opHFo 64)) fun _ =>
      CTComp.pure (H.H_fo m pkh)
  pkeEncryptCT _ r pk m := kopisPkeEncryptCT params H.samplers codec r pk m
  expandSkCT_val _ _ := rfl
  pkeDecryptCT_val _ s ct := kopisPkeDecryptCT_fst params codec s ct
  hCtCT_val _ _ := rfl
  hSsCT_val _ _ _ := rfl
  hFbCT_val _ _ _ := rfl
  kdfCT_val _ _ := rfl
  symDecryptCT_val _ k cEnc := symDecryptSelect_fst B k cEnc
  extractDivCT_val _ _ := rfl
  hDivCT_val _ _ _ := rfl
  derivePkFromRhoCT_val _ s rho := kopisDerivePkCT_fst params H.samplers codec s rho
  hPkCT_val _ _ := rfl
  hFoCT_val _ _ _ := rfl
  pkeEncryptCT_val _ r pk m := kopisPkeEncryptCT_fst params H.samplers codec r pk m
  expandSkCT_ct _ _ _ := by simp [fixedCostOpCT_snd]
  pkeDecryptCT_ct _ s₁ s₂ ct := kopisPkeDecryptCT_ct params codec s₁ s₂ ct
  hSsCT_ct _ _ _ _ _ := rfl
  hFbCT_ct _ _ _ _ _ := rfl
  kdfCT_ct _ _ _ := rfl
  symDecryptCT_ct _ k₁ k₂ cEnc := sym_decrypt_select_isCT B cEnc k₁ k₂
  extractDivCT_ct _ _ _ := rfl
  hDivCT_ct _ _ _ _ _ := rfl
  derivePkFromRhoCT_ct _ s₁ s₂ rho₁ rho₂ := kopisDerivePkCT_ct params H.samplers codec s₁ s₂ rho₁ rho₂
  hPkCT_ct _ _ _ := rfl
  hFoCT_ct _ _ _ _ _ := rfl
  pkeEncryptCT_ct _ r₁ r₂ pk₁ pk₂ m₁ m₂ := kopisPkeEncryptCT_ct params H.samplers codec r₁ r₂ pk₁ pk₂ m₁ m₂

/-- **Concrete Kopis Stage-1 functional equivalence** for every `XiphosParams`. -/
theorem kopis_stage1_u12_val_eq (params : XiphosParams) (codec : KopisCodecCT params)
    (H : KopisHashOracles params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey) (extractDiv : Plaintext → Bytes params.divLen)
    (checkNote : Plaintext → Option Note)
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
    (H : KopisHashOracles params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey) (extractDiv : Plaintext → Bytes params.divLen)
    (checkNote : Plaintext → Option Note) :
    IsCT (stage1U12CT (kopisStage1CTOps params codec H B kdf extractDiv checkNote (Epk := Epk))) :=
  stage1_u12_isCT _

/-- **Xiphos-768 (`R_10`/`R_13`) concrete Stage-1 constant-time non-interference.** -/
theorem kopis768_stage1_u12_isCT (H : KopisHashOracles xiphos768Params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey) (extractDiv : Plaintext → Bytes 11)
    (checkNote : Plaintext → Option Note) :
    IsCT (stage1U12CT
      (kopisStage1CTOps xiphos768Params kopis768CodecCT H B kdf extractDiv checkNote (Epk := Epk))) :=
  kopis_stage1_u12_isCT xiphos768Params kopis768CodecCT H B kdf extractDiv checkNote

/-- **Xiphos-1024 (`R_10`/`R_13`) concrete Stage-1 constant-time non-interference.** -/
theorem kopis1024_stage1_u12_isCT (H : KopisHashOracles xiphos1024Params)
    {SymKey EncCt Plaintext Tag Note Epk : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : Bytes 32 → SymKey) (extractDiv : Plaintext → Bytes 11)
    (checkNote : Plaintext → Option Note) :
    IsCT (stage1U12CT
      (kopisStage1CTOps xiphos1024Params kopis1024CodecCT H B kdf extractDiv checkNote (Epk := Epk))) :=
  kopis_stage1_u12_isCT xiphos1024Params kopis1024CodecCT H B kdf extractDiv checkNote

end Xiphos.Leakage
