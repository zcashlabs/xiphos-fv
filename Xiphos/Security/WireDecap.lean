module

public import Xiphos.Security.Model

@[expose] public section

/-!
# Wire-output parsing, replay relations, and independent note context

Connects raw Zcash hybrid note wire outputs to the projected `DecapQuery` model in
`Xiphos.Security.Model`. Keeps the original ephemeral-key byte string `epkBytes` fed to the
KDF separate from the parsed curve point `epk : T.Epk`, and passes per-query note context
`(oldNf, cm)` independently to Stage-2 validation.

## Main objects

* `WireDecapInput` (aliased as `RawWireQuery`), `WireCodec`, and `parseWireOutput` — raw wire
  inputs, field decoders with a canonical `epk` re-encoder, and pre-Stage-1 parsing returning
  `WireParseOutcome.botMalformed` on framing or field-decoding failure.
* `exactWireReplayRel`, `projectedTripleReplayRel`, and `ctXReplayRel` — replay guards comparing
  full raw wire outputs, projected `(epk, aeadCt, ctX)` triples (`Model.decapU12Oracle`), or
  `ctX` only (`ImplicitHq.implicitHqRecordedOracle` and `UnifiedROM.guardCtStar`).
* `wireDecapU12`, `wireDecapU12Comp`, and `wireDecapOracle` — wire-level experimental U-12
  decapsulation (4-outcome `WireU12Outcome`) and its replay-guarded oracle.

## Main results

* `wireDecapU12_eq_decapU12With_of_parse` and `wireDecapOracle_projected_eq_decapU12Oracle` —
  *proven* single-query result-equality projections to `decapU12With` and `decapU12Oracle` under
  canonical `epkBytes`, matching KDF values, and `hCheck` (not constant-time evidence).
* `wireDecapU12Comp_malformed_eq` — *proven* zero-oracle-query rejection on `botMalformed`.
* `exactWireReplayRel_implies_projectedTriple` — *proven* when `qStar` parses cleanly.
* `wire_exact_to_projected_toOption_prob_le` — *proven* two-sided distinguishing bound between
  two wire-level replay rules (`exactWireReplayRel` vs `projectedTripleReplayRel`) under
  `toOption` (collapsing `botStage1`, `botStage2`, and `botMalformed` to `none`), bounded by
  `εNoteBind + εEpkNonCanon + εFieldNonCanon`.
* `wire_exact_to_projectedStage2_prob_le` — *proven* 4-outcome analogue when context-mutated
  challenge replays return `botStage2` instead of `botStage1` (its `hNoteBind` charges every
  outcome other than `botStage2`, including `botStage1` challenge Stage-1 rejection).
* `wire_exact_ne_projected_stage1_on_mutated_ctx` — *proven* separation showing that for 4-outcome
  experimental U-12, mutating `(oldNf, cm)` on a Stage-1-valid challenge yields `botStage2` under
  `exactWireReplayRel` versus `botStage1` under `projectedTripleReplayRel`, even with canonical
  decoders and perfect Stage-2 note-context binding.
* Concrete witnesses exercising `botMalformed`, `botStage1`, `botStage2`, `note`, mutated
  `(oldNf, cm)`, non-canonical `epkBytes`, and `projectedTripleReplayRel` vs `ctXReplayRel`.

## Scope and honest gaps

Result equality only: this module does not model constant-time execution, dummy fallback queries
for `H_fb`, or the drafted pre-validation closure order. The projection equalities are
single-query lemmas: `alg.checkNote` omits `(oldNf, cm)`, so `hCheck` cannot hold across two
queries with distinct `(oldNf, cm)` when Stage-2 validation binds context. `WireCcaAdversary`
receives no public view or challenge, `roQuery` takes `(xiphosOracleSpec T).domain` (parsed
`T.Epk` on `.H_KDF`, not raw `epkBytes`), and `formatTag` is adversary-supplied rather than
derived from bytes. The probabilistic replay bounds compare two wire-level replay rules over
arbitrary static `envDist` distributions (no multi-query reduction to `Model.CcaAdversary` or
`UnifiedROM`) and leave non-canonical decoding and note-context binding as explicit bad events
rather than reducing them to concrete Zcash cryptographic primitives.
-/

namespace Xiphos.Security

open Xiphos.Oracle
open scoped ENNReal

/-! ## Raw wire inputs, codec, and pre-Stage-1 parser -/

/-- Framing status tag attached to a raw wire output before field decoding runs. -/
inductive WireFormatTag where
  /-- Well-formed wire framing (still subject to per-field decoding checks). -/
  | wellFormed
  /-- Truncated or oversized wire frame rejected before Stage 1. -/
  | badLength
  /-- Unparseable framing or header encoding rejected before Stage 1. -/
  | badEncoding
  deriving DecidableEq, Repr

/-- Raw wire-level input to hybrid U-12 note decapsulation. Keeps the original `epkBytes` fed
to the KDF separate from the parsed `T.Epk`, and supplies independent per-query `(oldNf, cm)`. -/
structure WireDecapInput (EpkBytes Nf Cm AeadCtBytes CtXBytes : Type) where
  /-- Original serialized ephemeral public key bytes passed verbatim to the KDF. -/
  epkBytes : EpkBytes
  /-- Spent-note nullifier context byte string (`oldNf` / Orchard `rho` context). -/
  oldNf : Nf
  /-- Wire note commitment byte string (`cm*`). -/
  cm : Cm
  /-- Raw enclosing AEAD ciphertext bytes (`C^enc`). -/
  aeadCtBytes : AeadCtBytes
  /-- Raw Xiphos KEM ciphertext bytes (`ct_X`). -/
  ctXBytes : CtXBytes
  /-- Wire framing status checked before Stage-1 decryption. -/
  formatTag : WireFormatTag

/-- Alias matching the raw-wire-query naming convention. -/
abbrev RawWireQuery := WireDecapInput

/-- Wire-format field decoders and canonical `epk` re-encoder linking raw wire inputs to `T`. -/
structure WireCodec (T : XiphosTypes) (EpkBytes Nf Cm AeadCtBytes CtXBytes : Type) where
  /-- Parse raw `epkBytes` into a classical ephemeral public key (`abst_G`). -/
  parseEpk : EpkBytes → Option T.Epk
  /-- Canonical serialization of a classical ephemeral public key (`LEBS2OSP ∘ repr_G`). -/
  encodeEpk : T.Epk → EpkBytes
  /-- Parse raw AEAD ciphertext bytes into `T.AeadCt`. -/
  parseAeadCt : AeadCtBytes → Option T.AeadCt
  /-- Parse raw Xiphos KEM ciphertext bytes into `T.Ct`. -/
  parseCtX : CtXBytes → Option T.Ct
  /-- Validate raw nullifier context bytes before Stage 1 (no cross-check with plaintext). -/
  parseNf : Nf → Option Nf
  /-- Validate raw note commitment bytes before Stage 1 (no cross-check with plaintext). -/
  parseCm : Cm → Option Cm

/-- `epkBytes` is a canonical encoding of `epk`: it decodes to `epk` and re-encodes verbatim. -/
def IsCanonicalEpk {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (epkBytes : EpkBytes) (epk : T.Epk) : Prop :=
  codec.parseEpk epkBytes = some epk ∧ codec.encodeEpk epk = epkBytes

/-- `parseEpk` accepts only canonical encodings (implies injectivity on accepted bytes). -/
def EpkParserCanonical {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  ∀ b epk, codec.parseEpk b = some epk → codec.encodeEpk epk = b

/-- Two byte strings decoding to the same `epk` must coincide under `EpkParserCanonical`. -/
theorem EpkParserCanonical.eq_of_parse_eq {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    {codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes}
    (hcan : EpkParserCanonical codec) {b₁ b₂ : EpkBytes} {epk : T.Epk}
    (h₁ : codec.parseEpk b₁ = some epk) (h₂ : codec.parseEpk b₂ = some epk) : b₁ = b₂ := by
  rw [← hcan b₁ epk h₁, hcan b₂ epk h₂]

/-- `parseAeadCt` is injective on accepted byte strings (no non-canonical `aeadCtBytes`). -/
def AeadCtParserInjective {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  ∀ {b₁ b₂ : AeadCtBytes} {c : T.AeadCt},
    codec.parseAeadCt b₁ = some c → codec.parseAeadCt b₂ = some c → b₁ = b₂

/-- `parseCtX` is injective on accepted byte strings (no non-canonical `ctXBytes`). -/
def CtXParserInjective {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  ∀ {b₁ b₂ : CtXBytes} {ct : T.Ct},
    codec.parseCtX b₁ = some ct → codec.parseCtX b₂ = some ct → b₁ = b₂

/-- Successfully parsed wire output retaining original `epkBytes` separately from `epk` and
independent per-query note context `(oldNf, cm)`. -/
structure ParsedWireOutput (T : XiphosTypes) (EpkBytes Nf Cm : Type) where
  /-- Original ephemeral public key bytes preserved for the KDF. -/
  epkBytes : EpkBytes
  /-- Parsed classical ephemeral public key used by `KA.Agree`. -/
  epk : T.Epk
  /-- Validated spent-note nullifier context byte string. -/
  oldNf : Nf
  /-- Validated wire note commitment byte string (`cm*`). -/
  cm : Cm
  /-- Parsed enclosing AEAD ciphertext. -/
  aeadCt : T.AeadCt
  /-- Parsed Xiphos KEM ciphertext. -/
  ctX : T.Ct

/-- Project a parsed wire output down to the `(epk, aeadCt, ctX)` triple used by `DecapQuery`. -/
def ParsedWireOutput.toDecapQuery {T : XiphosTypes} {EpkBytes Nf Cm : Type}
    (p : ParsedWireOutput T EpkBytes Nf Cm) : DecapQuery T :=
  ⟨p.epk, p.aeadCt, p.ctX⟩

/-- Outcome of pre-Stage-1 wire-output parsing. -/
inductive WireParseOutcome (α : Type) where
  /-- Framing or field decoding failed before Stage-1 decryption. -/
  | botMalformed
  /-- All wire fields parsed cleanly into `val`. -/
  | parsed (val : α)
  deriving DecidableEq, Repr

/-- Parse a raw wire output before Stage 1, rejecting bad framing tags or undecodable fields
with `botMalformed` while preserving original `raw.epkBytes` verbatim. -/
def parseWireOutput {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) :
    WireParseOutcome (ParsedWireOutput T EpkBytes Nf Cm) :=
  match raw.formatTag with
  | .badLength | .badEncoding => .botMalformed
  | .wellFormed =>
    match codec.parseEpk raw.epkBytes, codec.parseNf raw.oldNf, codec.parseCm raw.cm,
        codec.parseAeadCt raw.aeadCtBytes, codec.parseCtX raw.ctXBytes with
    | some epk, some oldNf, some cm, some aeadCt, some ctX =>
      .parsed ⟨raw.epkBytes, epk, oldNf, cm, aeadCt, ctX⟩
    | _, _, _, _, _ => .botMalformed

/-- A successfully parsed wire output necessarily had `formatTag = .wellFormed`, preserved
`raw.epkBytes` verbatim, and decoded `epk`, `oldNf`, `cm`, `aeadCt`, and `ctX`. -/
theorem parseWireOutput_eq_parsed_iff {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (p : ParsedWireOutput T EpkBytes Nf Cm) :
    parseWireOutput codec raw = .parsed p ↔
      raw.formatTag = .wellFormed ∧
      p.epkBytes = raw.epkBytes ∧
      codec.parseEpk raw.epkBytes = some p.epk ∧
      codec.parseNf raw.oldNf = some p.oldNf ∧
      codec.parseCm raw.cm = some p.cm ∧
      codec.parseAeadCt raw.aeadCtBytes = some p.aeadCt ∧
      codec.parseCtX raw.ctXBytes = some p.ctX := by
  unfold parseWireOutput
  cases hf : raw.formatTag with
  | badLength => simp
  | badEncoding => simp
  | wellFormed =>
    cases he : codec.parseEpk raw.epkBytes <;>
    cases hn : codec.parseNf raw.oldNf <;>
    cases hc : codec.parseCm raw.cm <;>
    cases ha : codec.parseAeadCt raw.aeadCtBytes <;>
    cases hx : codec.parseCtX raw.ctXBytes <;>
    cases p <;> simp [eq_comm]

/-! ## Four-outcome wire U-12 observable -/

/-- Four-outcome observable for wire-level experimental U-12 decapsulation, distinguishing
pre-Stage-1 malformed rejection from Stage-1, Stage-2, and accepted note outcomes. -/
inductive WireU12Outcome (α : Type) where
  /-- Rejected during wire parsing before Stage-1 decryption. -/
  | botMalformed
  /-- Rejected in Stage 1 (AEAD decryption or Xiphos FO re-encryption failed). -/
  | botStage1
  /-- Passed Stage 1, then rejected in Stage-2 note checks. -/
  | botStage2
  /-- Passed parsing, Stage 1, and Stage 2, releasing the validated note. -/
  | note (val : α)
  deriving DecidableEq, Repr

/-- Embed a 3-outcome `U12Outcome` into `WireU12Outcome` (never producing `botMalformed`). -/
def WireU12Outcome.ofU12Outcome {α : Type} : U12Outcome α → WireU12Outcome α
  | .botStage1 => .botStage1
  | .botStage2 => .botStage2
  | .note val => .note val

/-- Collapse `botMalformed` into `botStage1` to obtain the 3-outcome `U12Outcome`. -/
def WireU12Outcome.collapseMalformed {α : Type} : WireU12Outcome α → U12Outcome α
  | .botMalformed | .botStage1 => .botStage1
  | .botStage2 => .botStage2
  | .note val => .note val

/-- Erase all three rejection tags to obtain the standard note-decryption result `Option α`. -/
def WireU12Outcome.toOption {α : Type} : WireU12Outcome α → Option α
  | .botMalformed | .botStage1 | .botStage2 => none
  | .note val => some val

/-- `collapseMalformed ∘ ofU12Outcome = id`. -/
@[simp] theorem WireU12Outcome.collapseMalformed_ofU12Outcome {α : Type} (o : U12Outcome α) :
    (WireU12Outcome.ofU12Outcome o).collapseMalformed = o := by
  cases o <;> rfl

/-- `toOption` on an embedded `U12Outcome` agrees with `U12Outcome.toOption`. -/
@[simp] theorem WireU12Outcome.toOption_ofU12Outcome {α : Type} (o : U12Outcome α) :
    (WireU12Outcome.ofU12Outcome o).toOption = o.toOption := by
  cases o <;> rfl

/-! ## Replay relations and strictness hierarchy -/

/-- Replay predicate returning `true` when candidate wire input `q` is blocked as a replay of
challenge wire input `qStar`. -/
abbrev WireReplayRel (EpkBytes Nf Cm AeadCtBytes CtXBytes : Type) :=
  WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes →
    WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes → Bool

/-- Exact wire replay relation comparing every raw field: `epkBytes`, `oldNf`, `cm`,
`aeadCtBytes`, `ctXBytes`, and `formatTag`. -/
def exactWireReplayRel {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (q qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Bool :=
  decide (q.epkBytes = qStar.epkBytes ∧ q.oldNf = qStar.oldNf ∧ q.cm = qStar.cm ∧
    q.aeadCtBytes = qStar.aeadCtBytes ∧ q.ctXBytes = qStar.ctXBytes ∧
    q.formatTag = qStar.formatTag)

/-- `exactWireReplayRel q qStar = true` holds iff `q` and `qStar` are identical wire inputs. -/
theorem exactWireReplayRel_eq_true_iff {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (q qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) :
    exactWireReplayRel q qStar = true ↔ q = qStar := by
  cases q; cases qStar; simp [exactWireReplayRel]

/-- Projected-triple replay relation comparing parsed `(epk, aeadCt, ctX)` only, matching
`Model.decapU12Oracle`'s `q = challenge` check. Returns `false` if either input fails parsing. -/
def projectedTripleReplayRel {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (q qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Bool :=
  match parseWireOutput codec q, parseWireOutput codec qStar with
  | .parsed p, .parsed pStar => decide (p.toDecapQuery = pStar.toDecapQuery)
  | _, _ => false

/-- `ctX`-only replay relation comparing parsed `ctX` only, matching Wave 11's
`ImplicitHq.implicitHqRecordedOracle` (`q.ctX = qStar.ctX`) and `UnifiedROM.guardCtStar`. -/
def ctXReplayRel {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (q qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Bool :=
  match parseWireOutput codec q, parseWireOutput codec qStar with
  | .parsed p, .parsed pStar => decide (p.ctX = pStar.ctX)
  | _, _ => false

/-- When `qStar` parses cleanly, `exactWireReplayRel` implies `projectedTripleReplayRel`. -/
theorem exactWireReplayRel_implies_projectedTriple {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    {q qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    {pStar : ParsedWireOutput T EpkBytes Nf Cm}
    (hpStar : parseWireOutput codec qStar = .parsed pStar)
    (h : exactWireReplayRel q qStar = true) :
    projectedTripleReplayRel codec q qStar = true := by
  have heq : q = qStar := (exactWireReplayRel_eq_true_iff q qStar).mp h
  subst heq; simp [projectedTripleReplayRel, hpStar]

/-- Unconditionally, `projectedTripleReplayRel` implies `ctXReplayRel`. -/
theorem projectedTripleReplayRel_implies_ctX {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    {q qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    (h : projectedTripleReplayRel codec q qStar = true) :
    ctXReplayRel codec q qStar = true := by
  unfold projectedTripleReplayRel at h; unfold ctXReplayRel
  cases hq : parseWireOutput codec q <;> cases hs : parseWireOutput codec qStar <;>
    simp [hq, hs] at h ⊢
  exact congrArg DecapQuery.ctX h

/-! ## Wire-level KDF, oracle spec, decapsulation, and oracle wrappers -/

/-- Hybrid note KDF keyed on raw `epkBytes` rather than parsed `T.Epk`. -/
abbrev WireKdfFn (T : XiphosTypes) (EpkBytes : Type) :=
  T.ClassicalSS → EpkBytes → T.SharedSecret → T.AeadKey

/-- Stage-2 note validation receiving `ivkC`, original `epkBytes`, parsed `epk`, independent
per-query `(oldNf, cm)`, and decrypted plaintext `pt`. -/
abbrev WireNoteChecker (T : XiphosTypes) (EpkBytes Nf Cm : Type) :=
  T.ClassicalIvk → EpkBytes → T.Epk → Nf → Cm → T.Plaintext → Option T.Note

/-- Random-oracle specification identical to `xiphosOracleSpec T` except `.H_KDF` takes raw
`epkBytes` rather than parsed `T.Epk`, modeling the draft rule to hash original field bytes. -/
abbrev wireOracleSpec (T : XiphosTypes) (EpkBytes : Type) : OracleSpec XiphosOracleId where
  domain
    | .H_div => T.Seed × T.Div
    | .H_ct => T.Ct
    | .H_ss => T.Msg × T.CtHash
    | .H_fb => T.Seed × T.CtHash
    | .H_pk => T.Pk
    | .H_FO => T.Msg × T.PkHash
    | .H_KDF => T.ClassicalSS × EpkBytes × T.SharedSecret
  range
    | .H_div => T.Seed
    | .H_ct => T.CtHash
    | .H_ss => T.SharedSecret
    | .H_fb => T.Seed
    | .H_pk => T.PkHash
    | .H_FO => T.FoRand
    | .H_KDF => T.AeadKey

/-- Project `wireOracleSpec` tables to `xiphosOracleSpec` tables using `encodeEpk` on `.H_KDF`. -/
def projectWireTables {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (wO : (wireOracleSpec T EpkBytes).Tables) : (xiphosOracleSpec T).Tables
  | .H_div, x => wO .H_div x
  | .H_ct, x => wO .H_ct x
  | .H_ss, x => wO .H_ss x
  | .H_fb, x => wO .H_fb x
  | .H_pk, x => wO .H_pk x
  | .H_FO, x => wO .H_FO x
  | .H_KDF, (ecdhSS, epk, ssX) => wO .H_KDF (ecdhSS, codec.encodeEpk epk, ssX)

/-- Wire-level experimental U-12 decapsulation. Parses `raw` before Stage 1 (returning
`botMalformed` on failure), feeds verbatim `p.epkBytes` into `wireKdf`, runs Stage-1 AEAD and
FO checks on parsed `(p.aeadCt, p.ctX)`, and passes `(p.epkBytes, p.epk, p.oldNf, p.cm)` to
Stage-2 `checkNoteWithCtx`. -/
def wireDecapU12 {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : WireU12Outcome T.Note :=
  match parseWireOutput codec raw with
  | .botMalformed => .botMalformed
  | .parsed p =>
    let m := alg.pkeDecrypt s p.ctX
    let cth := O .H_ct p.ctX
    let ssX := O .H_ss (m, cth)
    let ecdhSS := alg.kaAgree ivkC p.epk
    let kEnc := wireKdf ecdhSS p.epkBytes ssX
    match alg.aeadDecrypt kEnc p.aeadCt with
    | none => .botStage1
    | some pt =>
      let d := alg.extractDiv pt
      let pkD := alg.derivePk s (rhoOf d)
      let pkhD := O .H_pk pkD
      let rPrime := O .H_FO (m, pkhD)
      let ctPrime := alg.pkeEncrypt rPrime pkD m
      if p.ctX = ctPrime then
        match checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt with
        | none => .botStage2
        | some n => .note n
      else
        .botStage1

/-- Wire-level experimental U-12 decapsulation as a `MultiOracleComp` over `wireOracleSpec`, so
the `.H_KDF` query in the trace visibly carries original `p.epkBytes` and malformed inputs emit
zero oracle queries. -/
def wireDecapU12Comp {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) :
    MultiOracleComp (wireOracleSpec T EpkBytes) (WireU12Outcome T.Note) :=
  match parseWireOutput codec raw with
  | .botMalformed => .pure .botMalformed
  | .parsed p =>
    let m := alg.pkeDecrypt s p.ctX
    let ecdhSS := alg.kaAgree ivkC p.epk
    .query .H_ct p.ctX fun cth =>
    .query .H_ss (m, cth) fun ssX =>
    .query .H_KDF (ecdhSS, p.epkBytes, ssX) fun kEnc =>
    match alg.aeadDecrypt kEnc p.aeadCt with
    | none => .pure .botStage1
    | some pt =>
      let d := alg.extractDiv pt
      let pkD := alg.derivePk s (rhoOf d)
      .query .H_pk pkD fun pkhD =>
      .query .H_FO (m, pkhD) fun rPrime =>
      let ctPrime := alg.pkeEncrypt rPrime pkD m
      if p.ctX = ctPrime then
        match checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt with
        | none => .pure .botStage2
        | some n => .pure (.note n)
      else
        .pure .botStage1

/-- Replay-parameterized wire-level U-12 oracle: returns `botStage1` whenever `replay raw qStar`
holds, and otherwise delegates to `wireDecapU12`. -/
def wireDecapOracle {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    (replay : WireReplayRel EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : WireU12Outcome T.Note :=
  if replay raw qStar then .botStage1
  else wireDecapU12 alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O raw

/-- Projected wire oracle that rejects exact wire replays with `botStage1` and context- or
encoding-mutated replays of the challenge `(epk, aeadCt, ctX)` triple with `botStage2`. -/
def wireDecapProjectedStage2Oracle {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    (qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : WireU12Outcome T.Note :=
  if exactWireReplayRel raw qStar then .botStage1
  else if projectedTripleReplayRel codec raw qStar then .botStage2
  else wireDecapU12 alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O raw

/-! ## Projection theorems to `decapU12With` and `decapU12Oracle` -/

/-- On malformed wire input, `wireDecapU12` returns `botMalformed` before Stage 1. -/
theorem wireDecapU12_botMalformed {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    {raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    (hmal : parseWireOutput codec raw = .botMalformed) :
    wireDecapU12 alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O raw = .botMalformed := by
  simp [wireDecapU12, hmal]

/-- On malformed wire input, `wireDecapU12Comp` returns `botMalformed` and emits zero oracle
queries on every fixed table `wO`. -/
theorem wireDecapU12Comp_malformed_eq {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (wO : (wireOracleSpec T EpkBytes).Tables)
    {raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    (hmal : parseWireOutput codec raw = .botMalformed) :
    (wireDecapU12Comp alg codec checkNoteWithCtx s rhoOf ivkC raw).runTables wO = .botMalformed ∧
    (wireDecapU12Comp alg codec checkNoteWithCtx s rhoOf ivkC raw).queries wO = [] := by
  simp [wireDecapU12Comp, hmal, MultiOracleComp.runTables, MultiOracleComp.queries]

/-- Evaluating `wireDecapU12Comp` on fixed `wireOracleSpec` tables `wO` agrees with
`wireDecapU12` over `projectWireTables codec wO` and
`wireKdf := fun e b k => wO .H_KDF (e, b, k)`. -/
theorem wireDecapU12Comp_runTables_eq_wireDecapU12 {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (wO : (wireOracleSpec T EpkBytes).Tables)
    (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) :
    (wireDecapU12Comp alg codec checkNoteWithCtx s rhoOf ivkC raw).runTables wO =
      wireDecapU12 alg codec checkNoteWithCtx (fun e b k => wO .H_KDF (e, b, k))
        s rhoOf ivkC (projectWireTables codec wO) raw := by
  unfold wireDecapU12Comp wireDecapU12
  cases parseWireOutput codec raw with
  | botMalformed => rfl
  | parsed p =>
    dsimp only [MultiOracleComp.runTables, projectWireTables]
    cases alg.aeadDecrypt (wO .H_KDF (alg.kaAgree ivkC p.epk, p.epkBytes,
        wO .H_ss (alg.pkeDecrypt s p.ctX, wO .H_ct p.ctX))) p.aeadCt with
    | none => rfl
    | some pt =>
      dsimp only [MultiOracleComp.runTables, projectWireTables]
      split_ifs
      · cases checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt <;> rfl
      · rfl

/-- **Wire-to-model projection theorem (result equality only).** Whenever `raw` parses to `p`,
`p.epkBytes` is a canonical encoding of `p.epk`, `wireKdf` agrees with `O .H_KDF` on canonical
encodings, and `checkNoteWithCtx` agrees with `alg.checkNote`, `wireDecapU12` equals
`decapU12With` on `botStage1`, `botStage2`, and `note` (malformed inputs are handled by
`wireDecapU12_botMalformed`; this does not certify constant time or dummy execution). -/
theorem wireDecapU12_eq_decapU12With_of_parse {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    {raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    {p : ParsedWireOutput T EpkBytes Nf Cm}
    (hp : parseWireOutput codec raw = .parsed p)
    (hcanon : IsCanonicalEpk codec p.epkBytes p.epk)
    (hKdfCanon : ∀ ecdhSS epk ssX,
      wireKdf ecdhSS (codec.encodeEpk epk) ssX = O .H_KDF (ecdhSS, epk, ssX))
    (hCheck : ∀ pt,
      checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt = alg.checkNote ivkC p.epk pt) :
    wireDecapU12 alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O raw =
      WireU12Outcome.ofU12Outcome (decapU12With alg s rhoOf ivkC O p.toDecapQuery) := by
  have hKdf : ∀ ecdhSS ssX, wireKdf ecdhSS p.epkBytes ssX = O .H_KDF (ecdhSS, p.epk, ssX) :=
    fun ecdhSS ssX => by rw [← hcanon.2]; exact hKdfCanon ecdhSS p.epk ssX
  simp only [wireDecapU12, hp, decapU12With, ParsedWireOutput.toDecapQuery, hKdf]
  cases alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC p.epk, p.epk,
      O .H_ss (alg.pkeDecrypt s p.ctX, O .H_ct p.ctX))) p.aeadCt with
  | none => rfl
  | some pt =>
    dsimp only
    by_cases hct : p.ctX =
        alg.pkeEncrypt (O .H_FO (alg.pkeDecrypt s p.ctX,
          O .H_pk (alg.derivePk s (rhoOf (alg.extractDiv pt)))))
          (alg.derivePk s (rhoOf (alg.extractDiv pt))) (alg.pkeDecrypt s p.ctX)
    · trans (match checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt with
        | none => .botStage2 | some n => .note n)
      · exact ite_eq_left hct
      · rw [hCheck pt]; symm
        trans WireU12Outcome.ofU12Outcome (match alg.checkNote ivkC p.epk pt with
          | none => .botStage2 | some n => .note n)
        · exact congrArg WireU12Outcome.ofU12Outcome (ite_eq_left hct)
        · cases alg.checkNote ivkC p.epk pt <;> rfl
    · exact (ite_eq_right hct).trans
        (congrArg WireU12Outcome.ofU12Outcome (ite_eq_right hct : _ = U12Outcome.botStage1)).symm

/-- Collapsing `botMalformed` after `wireDecapU12_eq_decapU12With_of_parse` recovers `decapU12With`
directly as a 3-outcome `U12Outcome`. -/
theorem wireDecapU12_collapse_eq_decapU12With_of_parse {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    {raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    {p : ParsedWireOutput T EpkBytes Nf Cm}
    (hp : parseWireOutput codec raw = .parsed p)
    (hcanon : IsCanonicalEpk codec p.epkBytes p.epk)
    (hKdfCanon : ∀ ecdhSS epk ssX,
      wireKdf ecdhSS (codec.encodeEpk epk) ssX = O .H_KDF (ecdhSS, epk, ssX))
    (hCheck : ∀ pt,
      checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt = alg.checkNote ivkC p.epk pt) :
    (wireDecapU12 alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O raw).collapseMalformed =
      decapU12With alg s rhoOf ivkC O p.toDecapQuery := by
  rw [wireDecapU12_eq_decapU12With_of_parse alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
    hp hcanon hKdfCanon hCheck, WireU12Outcome.collapseMalformed_ofU12Outcome]

/-- Under `projectedTripleReplayRel`, `wireDecapOracle` projects verbatim to
`Model.decapU12Oracle` (result equality only) when `qStar` and `raw` parse cleanly and satisfy
canonical-`epk`, KDF, and Stage-2 agreement. -/
theorem wireDecapOracle_projected_eq_decapU12Oracle {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    {qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    {pStar p : ParsedWireOutput T EpkBytes Nf Cm}
    (hpStar : parseWireOutput codec qStar = .parsed pStar)
    (hp : parseWireOutput codec raw = .parsed p)
    (hcanon : IsCanonicalEpk codec p.epkBytes p.epk)
    (hKdfCanon : ∀ ecdhSS epk ssX,
      wireKdf ecdhSS (codec.encodeEpk epk) ssX = O .H_KDF (ecdhSS, epk, ssX))
    (hCheck : ∀ pt,
      checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt = alg.checkNote ivkC p.epk pt) :
    wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
        (projectedTripleReplayRel codec) qStar raw =
      WireU12Outcome.ofU12Outcome
        (decapU12Oracle alg s rhoOf ivkC pStar.toDecapQuery O p.toDecapQuery) := by
  simp only [wireDecapOracle, projectedTripleReplayRel, hp, hpStar, decapU12Oracle]
  by_cases hq : p.toDecapQuery = pStar.toDecapQuery
  · simp [hq, WireU12Outcome.ofU12Outcome]
  · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact wireDecapU12_eq_decapU12With_of_parse alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
      hp hcanon hKdfCanon hCheck

/-- Under `ctXReplayRel`, `wireDecapOracle` projects to the `ctX`-guarded oracle matching
`UnifiedROM.guardCtStar` and Wave 11's `ImplicitHq.implicitHqRecordedOracle`. -/
theorem wireDecapOracle_ctX_eq_guard {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    {qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    {pStar p : ParsedWireOutput T EpkBytes Nf Cm}
    (hpStar : parseWireOutput codec qStar = .parsed pStar)
    (hp : parseWireOutput codec raw = .parsed p)
    (hcanon : IsCanonicalEpk codec p.epkBytes p.epk)
    (hKdfCanon : ∀ ecdhSS epk ssX,
      wireKdf ecdhSS (codec.encodeEpk epk) ssX = O .H_KDF (ecdhSS, epk, ssX))
    (hCheck : ∀ pt,
      checkNoteWithCtx ivkC p.epkBytes p.epk p.oldNf p.cm pt = alg.checkNote ivkC p.epk pt) :
    wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
        (ctXReplayRel codec) qStar raw =
      WireU12Outcome.ofU12Outcome
        (if p.ctX = pStar.ctX then .botStage1
         else decapU12With alg s rhoOf ivkC O p.toDecapQuery) := by
  simp only [wireDecapOracle, ctXReplayRel, hp, hpStar]
  by_cases hct : p.ctX = pStar.ctX
  · simp [hct, WireU12Outcome.ofU12Outcome]
  · simp only [hct, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact wireDecapU12_eq_decapU12With_of_parse alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
      hp hcanon hKdfCanon hCheck

/-! ## Adaptive wire-oracle adversaries and exact replay-gap reduction -/

/-- Adaptive adversary querying `xiphosOracleSpec T` directly and a wire-level decryption oracle
returning observations of type `obs`. -/
inductive WireCcaAdversary (T : XiphosTypes)
    (EpkBytes Nf Cm AeadCtBytes CtXBytes obs α : Type) where
  /-- Terminate and return a final value. -/
  | pure (a : α)
  /-- Query direct random oracle `i` at point `t`. -/
  | roQuery (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i →
        WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α)
  /-- Query the wire-level decryption oracle on raw wire bytes `raw`. -/
  | wireDecQuery (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes)
      (k : obs → WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α)

/-- Query-budget predicate: at most `qRO i` direct queries to oracle `i` and at most `qD` wire
decryption queries on every execution path. -/
inductive WireCcaQueryBound {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes obs α : Type} :
    WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α →
    (XiphosOracleId → ℕ) → ℕ → Prop
  | pure (a : α) (qRO : XiphosOracleId → ℕ) (qD : ℕ) :
      WireCcaQueryBound (.pure a) qRO qD
  | roQuery {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
      {k : (xiphosOracleSpec T).range i →
        WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ r, WireCcaQueryBound (k r) qRO qD) :
      WireCcaQueryBound (.roQuery i t k) (Function.update qRO i (qRO i + 1)) qD
  | wireDecQuery {raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
      {k : obs → WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ out, WireCcaQueryBound (k out) qRO qD) :
      WireCcaQueryBound (.wireDecQuery raw k) qRO (qD + 1)

/-- Execute a `WireCcaAdversary` against fixed random-oracle tables `O` and a wire decryption
oracle `decOracle`. -/
def runWireAdv {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes obs α : Type}
    (O : (xiphosOracleSpec T).Tables)
    (decOracle : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes → obs) :
    WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α → α
  | .pure a => a
  | .roQuery i t k => runWireAdv O decOracle (k (O i t))
  | .wireDecQuery raw k => runWireAdv O decOracle (k (decOracle raw))

/-- Collect every raw wire decryption query issued during `runWireAdv`. -/
def wireQueries {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes obs α : Type}
    (O : (xiphosOracleSpec T).Tables)
    (decOracle : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes → obs) :
    WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α →
    List (WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes)
  | .pure _ => []
  | .roQuery i t k => wireQueries O decOracle (k (O i t))
  | .wireDecQuery raw k => raw :: wireQueries O decOracle (k (decOracle raw))

/-- A run respecting `WireCcaQueryBound A qRO qD` emits at most `qD` wire decryption queries. -/
theorem wireQueries_length_le {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes obs α : Type}
    (O : (xiphosOracleSpec T).Tables)
    (decOracle : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes → obs)
    {A : WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α}
    {qRO : XiphosOracleId → ℕ} {qD : ℕ} (hq : WireCcaQueryBound A qRO qD) :
    (wireQueries O decOracle A).length ≤ qD := by
  induction hq with
  | pure => exact Nat.zero_le _
  | roQuery _ ih => exact ih (O _ _)
  | wireDecQuery _ ih => exact Nat.succ_le_succ (ih _)

/-- If two wire decryption oracles agree on every query issued under `dec₂`, then `runWireAdv`
returns the same result under `dec₁` and `dec₂`. -/
theorem runWireAdv_congr_of_agree {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes obs α : Type}
    (O : (xiphosOracleSpec T).Tables)
    (dec₁ dec₂ : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes → obs)
    (A : WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes obs α)
    (hagree : ∀ raw ∈ wireQueries O dec₂ A, dec₁ raw = dec₂ raw) :
    runWireAdv O dec₁ A = runWireAdv O dec₂ A := by
  induction A with
  | pure a => rfl
  | roQuery i t k ih => exact ih (O i t) hagree
  | wireDecQuery raw k ih =>
    have hhead : dec₁ raw = dec₂ raw := hagree raw List.mem_cons_self
    simp only [runWireAdv, hhead]
    exact ih (dec₂ raw) fun r hr => hagree r (List.mem_cons_of_mem raw hr)

/-- Static environment bundle for a wire-level game: secret key `s`, seed map `rhoOf`, `ivkC`,
raw-bytes `wireKdf`, oracle tables `O`, and challenge wire output `qStar`. -/
structure WireGameEnv (T : XiphosTypes) (EpkBytes Nf Cm AeadCtBytes CtXBytes : Type) where
  /-- Shared Xiphos secret vector `s`. -/
  s : T.SecretVec
  /-- Diversified matrix-seed map `d ↦ rho_d`. -/
  rhoOf : T.Div → T.Seed
  /-- Classical incoming viewing key `ivk_c`. -/
  ivkC : T.ClassicalIvk
  /-- Raw-bytes hybrid KDF. -/
  wireKdf : WireKdfFn T EpkBytes
  /-- Oracle tables for `xiphosOracleSpec T`. -/
  tables : (xiphosOracleSpec T).Tables
  /-- Challenge raw wire output. -/
  qStar : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes

/-- Bad event: `raw` shares the challenge `(epk, aeadCt, ctX)` triple with mutated raw `(oldNf, cm)`
and both inputs parse cleanly. -/
def IsMutatedCtxReplay {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  ∃ p pStar, parseWireOutput codec raw = .parsed p ∧ parseWireOutput codec qStar = .parsed pStar ∧
    p.toDecapQuery = pStar.toDecapQuery ∧ (raw.oldNf ≠ qStar.oldNf ∨ raw.cm ≠ qStar.cm)

/-- Bad event (note-context forgery): a mutated `(oldNf, cm)` replay of the challenge triple is
accepted with a `.note` outcome by `wireDecapU12`. -/
def WireNoteContextForge {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (env : WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  IsMutatedCtxReplay codec env.qStar raw ∧
    ∃ n, wireDecapU12 alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
      env.tables raw = .note n

/-- Bad event (non-canonical `epkBytes`): `raw` and `qStar` decode to the same `T.Epk` via
distinct byte strings. -/
def WireEpkNonCanonHit {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  ∃ p pStar, parseWireOutput codec raw = .parsed p ∧ parseWireOutput codec qStar = .parsed pStar ∧
    p.epk = pStar.epk ∧ p.epkBytes ≠ pStar.epkBytes

/-- Bad event (non-canonical `aeadCtBytes` or `ctXBytes`): `raw` and `qStar` decode to the same
`aeadCt` or `ctX` via distinct raw byte strings. -/
def WireFieldNonCanonHit {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes) : Prop :=
  ∃ p pStar, parseWireOutput codec raw = .parsed p ∧ parseWireOutput codec qStar = .parsed pStar ∧
    ((p.aeadCt = pStar.aeadCt ∧ raw.aeadCtBytes ≠ qStar.aeadCtBytes) ∨
     (p.ctX = pStar.ctX ∧ raw.ctXBytes ≠ qStar.ctXBytes))

/-- Helper: if `projectedTripleReplayRel` accepts a pair that `exactWireReplayRel` rejects, at
least one of `IsMutatedCtxReplay`, `WireEpkNonCanonHit`, or `WireFieldNonCanonHit` holds. -/
private theorem replay_gap_cases {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    {qStar raw : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    (hproj : projectedTripleReplayRel codec raw qStar = true)
    (hexact : exactWireReplayRel raw qStar = false) :
    IsMutatedCtxReplay codec qStar raw ∨
      WireEpkNonCanonHit codec qStar raw ∨
      WireFieldNonCanonHit codec qStar raw := by
  unfold projectedTripleReplayRel at hproj
  cases hr : parseWireOutput codec raw with
  | botMalformed => simp [hr] at hproj
  | parsed p =>
    cases hs : parseWireOutput codec qStar with
    | botMalformed => simp [hr, hs] at hproj
    | parsed pStar =>
      simp only [hr, hs, decide_eq_true_eq] at hproj
      obtain ⟨hfr, hpb, _, hnr, hcr, _, _⟩ :=
        (parseWireOutput_eq_parsed_iff codec raw p).mp hr
      obtain ⟨hfs, hsb, _, hns, hcs, _, _⟩ :=
        (parseWireOutput_eq_parsed_iff codec qStar pStar).mp hs
      by_cases hepkB : raw.epkBytes = qStar.epkBytes
      · by_cases hnf : raw.oldNf = qStar.oldNf
        · by_cases hcm : raw.cm = qStar.cm
          · by_cases ha : raw.aeadCtBytes = qStar.aeadCtBytes
            · by_cases hx : raw.ctXBytes = qStar.ctXBytes
              · exfalso
                have heq : raw = qStar := by
                  cases raw; cases qStar; simp_all
                have htrue := (exactWireReplayRel_eq_true_iff raw qStar).mpr heq
                rw [htrue] at hexact; cases hexact
              · exact Or.inr (Or.inr ⟨p, pStar, hr, hs,
                  Or.inr ⟨congrArg DecapQuery.ctX hproj, hx⟩⟩)
            · exact Or.inr (Or.inr ⟨p, pStar, hr, hs,
                Or.inl ⟨congrArg DecapQuery.aeadCt hproj, ha⟩⟩)
          · exact Or.inl ⟨p, pStar, hr, hs, hproj, Or.inr hcm⟩
        · exact Or.inl ⟨p, pStar, hr, hs, hproj, Or.inl hnf⟩
      · exact Or.inr (Or.inl ⟨p, pStar, hr, hs,
          congrArg DecapQuery.epk hproj, by rw [hpb, hsb]; exact hepkB⟩)

/-- Helper: two-sided `PMF Bool` distinguishing bound from a bad event `B`. -/
private theorem pmf_bool_diff_le_of_eq_outside {α : Type*} (μ : PMF α) (f g : α → Bool)
    (B : Set α) (heq : ∀ a, a ∉ B → f a = g a) :
    (μ.map f) true ≤ (μ.map g) true + μ.toOuterMeasure B ∧
    (μ.map g) true ≤ (μ.map f) true + μ.toOuterMeasure B := by
  have hdir (u v : α → Bool) (huv : ∀ a, a ∉ B → u a = v a) :
      (μ.map u) true ≤ (μ.map v) true + μ.toOuterMeasure B := by
    rw [← pmf_toOuterMeasure_eq_map_true, ← pmf_toOuterMeasure_eq_map_true]
    have hsub : {a | u a = true} ∩ μ.support ⊆ {a | v a = true} ∪ B := by
      intro a ⟨ha, _⟩
      by_cases hb : a ∈ B
      · exact Or.inr hb
      · exact Or.inl (by show v a = true; rw [← huv a hb]; exact ha)
    exact (PMF.toOuterMeasure_mono μ hsub).trans (pmf_toOuterMeasure_union_le μ _ _)
  exact ⟨hdir f g heq, hdir g f fun a ha => (heq a ha).symm⟩

/-- Shorthand for the wire oracle returning collapsed `Option T.Note` results under `replay`. -/
def wireOptOracle {T : XiphosTypes} {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (env : WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (replay : WireReplayRel EpkBytes Nf Cm AeadCtBytes CtXBytes) :
    WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes → Option T.Note :=
  fun raw =>
    (wireDecapOracle alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
      env.tables replay env.qStar raw).toOption

/-- **Exact-to-projected replay reduction for `toOption` outputs.** Across any static environment
distribution `envDist` where `qStar` parses cleanly, swapping `exactWireReplayRel` for
`projectedTripleReplayRel` shifts a `WireCcaAdversary`'s output probability by at most
`εNoteBind + εEpkNonCanon + εFieldNonCanon` (explicit bounds on mutated-context acceptance,
non-canonical `epkBytes`, and non-canonical `aeadCtBytes`/`ctXBytes`). -/
theorem wire_exact_to_projected_toOption_prob_le {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (envDist : PMF (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes))
    (A : WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes (Option T.Note) Bool)
    {εNoteBind εEpkNonCanon εFieldNonCanon : ℝ≥0∞}
    (hqStar : ∀ env ∈ envDist.support, ∃ pStar, parseWireOutput codec env.qStar = .parsed pStar)
    (hNoteBind : envDist.toOuterMeasure {env |
      ∃ raw ∈ wireQueries env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
      WireNoteContextForge alg codec checkNoteWithCtx env raw} ≤ εNoteBind)
    (hEpkNonCanon : envDist.toOuterMeasure {env |
      ∃ raw ∈ wireQueries env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
      WireEpkNonCanonHit codec env.qStar raw} ≤ εEpkNonCanon)
    (hFieldNonCanon : envDist.toOuterMeasure {env |
      ∃ raw ∈ wireQueries env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
      WireFieldNonCanonHit codec env.qStar raw} ≤ εFieldNonCanon) :
    let pExact := envDist.map fun env =>
      runWireAdv env.tables (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A
    let pProj := envDist.map fun env =>
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A
    pExact true ≤ pProj true + (εNoteBind + εEpkNonCanon + εFieldNonCanon) ∧
    pProj true ≤ pExact true + (εNoteBind + εEpkNonCanon + εFieldNonCanon) := by
  intro pExact pProj
  let S_supp : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | env ∈ envDist.support}
  let B_ctx : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | ∃ raw ∈ wireQueries env.tables
      (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
      WireNoteContextForge alg codec checkNoteWithCtx env raw}
  let B_epk : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | ∃ raw ∈ wireQueries env.tables
      (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
      WireEpkNonCanonHit codec env.qStar raw}
  let B_fld : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | ∃ raw ∈ wireQueries env.tables
      (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
      WireFieldNonCanonHit codec env.qStar raw}
  let B_zero := S_suppᶜ
  have hzero : envDist.toOuterMeasure B_zero = 0 := by
    rw [PMF.toOuterMeasure_apply]
    have hfun : ∀ env, B_zero.indicator (fun a => envDist a) env = 0 := fun env => by
      by_cases h : env ∈ envDist.support
      · have : env ∉ B_zero := fun hc => hc h
        simp [Set.indicator_of_notMem this]
      · have hz : envDist env = 0 := (PMF.mem_support_iff envDist env).not.mp h |> not_not.mp
        simp [hz]
    simp [hfun]
  have heq : ∀ env, env ∉ B_zero ∪ (B_ctx ∪ B_epk ∪ B_fld) →
      runWireAdv env.tables (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A =
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A := by
    intro env hnot
    have hsupp : env ∈ envDist.support := by
      by_contra hc; exact hnot (Or.inl hc)
    obtain ⟨pStar, hpStar⟩ := hqStar env hsupp
    apply runWireAdv_congr_of_agree
    intro raw hmem
    unfold wireOptOracle wireDecapOracle
    cases hex : exactWireReplayRel raw env.qStar with
    | true =>
      have hpr := exactWireReplayRel_implies_projectedTriple codec hpStar hex
      simp [hpr]
    | false =>
      cases hpr : projectedTripleReplayRel codec raw env.qStar with
      | false => rfl
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, WireU12Outcome.toOption]
        cases hw : wireDecapU12 alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
            env.tables raw with
        | botMalformed | botStage1 | botStage2 => rfl
        | note n =>
          exfalso
          rcases replay_gap_cases codec hpr hex with hctx | hepk | hfld
          · exact hnot (Or.inr (Or.inl (Or.inl ⟨raw, hmem, hctx, n, hw⟩)))
          · exact hnot (Or.inr (Or.inl (Or.inr ⟨raw, hmem, hepk⟩)))
          · exact hnot (Or.inr (Or.inr ⟨raw, hmem, hfld⟩))
  have hB : envDist.toOuterMeasure (B_zero ∪ (B_ctx ∪ B_epk ∪ B_fld)) ≤
      εNoteBind + εEpkNonCanon + εFieldNonCanon := by
    have h1 := pmf_toOuterMeasure_union_le envDist B_zero (B_ctx ∪ B_epk ∪ B_fld)
    have h2 := pmf_toOuterMeasure_union_le envDist (B_ctx ∪ B_epk) B_fld
    have h3 := pmf_toOuterMeasure_union_le envDist B_ctx B_epk
    calc envDist.toOuterMeasure (B_zero ∪ (B_ctx ∪ B_epk ∪ B_fld))
        ≤ envDist.toOuterMeasure B_zero + envDist.toOuterMeasure (B_ctx ∪ B_epk ∪ B_fld) := h1
      _ = envDist.toOuterMeasure (B_ctx ∪ B_epk ∪ B_fld) := by rw [hzero, zero_add]
      _ ≤ envDist.toOuterMeasure (B_ctx ∪ B_epk) + envDist.toOuterMeasure B_fld := h2
      _ ≤ (envDist.toOuterMeasure B_ctx + envDist.toOuterMeasure B_epk) +
            envDist.toOuterMeasure B_fld := add_le_add h3 le_rfl
      _ ≤ (εNoteBind + εEpkNonCanon) + εFieldNonCanon :=
            add_le_add (add_le_add hNoteBind hEpkNonCanon) hFieldNonCanon
  obtain ⟨h1, h2⟩ := pmf_bool_diff_le_of_eq_outside envDist _ _ _ heq
  exact ⟨h1.trans (add_le_add le_rfl hB), h2.trans (add_le_add le_rfl hB)⟩

/-- **Exact-to-projected 4-outcome reduction (context-mutated replay returning `botStage2`).**
Across any static environment distribution `envDist`, replacing `exactWireReplayRel` with
`wireDecapProjectedStage2Oracle` shifts the output probability by at most
`εNoteBind + εEpkNonCanon + εFieldNonCanon` while preserving `botMalformed`, `botStage1`,
`botStage2`, and `note`. Note: `hNoteBind` charges every outcome other than `botStage2` on
context-mutated replays, including `botStage1` (challenge Stage-1 / DFR failure, not only
`note` forgery), so it applies in Game 0 prior to challenge replacement. -/
theorem wire_exact_to_projectedStage2_prob_le {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (envDist : PMF (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes))
    (A : WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes (WireU12Outcome T.Note) Bool)
    {εNoteBind εEpkNonCanon εFieldNonCanon : ℝ≥0∞}
    (hNoteBind : envDist.toOuterMeasure {env |
      ∃ raw ∈ wireQueries env.tables
        (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
          env.s env.rhoOf env.ivkC env.tables env.qStar) A,
      IsMutatedCtxReplay codec env.qStar raw ∧
        wireDecapU12 alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
          env.tables raw ≠ .botStage2} ≤ εNoteBind)
    (hEpkNonCanon : envDist.toOuterMeasure {env |
      ∃ raw ∈ wireQueries env.tables
        (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
          env.s env.rhoOf env.ivkC env.tables env.qStar) A,
      WireEpkNonCanonHit codec env.qStar raw} ≤ εEpkNonCanon)
    (hFieldNonCanon : envDist.toOuterMeasure {env |
      ∃ raw ∈ wireQueries env.tables
        (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
          env.s env.rhoOf env.ivkC env.tables env.qStar) A,
      WireFieldNonCanonHit codec env.qStar raw} ≤ εFieldNonCanon) :
    let pExact := envDist.map fun env =>
      runWireAdv env.tables
        (wireDecapOracle alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
          env.tables exactWireReplayRel env.qStar) A
    let pProj2 := envDist.map fun env =>
      runWireAdv env.tables
        (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
          env.s env.rhoOf env.ivkC env.tables env.qStar) A
    pExact true ≤ pProj2 true + (εNoteBind + εEpkNonCanon + εFieldNonCanon) ∧
    pProj2 true ≤ pExact true + (εNoteBind + εEpkNonCanon + εFieldNonCanon) := by
  intro pExact pProj2
  let B_ctx : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | ∃ raw ∈ wireQueries env.tables
      (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
        env.s env.rhoOf env.ivkC env.tables env.qStar) A,
      IsMutatedCtxReplay codec env.qStar raw ∧
        wireDecapU12 alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
          env.tables raw ≠ .botStage2}
  let B_epk : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | ∃ raw ∈ wireQueries env.tables
      (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
        env.s env.rhoOf env.ivkC env.tables env.qStar) A,
      WireEpkNonCanonHit codec env.qStar raw}
  let B_fld : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes) :=
    {env | ∃ raw ∈ wireQueries env.tables
      (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
        env.s env.rhoOf env.ivkC env.tables env.qStar) A,
      WireFieldNonCanonHit codec env.qStar raw}
  have heq : ∀ env, env ∉ B_ctx ∪ B_epk ∪ B_fld →
      runWireAdv env.tables
        (wireDecapOracle alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
          env.tables exactWireReplayRel env.qStar) A =
      runWireAdv env.tables
        (wireDecapProjectedStage2Oracle alg codec checkNoteWithCtx env.wireKdf
          env.s env.rhoOf env.ivkC env.tables env.qStar) A := by
    intro env hnot
    apply runWireAdv_congr_of_agree
    intro raw hmem
    unfold wireDecapOracle wireDecapProjectedStage2Oracle
    cases hex : exactWireReplayRel raw env.qStar with
    | true => simp
    | false =>
      cases hpr : projectedTripleReplayRel codec raw env.qStar with
      | false => simp
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_contra hne
        rcases replay_gap_cases codec hpr hex with hctx | hepk | hfld
        · exact hnot (Or.inl (Or.inl ⟨raw, hmem, hctx, hne⟩))
        · exact hnot (Or.inl (Or.inr ⟨raw, hmem, hepk⟩))
        · exact hnot (Or.inr ⟨raw, hmem, hfld⟩)
  have hB : envDist.toOuterMeasure (B_ctx ∪ B_epk ∪ B_fld) ≤
      εNoteBind + εEpkNonCanon + εFieldNonCanon := by
    have h2 := pmf_toOuterMeasure_union_le envDist (B_ctx ∪ B_epk) B_fld
    have h3 := pmf_toOuterMeasure_union_le envDist B_ctx B_epk
    exact h2.trans ((add_le_add h3 le_rfl).trans
      (add_le_add (add_le_add hNoteBind hEpkNonCanon) hFieldNonCanon))
  obtain ⟨h1, h2⟩ := pmf_bool_diff_le_of_eq_outside envDist _ _ _ heq
  exact ⟨h1.trans (add_le_add le_rfl hB), h2.trans (add_le_add le_rfl hB)⟩

/-- **Zero-gap corollary for `toOption` under canonical parsers and note-context binding.**
When `parseEpk` is canonical, `parseAeadCt` and `parseCtX` are injective on accepted inputs, and
`checkNoteWithCtx` rejects mutated `(oldNf, cm)` on every valid challenge triple, the
`exactWireReplayRel` and `projectedTripleReplayRel` games yield identical `PMF Bool` outputs. -/
theorem wire_exact_eq_projected_toOption_of_binding_canon {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (envDist : PMF (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes))
    (A : WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes (Option T.Note) Bool)
    (hqStar : ∀ env ∈ envDist.support, ∃ pStar, parseWireOutput codec env.qStar = .parsed pStar)
    (hEpkCan : EpkParserCanonical codec)
    (hAeadInj : AeadCtParserInjective codec)
    (hCtXInj : CtXParserInjective codec)
    (hBind : ∀ env ∈ envDist.support, ∀ raw,
      ¬ WireNoteContextForge alg codec checkNoteWithCtx env raw) :
    (envDist.map fun env =>
      runWireAdv env.tables (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A) =
    (envDist.map fun env =>
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A) := by
  ext b
  have hzero (S : Set (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes))
      (hS : ∀ env ∈ envDist.support, env ∉ S) : envDist.toOuterMeasure S = 0 := by
    rw [PMF.toOuterMeasure_apply]
    have hfun : ∀ env, S.indicator (fun a => envDist a) env = 0 := fun env => by
      by_cases h : env ∈ envDist.support
      · exact Set.indicator_of_notMem (hS env h) _
      · have hz : envDist env = 0 := (PMF.mem_support_iff envDist env).not.mp h |> not_not.mp
        simp [hz]
    simp [hfun]
  have ⟨h1, h2⟩ := wire_exact_to_projected_toOption_prob_le alg codec checkNoteWithCtx envDist A
    (εNoteBind := 0) (εEpkNonCanon := 0) (εFieldNonCanon := 0) hqStar
    (hzero {env | ∃ raw ∈ wireQueries env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
        WireNoteContextForge alg codec checkNoteWithCtx env raw}
      fun env hsupp ⟨raw, _, hf⟩ => hBind env hsupp raw hf).le
    (hzero {env | ∃ raw ∈ wireQueries env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
        WireEpkNonCanonHit codec env.qStar raw}
      fun env _ ⟨raw, _, p, pStar, hp, hs, hepk, hne⟩ => by
      obtain ⟨_, hpb, hpe, _, _, _, _⟩ := (parseWireOutput_eq_parsed_iff codec raw p).mp hp
      obtain ⟨_, hsb, hse, _, _, _, _⟩ :=
        (parseWireOutput_eq_parsed_iff codec env.qStar pStar).mp hs
      exact hne (hpb.trans ((hEpkCan.eq_of_parse_eq hpe (hepk ▸ hse)).trans hsb.symm))).le
    (hzero {env | ∃ raw ∈ wireQueries env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A,
        WireFieldNonCanonHit codec env.qStar raw}
      fun env _ ⟨raw, _, p, pStar, hp, hs, hfld⟩ => by
      obtain ⟨_, _, _, _, _, ha1, hx1⟩ := (parseWireOutput_eq_parsed_iff codec raw p).mp hp
      obtain ⟨_, _, _, _, _, ha2, hx2⟩ :=
        (parseWireOutput_eq_parsed_iff codec env.qStar pStar).mp hs
      rcases hfld with ⟨ha, hne⟩ | ⟨hx, hne⟩
      · exact hne (hAeadInj ha1 (ha ▸ ha2))
      · exact hne (hCtXInj hx1 (hx ▸ hx2))).le
  simp only [add_zero] at h1 h2
  have htrue :
      (envDist.map fun env =>
        runWireAdv env.tables
          (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A) true =
      (envDist.map fun env =>
        runWireAdv env.tables
          (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A) true :=
    le_antisymm h1 h2
  cases b
  · have hsum (μ : PMF Bool) : μ false + μ true = 1 := by
      have := μ.tsum_coe; rwa [tsum_bool] at this
    have hL := hsum (envDist.map fun env =>
      runWireAdv env.tables (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A)
    have hR := hsum (envDist.map fun env =>
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A)
    have hfin : (envDist.map fun env =>
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A) true ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
    rw [htrue] at hL
    have hfinR : (envDist.map fun env =>
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A)
        true ≠ ⊤ :=
      htrue ▸ hfin
    exact (ENNReal.add_left_inj hfinR).mp (hL.trans hR.symm)
  · exact htrue

/-- **Zero-gap corollary for `toOption` when Stage 2 enforces canonical `epkBytes`.** Mirrors the
draft requirement to reject non-canonical `epkBytes` in Stage 2: `parseEpk` need not reject them
before Stage 1 as long as `checkNoteWithCtx` returns `none` whenever `encodeEpk epk ≠ epkBytes`. -/
theorem wire_exact_eq_projected_toOption_of_epkCheck {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (envDist : PMF (WireGameEnv T EpkBytes Nf Cm AeadCtBytes CtXBytes))
    (A : WireCcaAdversary T EpkBytes Nf Cm AeadCtBytes CtXBytes (Option T.Note) Bool)
    (hqStar : ∀ env ∈ envDist.support, ∃ pStar, parseWireOutput codec env.qStar = .parsed pStar)
    (hqStarCanon : ∀ env ∈ envDist.support, ∀ pStar,
      parseWireOutput codec env.qStar = .parsed pStar →
      IsCanonicalEpk codec pStar.epkBytes pStar.epk)
    (hCheckEpk : ∀ ivkC epkBytes epk oldNf cm pt,
      codec.encodeEpk epk ≠ epkBytes →
      checkNoteWithCtx ivkC epkBytes epk oldNf cm pt = none)
    (hAeadInj : AeadCtParserInjective codec)
    (hCtXInj : CtXParserInjective codec)
    (hBind : ∀ env ∈ envDist.support, ∀ raw,
      ¬ WireNoteContextForge alg codec checkNoteWithCtx env raw) :
    (envDist.map fun env =>
      runWireAdv env.tables (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A) =
    (envDist.map fun env =>
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A) := by
  have heq : ∀ env, env ∈ envDist.support →
      runWireAdv env.tables (wireOptOracle alg codec checkNoteWithCtx env exactWireReplayRel) A =
      runWireAdv env.tables
        (wireOptOracle alg codec checkNoteWithCtx env (projectedTripleReplayRel codec)) A := by
    intro env hsupp
    obtain ⟨pStar, hpStar⟩ := hqStar env hsupp
    have hcanStar := hqStarCanon env hsupp pStar hpStar
    apply runWireAdv_congr_of_agree
    intro raw _
    unfold wireOptOracle wireDecapOracle
    cases hex : exactWireReplayRel raw env.qStar with
    | true =>
      have hpr := exactWireReplayRel_implies_projectedTriple codec hpStar hex
      simp [hpr]
    | false =>
      cases hpr : projectedTripleReplayRel codec raw env.qStar with
      | false => rfl
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, WireU12Outcome.toOption]
        cases hw : wireDecapU12 alg codec checkNoteWithCtx env.wireKdf env.s env.rhoOf env.ivkC
            env.tables raw with
        | botMalformed | botStage1 | botStage2 => rfl
        | note n =>
          exfalso
          rcases replay_gap_cases codec hpr hex with hctx | hepk | hfld
          · exact hBind env hsupp raw ⟨hctx, n, hw⟩
          · rcases hepk with ⟨p, pStar', hp, hs', hpeq, hne⟩
            rw [hpStar] at hs'; cases hs'
            have henc : codec.encodeEpk p.epk ≠ p.epkBytes := by
              rw [hpeq, hcanStar.2]; exact hne.symm
            simp only [wireDecapU12, hp] at hw
            cases ha : alg.aeadDecrypt (env.wireKdf (alg.kaAgree env.ivkC p.epk) p.epkBytes
                (env.tables .H_ss (alg.pkeDecrypt env.s p.ctX, env.tables .H_ct p.ctX)))
                p.aeadCt with
            | none => simp [ha] at hw
            | some pt =>
              simp only [ha] at hw
              split_ifs at hw
              rw [hCheckEpk env.ivkC p.epkBytes p.epk p.oldNf p.cm pt henc] at hw
              cases hw
          · rcases hfld with ⟨p, pStar', hp, hs', hf⟩
            obtain ⟨_, _, _, _, _, ha1, hx1⟩ := (parseWireOutput_eq_parsed_iff codec raw p).mp hp
            obtain ⟨_, _, _, _, _, ha2, hx2⟩ :=
              (parseWireOutput_eq_parsed_iff codec env.qStar pStar').mp hs'
            rcases hf with ⟨ha, hne⟩ | ⟨hx, hne⟩
            · exact hne (hAeadInj ha1 (ha ▸ ha2))
            · exact hne (hCtXInj hx1 (hx ▸ hx2))
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun env => ?_
  by_cases hsupp : env ∈ envDist.support
  · rw [heq env hsupp]
  · have hz : envDist env = 0 := (PMF.mem_support_iff envDist env).not.mp hsupp |> not_not.mp
    simp [hz]

/-- **4-outcome U-12 separation under mutated `(oldNf, cm)`.** Even with canonical decoders and
Stage-2 validation rejecting mutated `(oldNf, cm)`, querying a Stage-1-valid challenge copy with
mutated `(oldNf, cm)` returns `botStage2` under `exactWireReplayRel` but `botStage1` under
`projectedTripleReplayRel` — so the two 4-outcome oracles never agree on Stage-1-valid
challenges without collapsing `botStage2` or blocking context-mutated replays before Stage 1. -/
theorem wire_exact_ne_projected_stage1_on_mutated_ctx {T : XiphosTypes}
    {EpkBytes Nf Cm AeadCtBytes CtXBytes : Type}
    [DecidableEq EpkBytes] [DecidableEq Nf] [DecidableEq Cm]
    [DecidableEq AeadCtBytes] [DecidableEq CtXBytes]
    (alg : XiphosAlg T) (codec : WireCodec T EpkBytes Nf Cm AeadCtBytes CtXBytes)
    (checkNoteWithCtx : WireNoteChecker T EpkBytes Nf Cm)
    (wireKdf : WireKdfFn T EpkBytes)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables)
    {qStar qMut : WireDecapInput EpkBytes Nf Cm AeadCtBytes CtXBytes}
    {pStar pMut : ParsedWireOutput T EpkBytes Nf Cm} {pt : T.Plaintext}
    (hpStar : parseWireOutput codec qStar = .parsed pStar)
    (hpMut : parseWireOutput codec qMut = .parsed pMut)
    (htriple : pMut.toDecapQuery = pStar.toDecapQuery)
    (hctxNe : qMut.oldNf ≠ qStar.oldNf ∨ qMut.cm ≠ qStar.cm)
    (hAead : alg.aeadDecrypt (wireKdf (alg.kaAgree ivkC pMut.epk) pMut.epkBytes
      (O .H_ss (alg.pkeDecrypt s pMut.ctX, O .H_ct pMut.ctX))) pMut.aeadCt = some pt)
    (hFo : pMut.ctX = alg.pkeEncrypt
      (O .H_FO (alg.pkeDecrypt s pMut.ctX,
        O .H_pk (alg.derivePk s (rhoOf (alg.extractDiv pt)))))
      (alg.derivePk s (rhoOf (alg.extractDiv pt))) (alg.pkeDecrypt s pMut.ctX))
    (hCheckRej : checkNoteWithCtx ivkC pMut.epkBytes pMut.epk pMut.oldNf pMut.cm pt = none) :
    wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
        exactWireReplayRel qStar qMut = .botStage2 ∧
    wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
        (projectedTripleReplayRel codec) qStar qMut = .botStage1 ∧
    wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
        exactWireReplayRel qStar qMut ≠
      wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
        (projectedTripleReplayRel codec) qStar qMut := by
  have hne : exactWireReplayRel qMut qStar = false := by
    rw [Bool.eq_false_iff]; intro h
    have heq := (exactWireReplayRel_eq_true_iff qMut qStar).mp h
    rcases hctxNe with hnf | hcm
    · exact hnf (congrArg WireDecapInput.oldNf heq)
    · exact hcm (congrArg WireDecapInput.cm heq)
  have hproj : projectedTripleReplayRel codec qMut qStar = true := by
    simp [projectedTripleReplayRel, hpMut, hpStar, htriple]
  have hExact : wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
      exactWireReplayRel qStar qMut = .botStage2 := by
    unfold wireDecapOracle; rw [hne]
    change wireDecapU12 alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O qMut = .botStage2
    unfold wireDecapU12; rw [hpMut]; dsimp only; rw [hAead]; dsimp only
    rw [ite_eq_left hFo, hCheckRej]
  have hProj : wireDecapOracle alg codec checkNoteWithCtx wireKdf s rhoOf ivkC O
      (projectedTripleReplayRel codec) qStar qMut = .botStage1 := by
    unfold wireDecapOracle; rw [hproj]; rfl
  exact ⟨hExact, hProj, by rw [hExact, hProj]; intro h; cases h⟩

/-! ## Concrete non-vacuity and separation witnesses -/

/-- Minimal 4-value `epkBytes` encoding distinguishing canonical points, a non-canonical encoding
of `true`, and an unparseable byte string. -/
inductive WireWitnessEpkBytes where
  /-- Canonical encoding of `b : Bool`. -/
  | canon (b : Bool)
  /-- Non-canonical encoding decoding to `true`. -/
  | nonCanonTrue
  /-- Unparseable encoding rejected before Stage 1. -/
  | invalid
  deriving DecidableEq, Repr

/-- Minimal `XiphosTypes` instance (`Bool` / `Unit`) for wire-level non-vacuity witnesses. -/
abbrev wireWitnessTypes : XiphosTypes where
  Seed := Bool
  Div := Unit
  Msg := Bool
  CtHash := Bool
  PkHash := Bool
  SharedSecret := Bool
  FoRand := Bool
  Pk := Bool
  Ct := Bool
  ClassicalIvk := Unit
  ClassicalSS := Bool
  Epk := Bool
  AeadKey := Bool
  AeadCt := Bool
  Plaintext := Bool
  Note := Bool
  SecretVec := Unit
  decEqSeed := inferInstance
  decEqDiv := inferInstance
  decEqMsg := inferInstance
  decEqCtHash := inferInstance
  decEqPkHash := inferInstance
  decEqSharedSecret := inferInstance
  decEqFoRand := inferInstance
  decEqPk := inferInstance
  decEqCt := inferInstance
  decEqClassicalSS := inferInstance
  decEqEpk := inferInstance
  decEqAeadKey := inferInstance
  decEqAeadCt := inferInstance
  decEqNote := inferInstance
  fintypeSeed := inferInstance
  fintypeMsg := inferInstance
  fintypeCtHash := inferInstance
  fintypePkHash := inferInstance
  fintypeSharedSecret := inferInstance
  fintypeFoRand := inferInstance
  fintypeAeadKey := inferInstance
  nonemptySeed := inferInstance
  nonemptyMsg := inferInstance
  nonemptyCtHash := inferInstance
  nonemptyPkHash := inferInstance
  nonemptySharedSecret := inferInstance
  nonemptyFoRand := inferInstance
  nonemptyAeadKey := inferInstance

/-- Minimal `XiphosAlg` over `wireWitnessTypes`: `aeadDecrypt true c = some c`,
`aeadDecrypt false _ = none`, and `pkeEncrypt r _ m = m && r`. -/
def wireWitnessAlg : XiphosAlg wireWitnessTypes where
  derivePk _ rho := rho
  pkSeed pk := pk
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt r _ m := m && r
  pkeDecrypt _ ct := ct
  kaAgree _ epk := epk
  aeadEncrypt _ pt := pt
  aeadDecrypt k c := if k = true then some c else none
  extractDiv _ := ()
  checkNote _ _ pt := some pt
  zeroDiv := ()

/-- Wire codec over `WireWitnessEpkBytes` accepting `nonCanonTrue` as `true` and rejecting
`invalid` before Stage 1. -/
def wireWitnessCodec :
    WireCodec wireWitnessTypes WireWitnessEpkBytes Bool Bool Bool Bool where
  parseEpk
    | .canon b => some b
    | .nonCanonTrue => some true
    | .invalid => none
  encodeEpk b := .canon b
  parseAeadCt b := some b
  parseCtX b := some b
  parseNf b := some b
  parseCm b := some b

/-- Constant `true` oracle tables for `wireWitnessTypes`. -/
def wireWitnessTables : (xiphosOracleSpec wireWitnessTypes).Tables
  | .H_div, _ => true
  | .H_ct, _ => true
  | .H_ss, _ => true
  | .H_fb, _ => true
  | .H_pk, _ => true
  | .H_FO, _ => true
  | .H_KDF, _ => true

/-- Constant `true` wire-oracle tables for `wireWitnessTypes`. -/
def wireWitnessFullTables : (wireOracleSpec wireWitnessTypes WireWitnessEpkBytes).Tables
  | .H_div, _ => true
  | .H_ct, _ => true
  | .H_ss, _ => true
  | .H_fb, _ => true
  | .H_pk, _ => true
  | .H_FO, _ => true
  | .H_KDF, _ => true

/-- Raw-bytes witness KDF returning `true` on canonical `epkBytes` and `false` on `nonCanonTrue`
or `invalid`, directly demonstrating KDF dependence on raw `epkBytes` instead of parsed `epk`. -/
def wireWitnessKdf : WireKdfFn wireWitnessTypes WireWitnessEpkBytes
  | _, .canon _, _ => true
  | _, .nonCanonTrue, _ => false
  | _, .invalid, _ => false

/-- Note-context-binding Stage-2 checker requiring canonical `epkBytes` and `oldNf = pt`,
`cm = pt`. -/
def wireWitnessBindingChecker :
    WireNoteChecker wireWitnessTypes WireWitnessEpkBytes Bool Bool
  | _, .canon b, epk, oldNf, cm, pt =>
    if b = epk ∧ oldNf = pt ∧ cm = pt then some pt else none
  | _, .nonCanonTrue, _, _, _, _ => none
  | _, .invalid, _, _, _, _ => none

/-- Non-binding Stage-2 checker ignoring `(oldNf, cm)` to illustrate `toOption` replay
separation when note context is unchecked. -/
def wireWitnessUnboundChecker :
    WireNoteChecker wireWitnessTypes WireWitnessEpkBytes Bool Bool
  | _, _, _, _, _, pt => some pt

/-- Canonical valid challenge wire output `(canon true, oldNf = true, cm = true, true, true)`. -/
def wireWitnessQStar : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
  ⟨.canon true, true, true, true, true, .wellFormed⟩

/-- **Concrete non-vacuity and replay-separation witness.** Exercises every outcome
(`botMalformed` via bad length and invalid `epkBytes`, `botStage1` via failed AEAD, `botStage2`
via mutated `(oldNf, cm)` with binding checker, `note true` on valid input), exhibits exact vs
projected replay divergence under both binding (`botStage2` vs `botStage1`) and non-binding
(`note true` vs `botStage1`) checkers, exhibits non-canonical `epkBytes` KDF divergence from
`decapU12With`, and exhibits `projectedTripleReplayRel` vs `ctXReplayRel` divergence. -/
theorem wire_replay_ne_projected_replay_witness :
    let qBadLen : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
      ⟨.canon true, true, true, true, true, .badLength⟩
    let qBadEpk : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
      ⟨.invalid, true, true, true, true, .wellFormed⟩
    let qBadAead : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
      ⟨.canon true, true, true, false, true, .wellFormed⟩
    let qMutCtx : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
      ⟨.canon true, false, true, true, true, .wellFormed⟩
    let qNonCanonEpk : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
      ⟨.nonCanonTrue, true, true, true, true, .wellFormed⟩
    let qMutAead : WireDecapInput WireWitnessEpkBytes Bool Bool Bool Bool :=
      ⟨.canon true, true, true, false, true, .wellFormed⟩
    let rhoOf : Unit → Bool := fun _ => true
    let kdfBad : WireKdfFn wireWitnessTypes WireWitnessEpkBytes := fun _ _ _ => false
    let runW (chk : WireNoteChecker wireWitnessTypes WireWitnessEpkBytes Bool Bool)
        (kdf : WireKdfFn wireWitnessTypes WireWitnessEpkBytes) :=
      wireDecapU12 wireWitnessAlg wireWitnessCodec chk kdf () rhoOf () wireWitnessTables
    let runO (chk : WireNoteChecker wireWitnessTypes WireWitnessEpkBytes Bool Bool)
        (rel : WireReplayRel WireWitnessEpkBytes Bool Bool Bool Bool) :=
      wireDecapOracle wireWitnessAlg wireWitnessCodec chk wireWitnessKdf () rhoOf ()
        wireWitnessTables rel wireWitnessQStar
    runW wireWitnessBindingChecker wireWitnessKdf qBadLen = .botMalformed ∧
    runW wireWitnessBindingChecker wireWitnessKdf qBadEpk = .botMalformed ∧
    runW wireWitnessBindingChecker kdfBad qBadAead = .botStage1 ∧
    runW wireWitnessBindingChecker wireWitnessKdf qMutCtx = .botStage2 ∧
    runW wireWitnessBindingChecker wireWitnessKdf wireWitnessQStar = .note true ∧
    (exactWireReplayRel qMutCtx wireWitnessQStar = false ∧
     projectedTripleReplayRel wireWitnessCodec qMutCtx wireWitnessQStar = true ∧
     ctXReplayRel wireWitnessCodec qMutCtx wireWitnessQStar = true ∧
     runO wireWitnessBindingChecker exactWireReplayRel qMutCtx = .botStage2 ∧
     runO wireWitnessBindingChecker (projectedTripleReplayRel wireWitnessCodec) qMutCtx =
       .botStage1 ∧
     runO wireWitnessUnboundChecker exactWireReplayRel qMutCtx = .note true ∧
     runO wireWitnessUnboundChecker (projectedTripleReplayRel wireWitnessCodec) qMutCtx =
       .botStage1) ∧
    (exactWireReplayRel qNonCanonEpk wireWitnessQStar = false ∧
     projectedTripleReplayRel wireWitnessCodec qNonCanonEpk wireWitnessQStar = true ∧
     runW wireWitnessBindingChecker wireWitnessKdf qNonCanonEpk = .botStage1 ∧
     decapU12With wireWitnessAlg () rhoOf () wireWitnessTables ⟨true, true, true⟩ = .note true) ∧
    (projectedTripleReplayRel wireWitnessCodec qMutAead wireWitnessQStar = false ∧
     ctXReplayRel wireWitnessCodec qMutAead wireWitnessQStar = true ∧
     runO wireWitnessUnboundChecker (projectedTripleReplayRel wireWitnessCodec) qMutAead =
       .note false ∧
     runO wireWitnessUnboundChecker (ctXReplayRel wireWitnessCodec) qMutAead = .botStage1) ∧
    ((wireDecapU12Comp wireWitnessAlg wireWitnessCodec wireWitnessBindingChecker () rhoOf ()
      qBadEpk).runTables wireWitnessFullTables = .botMalformed ∧
     (wireDecapU12Comp wireWitnessAlg wireWitnessCodec wireWitnessBindingChecker () rhoOf ()
      qBadEpk).queries wireWitnessFullTables = []) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl⟩⟩

/-- Concrete zero-gap non-vacuity witness instantiating
`wire_exact_eq_projected_toOption_of_binding_canon` on a canonical codec, binding checker, and a
non-trivial `WireCcaAdversary` querying `wireWitnessQStar` with mutated `oldNf`. -/
theorem wire_reduction_nonvacuity_witness :
    let canonCodec : WireCodec wireWitnessTypes Bool Bool Bool Bool Bool :=
      { parseEpk := some
        encodeEpk := id
        parseAeadCt := some
        parseCtX := some
        parseNf := some
        parseCm := some }
    let bindChk : WireNoteChecker wireWitnessTypes Bool Bool Bool :=
      fun _ epkB epk oldNf cm pt =>
        if epkB = epk ∧ oldNf = pt ∧ cm = pt then some pt else none
    let qStar : WireDecapInput Bool Bool Bool Bool Bool :=
      ⟨true, true, true, true, true, .wellFormed⟩
    let qMut : WireDecapInput Bool Bool Bool Bool Bool :=
      ⟨true, false, true, true, true, .wellFormed⟩
    let env : WireGameEnv wireWitnessTypes Bool Bool Bool Bool Bool :=
      ⟨(), fun _ => true, (), (fun _ _ _ => true), wireWitnessTables, qStar⟩
    let A : WireCcaAdversary wireWitnessTypes Bool Bool Bool Bool Bool (Option Bool) Bool :=
      .wireDecQuery qMut fun out => .pure out.isSome
    ((PMF.pure env).map fun e =>
      runWireAdv e.tables
        (wireOptOracle wireWitnessAlg canonCodec bindChk e exactWireReplayRel) A) =
    ((PMF.pure env).map fun e =>
      runWireAdv e.tables
        (wireOptOracle wireWitnessAlg canonCodec bindChk e
          (projectedTripleReplayRel canonCodec)) A) := by
  refine wire_exact_eq_projected_toOption_of_binding_canon
    wireWitnessAlg _ _ (PMF.pure _) _ ?_ ?_ ?_ ?_ ?_
  · intro env henv
    rw [PMF.mem_support_pure_iff] at henv; subst henv
    exact ⟨⟨true, true, true, true, true, true⟩, rfl⟩
  · intro b epk h; cases h; rfl
  · intro b₁ b₂ c h₁ h₂; cases h₁; cases h₂; rfl
  · intro b₁ b₂ ct h₁ h₂; cases h₁; cases h₂; rfl
  · intro env henv raw ⟨⟨p, pStar, hr, hs, htr, hctx⟩, n, hw⟩
    rw [PMF.mem_support_pure_iff] at henv; subst henv
    obtain ⟨_, _, _, hnr, hcr, _, _⟩ := (parseWireOutput_eq_parsed_iff _ raw p).mp hr
    obtain ⟨_, _, _, hns, hcs, ha2, _⟩ := (parseWireOutput_eq_parsed_iff _ _ pStar).mp hs
    simp only [Option.some.injEq] at hnr hcr hns hcs ha2
    have haead : p.aeadCt = true := by
      have h1 := congrArg DecapQuery.aeadCt htr
      dsimp only [ParsedWireOutput.toDecapQuery] at h1
      exact h1.trans ha2.symm
    simp only [wireDecapU12, hr, wireWitnessAlg, wireWitnessTables, haead] at hw
    by_cases hchk : p.epkBytes = p.epk ∧ p.oldNf = true ∧ p.cm = true
    · rcases hctx with hnf | hcm
      · exact hnf (by dsimp only; rw [hnr, hchk.2.1])
      · exact hcm (by dsimp only; rw [hcr, hchk.2.2])
    · simp only [Bool.and_true, ite_true, ite_eq_right hchk] at hw; cases hw

end Xiphos.Security
