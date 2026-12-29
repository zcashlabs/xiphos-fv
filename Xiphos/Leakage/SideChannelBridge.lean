module

public import Xiphos.Leakage.ConstantTime
public import Xiphos.Leakage.Stage1CT
public import Xiphos.QROM.LiveCapstone
public import Xiphos.QROM.ImplicitHq
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Coupled Stage-1 zero-leakage transfer bridge (Classical ROM and Interactive QROM)

Connects `Xiphos.Leakage.Stage1CT` directly to end-to-end Classical-ROM (`UnifiedROM`) and
Interactive QROM (`LiveCapstone`) IND-CCA2 + Berik U-12 security theorems without uncoupled
`actualLeak` / `hct` callbacks:

* **Direct game-wired instrumentation (external per-leaf CT assumptions)**:
  `Stage1LeafCTContracts` holds 14 **assumed** public-input-only leaf primitive trace contracts
  (no secret keys, seeds, or oracle tables). Passing all-empty `[]` traces makes the composed
  game leak `[]` (proved explicitly by `vacuous_empty_contracts_leak_nil`); Lean proves only
  *compositional* non-interference, NOT that real Rust/LLVM leaf implementations match these
  contracts or are non-empty (`Stage1LeafCTContracts.NonEmpty` / `BranchFree` express that
  structural obligation). `gameXiphosPrimitives`, `gameNoteLayer`, and `gameStage1CTOps` wire
  those contracts to the game's live `XiphosAlg`, secret tuple `(s, z, matSeed)`, and oracle
  tables `O`. `stage1GameLeak` is defined directly as
  `(stage1U12CT (gameStage1CTOps ...) ⟨dq.ctX, dq.aeadCt, dq.epk⟩ ⟨()⟩).2`, with functional
  equivalence to `DeferredOrderStage1` and `decapU12With` (`stage1GameLeak_val_eq`,
  `stage1GameLeak_stage2_eq_decapU12With`). `Stage1LeafCTContracts.ofStage1CTOps` extracts exact
  traces from any concrete `Stage1CTOps` (such as `kopisStage1CTOps`, including real returned loop
  accumulators and `ctEqBytes`).
* **Classical ROM transfer**: `decapU12Game0LeakComp`, `compileCcaLeakGame0`,
  `unifiedGame0LeakDist`, and `leakage_augmented_rom_ind_cca2_prob_le` (generic strip lemma kept
  private).
* **Interactive QROM transfer**: `stripLeakInteractiveQAdv`, `interactiveProbLeak_eq_strip`,
  `probHonestGame0Leak`, and `leakage_augmented_qrom_ind_cca2_prob_le` wired directly to
  `honest_live_qrom_ind_cca2_u12_prob_le` (conditional on `LiveHop12Witness`; legacy Wave 5
  `CompDom3` / `probGame0Avg3` shims removed; generic strip lemma kept private).
* **Converse attack**: `stage1U12BranchingCT`, `branching_closure_recovers_pc_oracle`, and
  `branching_closure_distinguishes_behind_botStage1`.
-/

namespace Xiphos.Leakage

open Xiphos.Oracle Xiphos.QROM Xiphos.Security Xiphos.Spec
open scoped ENNReal

local instance instFintypeDecapQuerySB (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T
local instance instFintypeU12OutcomeSB (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Public leaf-primitive CT contracts wired directly to `stage1U12CT` -/

/-- **External per-leaf hardware/compiler CT assumptions** for the 14 primitive slots inside
`Stage1CTOps`. None of these fields can observe secret keys, seeds, plaintexts, or oracle tables;
they depend solely on the public query tuple `(ctX, aeadCt, epk)`.

**Honesty warning (CF-09):** `Stage1LeafCTContracts` accepts arbitrary public trace functions,
including all-empty `fun _ _ _ => []` (`vacuous_empty_contracts_leak_nil`). Lean does **not** verify
that compiled Rust/LLVM leaf implementations satisfy these contracts; the zero-leakage transfer
theorems prove only *composition* conditioned on these external per-leaf assumptions. -/
structure Stage1LeafCTContracts (T : XiphosTypes) where
  /-- Public all-zero masking plaintext used on failed AEAD decryption before `extractDiv`. -/
  zeroPlaintext : T.Plaintext
  /-- Public trace contract for `XiphosExpandSecretKey`. -/
  expandSkTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for Kopis `PkeDecrypt`. -/
  pkeDecryptTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for `H_ct`. -/
  hCtTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for `H_ss`. -/
  hSsTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for `H_fb`. -/
  hFbTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for the enclosing hybrid KDF. -/
  kdfTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for branchless AEAD decryption. -/
  symDecryptTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for fixed-offset diversifier extraction. -/
  extractDivTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for `H_div`. -/
  hDivTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for Kopis `derivePkFromRho`. -/
  derivePkFromRhoTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for `H_pk`. -/
  hPkTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for `H_fo`. -/
  hFoTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for Kopis `PkeEncrypt`. -/
  pkeEncryptTrace : T.Ct → T.AeadCt → T.Epk → Trace
  /-- Public trace contract for constant-time ciphertext equality (`ctEqBytes`). -/
  ctEqCtTrace : T.Ct → T.AeadCt → T.Epk → Trace

/-- Canonical public leakage trace emitted by `stage1U12CT` for `contracts` and query `dq`, in
exact execution order. -/
def publicStage1Trace {T : XiphosTypes} (contracts : Stage1LeafCTContracts T)
    (dq : DecapQuery T) : Trace :=
  contracts.expandSkTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.pkeDecryptTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.hCtTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.hSsTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.hFbTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.kdfTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.symDecryptTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.extractDivTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.hDivTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.derivePkFromRhoTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.hPkTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.hFoTrace dq.ctX dq.aeadCt dq.epk ++
  (contracts.pkeEncryptTrace dq.ctX dq.aeadCt dq.epk ++
  contracts.ctEqCtTrace dq.ctX dq.aeadCt dq.epk))))))))))))

/-- Degenerate `Stage1LeafCTContracts` with all 14 leaf trace contracts set to `[]`. -/
def Stage1LeafCTContracts.empty {T : XiphosTypes} (zeroPlaintext : T.Plaintext) :
    Stage1LeafCTContracts T where
  zeroPlaintext := zeroPlaintext
  expandSkTrace _ _ _ := []
  pkeDecryptTrace _ _ _ := []
  hCtTrace _ _ _ := []
  hSsTrace _ _ _ := []
  hFbTrace _ _ _ := []
  kdfTrace _ _ _ := []
  symDecryptTrace _ _ _ := []
  extractDivTrace _ _ _ := []
  hDivTrace _ _ _ := []
  derivePkFromRhoTrace _ _ _ := []
  hPkTrace _ _ _ := []
  hFoTrace _ _ _ := []
  pkeEncryptTrace _ _ _ := []
  ctEqCtTrace _ _ _ := []

/-- Structural non-vacuity predicate: every one of the 14 leaf trace contracts emits at least one
observable event on every public query `(ctX, aeadCt, epk)`. -/
def Stage1LeafCTContracts.NonEmpty {T : XiphosTypes} (c : Stage1LeafCTContracts T) : Prop :=
  ∀ ct enc epk,
    c.expandSkTrace ct enc epk ≠ [] ∧ c.pkeDecryptTrace ct enc epk ≠ [] ∧
    c.hCtTrace ct enc epk ≠ [] ∧ c.hSsTrace ct enc epk ≠ [] ∧
    c.hFbTrace ct enc epk ≠ [] ∧ c.kdfTrace ct enc epk ≠ [] ∧
    c.symDecryptTrace ct enc epk ≠ [] ∧ c.extractDivTrace ct enc epk ≠ [] ∧
    c.hDivTrace ct enc epk ≠ [] ∧ c.derivePkFromRhoTrace ct enc epk ≠ [] ∧
    c.hPkTrace ct enc epk ≠ [] ∧ c.hFoTrace ct enc epk ≠ [] ∧
    c.pkeEncryptTrace ct enc epk ≠ [] ∧ c.ctEqCtTrace ct enc epk ≠ []

/-- Structural branch-freedom predicate: none of the 14 leaf trace contracts emits a `.branch`
event on any public query `(ctX, aeadCt, epk)`. -/
def Stage1LeafCTContracts.BranchFree {T : XiphosTypes} (c : Stage1LeafCTContracts T) : Prop :=
  ∀ ct enc epk b,
    LeakEvent.branch b ∉ c.expandSkTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.pkeDecryptTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.hCtTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.hSsTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.hFbTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.kdfTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.symDecryptTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.extractDivTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.hDivTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.derivePkFromRhoTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.hPkTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.hFoTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.pkeEncryptTrace ct enc epk ∧
    LeakEvent.branch b ∉ c.ctEqCtTrace ct enc epk

/-- Under `Stage1LeafCTContracts.NonEmpty`, the composed trace contains at least 14 events. -/
theorem publicStage1Trace_length_ge_14 {T : XiphosTypes} {contracts : Stage1LeafCTContracts T}
    (hne : contracts.NonEmpty) (dq : DecapQuery T) :
    14 ≤ (publicStage1Trace contracts dq).length := by
  have hlen {t : Trace} (h : t ≠ []) : 1 ≤ t.length :=
    Nat.succ_le_of_lt (List.length_pos_of_ne_nil h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    hne dq.ctX dq.aeadCt dq.epk
  simp only [publicStage1Trace, List.length_append]
  linarith [hlen h1, hlen h2, hlen h3, hlen h4, hlen h5, hlen h6, hlen h7,
            hlen h8, hlen h9, hlen h10, hlen h11, hlen h12, hlen h13, hlen h14]

/-- Under `Stage1LeafCTContracts.BranchFree`, the composed trace emits zero `.branch` events. -/
theorem publicStage1Trace_noBranch {T : XiphosTypes} {contracts : Stage1LeafCTContracts T}
    (hbf : contracts.BranchFree) (dq : DecapQuery T) (b : Bool) :
    LeakEvent.branch b ∉ publicStage1Trace contracts dq := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    hbf dq.ctX dq.aeadCt dq.epk b
  simp [publicStage1Trace, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- Extract public-input-only `Stage1LeafCTContracts` from any concrete `Stage1CTOps` instance
(such as `kopisStage1CTOps`, carrying the exact traces of its real returned `fixedLoop`
accumulators and `ctEqBytes`). Dummy non-public witnesses are used solely to evaluate the
non-interfering trace projection. -/
def Stage1LeafCTContracts.ofStage1CTOps {T : XiphosTypes}
    {P : XiphosPrimitives} {L : Xiphos.U12.NoteLayer P}
    (toPub : T.Ct → T.AeadCt → T.Epk → Stage1Pub P L T.Epk)
    (ops : Stage1CTOps P L T.Epk) (zeroPlaintext : T.Plaintext)
    (sk : P.Sk) (s : P.SecVec) (z ms : P.Seed) (m : P.Msg) (cth : P.CtHash)
    (k : P.K) (sym : L.SymKey) (pt : L.Plaintext) (d : P.D)
    (pk : P.Pk) (pkh : P.PkHash) (r : P.PkeRand) (c : P.Ct) :
    Stage1LeafCTContracts T where
  zeroPlaintext := zeroPlaintext
  expandSkTrace ct enc epk := (ops.expandSkCT (toPub ct enc epk) sk).2
  pkeDecryptTrace ct enc epk := (ops.pkeDecryptCT (toPub ct enc epk) s (toPub ct enc epk).ct).2
  hCtTrace ct enc epk := (ops.hCtCT (toPub ct enc epk) (toPub ct enc epk).ct).2
  hSsTrace ct enc epk := (ops.hSsCT (toPub ct enc epk) m cth).2
  hFbTrace ct enc epk := (ops.hFbCT (toPub ct enc epk) z cth).2
  kdfTrace ct enc epk := (ops.kdfCT (toPub ct enc epk) k).2
  symDecryptTrace ct enc epk := (ops.symDecryptCT (toPub ct enc epk) sym (toPub ct enc epk).encCt).2
  extractDivTrace ct enc epk := (ops.extractDivCT (toPub ct enc epk) pt).2
  hDivTrace ct enc epk := (ops.hDivCT (toPub ct enc epk) ms d).2
  derivePkFromRhoTrace ct enc epk := (ops.derivePkFromRhoCT (toPub ct enc epk) s ms).2
  hPkTrace ct enc epk := (ops.hPkCT (toPub ct enc epk) pk).2
  hFoTrace ct enc epk := (ops.hFoCT (toPub ct enc epk) m pkh).2
  pkeEncryptTrace ct enc epk := (ops.pkeEncryptCT (toPub ct enc epk) r pk m).2
  ctEqCtTrace ct enc epk := (ops.ctEqCt (toPub ct enc epk) (toPub ct enc epk).ct c).2

/-- `publicStage1Trace` of `Stage1LeafCTContracts.ofStage1CTOps` agrees bit-for-bit with
`(stage1U12CT ops pub sec).2` for every secret key `sec`. -/
theorem publicStage1Trace_ofStage1CTOps_eq {T : XiphosTypes}
    {P : XiphosPrimitives} {L : Xiphos.U12.NoteLayer P}
    (toPub : T.Ct → T.AeadCt → T.Epk → Stage1Pub P L T.Epk)
    (ops : Stage1CTOps P L T.Epk) (zeroPlaintext : T.Plaintext)
    (sk : P.Sk) (s : P.SecVec) (z ms : P.Seed) (m : P.Msg) (cth : P.CtHash)
    (k : P.K) (sym : L.SymKey) (pt : L.Plaintext) (d : P.D)
    (pk : P.Pk) (pkh : P.PkHash) (r : P.PkeRand) (c : P.Ct)
    (dq : DecapQuery T) (sec : Stage1Sec P) :
    publicStage1Trace
      (Stage1LeafCTContracts.ofStage1CTOps toPub ops zeroPlaintext sk s z ms m cth k sym pt d
        pk pkh r c) dq =
      (stage1U12CT ops (toPub dq.ctX dq.aeadCt dq.epk) sec).2 := by
  simp only [publicStage1Trace, Stage1LeafCTContracts.ofStage1CTOps, stage1U12CT, CTComp.bind_snd,
    ctSelect_snd, ctAndCT_snd, List.nil_append, List.append_nil]
  rw [ops.expandSkCT_ct _ sk sec.sk, ops.pkeDecryptCT_ct _ s _ _,
    ops.hSsCT_ct _ m _ cth _, ops.hFbCT_ct _ z _ cth _, ops.kdfCT_ct _ k _,
    ops.symDecryptCT_ct _ sym _ _, ops.extractDivCT_ct _ pt _, ops.hDivCT_ct _ ms _ d _,
    ops.derivePkFromRhoCT_ct _ s _ ms _, ops.hPkCT_ct _ pk _, ops.hFoCT_ct _ m _ pkh _,
    ops.pkeEncryptCT_ct _ r _ pk _ m _, ops.ctEqCt_ct _ _ _ c _]

/-- `XiphosPrimitives` view over a game's live `XiphosAlg`, secret tuple `(s, z, matSeed)`, and
live oracle table family `O`. -/
def gameXiphosPrimitives {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (z matSeed : T.Seed) (O : (xiphosOracleSpec T).Tables) :
    XiphosPrimitives where
  Sk := Unit
  SecVec := T.SecretVec
  Seed := T.Seed
  D := T.Div
  Pk := T.Pk
  PkHash := T.PkHash
  Msg := T.Msg
  Ct := T.Ct
  CtHash := T.CtHash
  K := T.SharedSecret
  FoHead := Unit
  PkeRand := T.FoRand
  decEqCt := T.decEqCt
  zeroDiv := alg.zeroDiv
  expandSk _ := { s, z, matSeed }
  H_div ms d := O .H_div (ms, d)
  H_pk pk := O .H_pk pk
  H_fo m pkh := { kopisSharedSecret := (), pkeRand := O .H_FO (m, pkh) }
  H_ct ct := O .H_ct ct
  H_ss m cth := O .H_ss (m, cth)
  H_fb z' cth := O .H_fb (z', cth)
  pkeEncrypt := alg.pkeEncrypt
  pkeDecrypt := alg.pkeDecrypt
  derivePkFromRho := alg.derivePk

/-- `NoteLayer` view over a game's live `XiphosAlg`, oracle tables `O`, classical viewing key
`ivkC`, and query ephemeral public key `epk`. -/
def gameNoteLayer {T : XiphosTypes} (alg : XiphosAlg T)
    (s : T.SecretVec) (z matSeed : T.Seed) (O : (xiphosOracleSpec T).Tables)
    (ivkC : T.ClassicalIvk) (epk : T.Epk) :
    Xiphos.U12.NoteLayer (gameXiphosPrimitives alg s z matSeed O) where
  Plaintext := T.Plaintext
  Note := T.Note
  EncCt := T.AeadCt
  SymKey := T.AeadKey
  kdf ssX := O .H_KDF (alg.kaAgree ivkC epk, epk, ssX)
  aeadDecrypt := alg.aeadDecrypt
  extractDiv := alg.extractDiv
  checkNote := alg.checkNote ivkC epk

/-- Live-table `Stage1CTOps` pairing the game's real primitives with public-input-only leaf trace
contracts `contracts`. -/
def gameStage1CTOps {T : XiphosTypes} (alg : XiphosAlg T) (contracts : Stage1LeafCTContracts T)
    (s : T.SecretVec) (z matSeed : T.Seed) (O : (xiphosOracleSpec T).Tables)
    (ivkC : T.ClassicalIvk) (epk : T.Epk) :
    Stage1CTOps (gameXiphosPrimitives alg s z matSeed O)
      (gameNoteLayer alg s z matSeed O ivkC epk) T.Epk where
  zeroPlaintext := contracts.zeroPlaintext
  expandSkCT pub _ := ({ s, z, matSeed }, contracts.expandSkTrace pub.ct pub.encCt pub.epk)
  pkeDecryptCT pub s' ct := (alg.pkeDecrypt s' ct, contracts.pkeDecryptTrace pub.ct pub.encCt pub.epk)
  hCtCT pub ct := (O .H_ct ct, contracts.hCtTrace pub.ct pub.encCt pub.epk)
  hSsCT pub m cth := (O .H_ss (m, cth), contracts.hSsTrace pub.ct pub.encCt pub.epk)
  hFbCT pub z' cth := (O .H_fb (z', cth), contracts.hFbTrace pub.ct pub.encCt pub.epk)
  kdfCT pub k := (O .H_KDF (alg.kaAgree ivkC epk, epk, k), contracts.kdfTrace pub.ct pub.encCt pub.epk)
  symDecryptCT pub k cEnc := (alg.aeadDecrypt k cEnc, contracts.symDecryptTrace pub.ct pub.encCt pub.epk)
  extractDivCT pub pt := (alg.extractDiv pt, contracts.extractDivTrace pub.ct pub.encCt pub.epk)
  hDivCT pub ms d := (O .H_div (ms, d), contracts.hDivTrace pub.ct pub.encCt pub.epk)
  derivePkFromRhoCT pub s' rho := (alg.derivePk s' rho, contracts.derivePkFromRhoTrace pub.ct pub.encCt pub.epk)
  hPkCT pub pk := (O .H_pk pk, contracts.hPkTrace pub.ct pub.encCt pub.epk)
  hFoCT pub m pkh := ({ kopisSharedSecret := (), pkeRand := O .H_FO (m, pkh) },
    contracts.hFoTrace pub.ct pub.encCt pub.epk)
  pkeEncryptCT pub r pk m := (alg.pkeEncrypt r pk m, contracts.pkeEncryptTrace pub.ct pub.encCt pub.epk)
  ctEqCt pub c₁ c₂ := (@decide (c₁ = c₂) (T.decEqCt c₁ c₂), contracts.ctEqCtTrace pub.ct pub.encCt pub.epk)
  expandSkCT_val _ _ := rfl
  pkeDecryptCT_val _ _ _ := rfl
  hCtCT_val _ _ := rfl
  hSsCT_val _ _ _ := rfl
  hFbCT_val _ _ _ := rfl
  kdfCT_val _ _ := rfl
  symDecryptCT_val _ _ _ := rfl
  extractDivCT_val _ _ := rfl
  hDivCT_val _ _ _ := rfl
  derivePkFromRhoCT_val _ _ _ := rfl
  hPkCT_val _ _ := rfl
  hFoCT_val _ _ _ := rfl
  pkeEncryptCT_val _ _ _ _ := rfl
  ctEqCt_val _ _ _ := rfl
  expandSkCT_ct _ _ _ := rfl
  pkeDecryptCT_ct _ _ _ _ := rfl
  hSsCT_ct _ _ _ _ _ := rfl
  hFbCT_ct _ _ _ _ _ := rfl
  kdfCT_ct _ _ _ := rfl
  symDecryptCT_ct _ _ _ _ := rfl
  extractDivCT_ct _ _ _ := rfl
  hDivCT_ct _ _ _ _ _ := rfl
  derivePkFromRhoCT_ct _ _ _ _ _ := rfl
  hPkCT_ct _ _ _ := rfl
  hFoCT_ct _ _ _ _ _ := rfl
  pkeEncryptCT_ct _ _ _ _ _ _ _ := rfl
  ctEqCt_ct _ _ _ _ _ := rfl

/-- Stage-1 leakage trace defined directly as the trace projection of `stage1U12CT` evaluated on
the game's live primitives, secrets `(s, z, matSeed)`, and oracle tables `O`. -/
def stage1GameLeak {T : XiphosTypes} (alg : XiphosAlg T) (contracts : Stage1LeafCTContracts T)
    (s : T.SecretVec) (z matSeed : T.Seed) (O : (xiphosOracleSpec T).Tables)
    (ivkC : T.ClassicalIvk) (dq : DecapQuery T) : Trace :=
  (stage1U12CT (gameStage1CTOps alg contracts s z matSeed O ivkC dq.epk)
    ⟨dq.ctX, dq.aeadCt, dq.epk⟩ ⟨()⟩).2

/-- `stage1GameLeak` equals `publicStage1Trace contracts dq` independently of all secrets and
oracle tables (proved directly from `stage1U12CT`, with no external `hct` assumption — though the
14 leaf traces inside `contracts` remain external per-leaf assumptions). -/
theorem stage1GameLeak_eq_publicStage1Trace {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (z matSeed : T.Seed)
    (O : (xiphosOracleSpec T).Tables) (ivkC : T.ClassicalIvk) (dq : DecapQuery T) :
    stage1GameLeak alg contracts s z matSeed O ivkC dq = publicStage1Trace contracts dq := by
  simp only [stage1GameLeak, stage1U12CT, gameStage1CTOps, publicStage1Trace, CTComp.bind_snd,
    Xiphos.Leakage.ctSelect, ctAndCT_snd, List.nil_append, List.append_nil]

/-- **Vacuous-contract witness (CF-09).** Passing `Stage1LeafCTContracts.empty` (all `[]` leaf
traces) makes both `publicStage1Trace` and `stage1GameLeak` identically `[]`. This demonstrates
explicitly why `leakage_augmented_{rom,qrom}_ind_cca2_prob_le` must be read as a *compositional*
reduction conditional on non-vacuous, externally audited leaf CT contracts. -/
theorem vacuous_empty_contracts_leak_nil {T : XiphosTypes} (alg : XiphosAlg T)
    (zeroPlaintext : T.Plaintext) (s : T.SecretVec) (z matSeed : T.Seed)
    (O : (xiphosOracleSpec T).Tables) (ivkC : T.ClassicalIvk) (dq : DecapQuery T) :
    publicStage1Trace (Stage1LeafCTContracts.empty zeroPlaintext) dq = [] ∧
      stage1GameLeak alg (Stage1LeafCTContracts.empty zeroPlaintext) s z matSeed O ivkC dq = [] := by
  refine ⟨rfl, ?_⟩
  rw [stage1GameLeak_eq_publicStage1Trace]
  rfl

/-- `stage1GameLeak` agrees bit-for-bit with the trace of any concrete `Stage1CTOps` (such as
`kopisStage1CTOps`) from which `contracts` was extracted. -/
theorem stage1GameLeak_ofStage1CTOps_eq {T : XiphosTypes}
    {P : XiphosPrimitives} {L : Xiphos.U12.NoteLayer P}
    (alg : XiphosAlg T) (toPub : T.Ct → T.AeadCt → T.Epk → Stage1Pub P L T.Epk)
    (ops : Stage1CTOps P L T.Epk) (zeroPlaintext : T.Plaintext)
    (sk : P.Sk) (sP : P.SecVec) (zP msP : P.Seed) (m : P.Msg) (cth : P.CtHash)
    (k : P.K) (sym : L.SymKey) (pt : L.Plaintext) (d : P.D)
    (pk : P.Pk) (pkh : P.PkHash) (r : P.PkeRand) (c : P.Ct)
    (s : T.SecretVec) (z matSeed : T.Seed) (O : (xiphosOracleSpec T).Tables)
    (ivkC : T.ClassicalIvk) (dq : DecapQuery T) (sec : Stage1Sec P) :
    stage1GameLeak alg
      (Stage1LeafCTContracts.ofStage1CTOps toPub ops zeroPlaintext sk sP zP msP m cth k sym pt d
        pk pkh r c) s z matSeed O ivkC dq =
      (stage1U12CT ops (toPub dq.ctX dq.aeadCt dq.epk) sec).2 := by
  rw [stage1GameLeak_eq_publicStage1Trace]
  exact publicStage1Trace_ofStage1CTOps_eq toPub ops zeroPlaintext sk sP zP msP m cth k sym pt d
    pk pkh r c dq sec

/-- Value projection of the game-wired `stage1U12CT` equals `DeferredOrderStage1` on the game's
live primitives and oracle tables `O`. -/
theorem stage1GameLeak_val_eq {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (z matSeed : T.Seed)
    (O : (xiphosOracleSpec T).Tables) (ivkC : T.ClassicalIvk) (dq : DecapQuery T) :
    (stage1U12CT (gameStage1CTOps alg contracts s z matSeed O ivkC dq.epk)
      ⟨dq.ctX, dq.aeadCt, dq.epk⟩ ⟨()⟩).1 =
      Xiphos.U12.DeferredOrderStage1 (gameXiphosPrimitives alg s z matSeed O)
        (gameNoteLayer alg s z matSeed O ivkC dq.epk) () dq.ctX dq.aeadCt :=
  stage1U12CT_val_eq _ _ _

/-- Composing `DeferredOrderStage2` with the game-wired `stage1U12CT` value reproduces the game's
3-outcome `decapU12With` oracle verbatim. -/
theorem stage1GameLeak_stage2_eq_decapU12With {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (z matSeed : T.Seed)
    (O : (xiphosOracleSpec T).Tables) (ivkC : T.ClassicalIvk) (dq : DecapQuery T) :
    let out1 := (stage1U12CT (gameStage1CTOps alg contracts s z matSeed O ivkC dq.epk)
      ⟨dq.ctX, dq.aeadCt, dq.epk⟩ ⟨()⟩).1
    let out2 := Xiphos.U12.DeferredOrderStage2 (gameXiphosPrimitives alg s z matSeed O)
      (gameNoteLayer alg s z matSeed O ivkC dq.epk) out1
    (match out2 with
      | .botStage1 => U12Outcome.botStage1
      | .botStage2 => U12Outcome.botStage2
      | .note n => U12Outcome.note n) =
      decapU12With alg s (fun d => O .H_div (matSeed, d)) ivkC O dq := by
  dsimp only
  rw [stage1GameLeak_val_eq]
  unfold Xiphos.U12.DeferredOrderStage2 decapU12With
  cases hs1 : Xiphos.U12.DeferredOrderStage1 (gameXiphosPrimitives alg s z matSeed O)
      (gameNoteLayer alg s z matSeed O ivkC dq.epk) () dq.ctX dq.aeadCt with
  | botStage1 =>
    dsimp only
    cases ha : alg.aeadDecrypt (O .H_KDF (alg.kaAgree ivkC dq.epk, dq.epk,
        O .H_ss (alg.pkeDecrypt s dq.ctX, O .H_ct dq.ctX))) dq.aeadCt with
    | none => rfl
    | some pt =>
      by_cases hct : dq.ctX = alg.pkeEncrypt
          (O .H_FO (alg.pkeDecrypt s dq.ctX,
            O .H_pk (alg.derivePk s (O .H_div (matSeed, alg.extractDiv pt)))))
          (alg.derivePk s (O .H_div (matSeed, alg.extractDiv pt))) (alg.pkeDecrypt s dq.ctX)
      · have hv : Xiphos.U12.FoValid (gameXiphosPrimitives alg s z matSeed O)
            (gameNoteLayer alg s z matSeed O ivkC dq.epk) () dq.ctX dq.aeadCt pt := ⟨ha, hct⟩
        have hok := (Xiphos.U12.deferredOrderStage1_eq_ok_iff
          (gameXiphosPrimitives alg s z matSeed O)
          (gameNoteLayer alg s z matSeed O ivkC dq.epk) () dq.ctX dq.aeadCt pt).mpr hv
        rw [hs1] at hok; cases hok
      · exact (ite_eq_right hct).symm
  | okStage1 pt =>
    have ⟨ha, hct⟩ := (Xiphos.U12.deferredOrderStage1_eq_ok_iff
      (gameXiphosPrimitives alg s z matSeed O)
      (gameNoteLayer alg s z matSeed O ivkC dq.epk) () dq.ctX dq.aeadCt pt).mp hs1
    dsimp only [gameXiphosPrimitives, gameNoteLayer, XiphosProvisionalKey, XiphosPkeDecrypt,
      XiphosSkToPk, XiphosDerivePublicKey, XiphosExpandSecretKey, XiphosEncap] at ha hct ⊢
    rw [ha]; dsimp only; rw [ite_eq_left hct]
    cases alg.checkNote ivkC dq.epk pt <;> rfl

/-- Constant-table `Stage1CTOps` built from the seven live oracle answers returned during a single
`decapU12Game0Comp` evaluation. -/
def gameQueriedStage1CTOps {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (z matSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (epk : T.Epk)
    (cth : T.CtHash) (ssX : T.SharedSecret) (dummyMatSeed : T.Seed) (kEnc : T.AeadKey)
    (rhoD : T.Seed) (pkhD : T.PkHash) (rPrime : T.FoRand) :
    Stage1CTOps
      (gameXiphosPrimitives alg s z matSeed
        (fun i => match i with
          | .H_div => fun _ => rhoD | .H_ct => fun _ => cth | .H_ss => fun _ => ssX
          | .H_fb => fun _ => dummyMatSeed | .H_pk => fun _ => pkhD
          | .H_FO => fun _ => rPrime | .H_KDF => fun _ => kEnc))
      (gameNoteLayer alg s z matSeed
        (fun i => match i with
          | .H_div => fun _ => rhoD | .H_ct => fun _ => cth | .H_ss => fun _ => ssX
          | .H_fb => fun _ => dummyMatSeed | .H_pk => fun _ => pkhD
          | .H_FO => fun _ => rPrime | .H_KDF => fun _ => kEnc) ivkC epk)
      T.Epk :=
  gameStage1CTOps alg contracts s z matSeed _ ivkC epk

/-- Trace projection of `stage1U12CT` on the live queried oracle answers of `decapU12Game0Comp`. -/
def queriedStage1Trace {T : XiphosTypes} (alg : XiphosAlg T) (contracts : Stage1LeafCTContracts T)
    (s : T.SecretVec) (z matSeed : T.Seed) (ivkC : T.ClassicalIvk) (dq : DecapQuery T)
    (cth : T.CtHash) (ssX : T.SharedSecret) (dummyMatSeed : T.Seed) (kEnc : T.AeadKey)
    (rhoD : T.Seed) (pkhD : T.PkHash) (rPrime : T.FoRand) : Trace :=
  (stage1U12CT
    (gameQueriedStage1CTOps alg contracts s z matSeed ivkC dq.epk cth ssX dummyMatSeed kEnc
      rhoD pkhD rPrime)
    ⟨dq.ctX, dq.aeadCt, dq.epk⟩ ⟨()⟩).2

/-- `queriedStage1Trace` equals `publicStage1Trace contracts dq` independently of all secrets and
oracle responses. -/
theorem queriedStage1Trace_eq_publicStage1Trace {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (z matSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (dq : DecapQuery T)
    (cth : T.CtHash) (ssX : T.SharedSecret) (dummyMatSeed : T.Seed) (kEnc : T.AeadKey)
    (rhoD : T.Seed) (pkhD : T.PkHash) (rPrime : T.FoRand) :
    queriedStage1Trace alg contracts s z matSeed ivkC dq cth ssX dummyMatSeed kEnc rhoD pkhD rPrime =
      publicStage1Trace contracts dq :=
  stage1GameLeak_eq_publicStage1Trace alg contracts s z matSeed _ ivkC dq

/-- Leakage-augmented single-`matSeed` Game 0 decryption oracle performing the exact same seven
oracle queries as `Model.decapU12Game0Comp` and attaching `queriedStage1Trace` from
`stage1U12CT`. -/
def decapU12Game0LeakComp {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (matSeed z : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T) :
    MultiOracleComp (xiphosOracleSpec T) (U12Outcome T.Note × Trace) :=
  let m := alg.pkeDecrypt s q.ctX
  let ecdhSS := alg.kaAgree ivkC q.epk
  .query .H_ct q.ctX fun cth =>
  .query .H_ss (m, cth) fun ssX =>
  .query .H_fb (z, cth) fun dummyMatSeed =>
  .query .H_KDF (ecdhSS, q.epk, ssX) fun kEnc =>
  let pt? := alg.aeadDecrypt kEnc q.aeadCt
  let (selMatSeed, selD) := match pt? with
    | some pt => (matSeed, alg.extractDiv pt)
    | none => (dummyMatSeed, alg.zeroDiv)
  .query .H_div (selMatSeed, selD) fun rhoD =>
  let pkD := alg.derivePk s rhoD
  .query .H_pk pkD fun pkhD =>
  .query .H_FO (m, pkhD) fun rPrime =>
  let ctPrime := alg.pkeEncrypt rPrime pkD m
  let tr := queriedStage1Trace alg contracts s z matSeed ivkC q cth ssX dummyMatSeed kEnc
    rhoD pkhD rPrime
  match pt? with
  | none => .pure (.botStage1, tr)
  | some pt =>
    if q.ctX = ctPrime then
      match alg.checkNote ivkC q.epk pt with
      | none => .pure (.botStage2, tr)
      | some n => .pure (.note n, tr)
    else
      .pure (.botStage1, tr)

/-- Binding `decapU12Game0LeakComp` to a continuation that substitutes `publicStage1Trace` agrees
identically with binding `Model.decapU12Game0Comp`. -/
theorem decapU12Game0LeakComp_bind_eq {T : XiphosTypes} {α : Type} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (matSeed z : T.Seed)
    (ivkC : T.ClassicalIvk) (q : DecapQuery T)
    (k : U12Outcome T.Note × Trace → MultiOracleComp (xiphosOracleSpec T) α) :
    (decapU12Game0LeakComp alg contracts s matSeed z ivkC q >>= k) =
      (decapU12Game0Comp alg s matSeed z ivkC q >>= fun out =>
        k (out, publicStage1Trace contracts q)) := by
  unfold decapU12Game0LeakComp decapU12Game0Comp
  dsimp only [Bind.bind, MultiOracleComp.bind]
  congr 1; funext cth; congr 1; funext ssX; congr 1; funext dummyMatSeed; congr 1; funext kEnc
  congr 1; funext rhoD; congr 1; funext pkhD; congr 1; funext rPrime
  rw [queriedStage1Trace_eq_publicStage1Trace]
  generalize alg.aeadDecrypt kEnc q.aeadCt = opt
  cases opt with
  | none => rfl
  | some pt =>
    dsimp only
    by_cases hct : q.ctX = alg.pkeEncrypt rPrime (alg.derivePk s rhoD) (alg.pkeDecrypt s q.ctX)
    · rw [ite_eq_left hct, ite_eq_left hct]
      cases alg.checkNote ivkC q.epk pt <;> rfl
    · rw [ite_eq_right hct, ite_eq_right hct]; rfl

/-! ## Classical ROM: leakage-augmented `O_Dec^{U12+Leak}` and zero-leakage transfer -/

/-- Adaptive CCA adversary receiving `(U12Outcome T.Note, Trace)` from `O_Dec^{U12+Leak}`. -/
inductive CcaLeakAdv (T : XiphosTypes) (α : Type) where
  /-- Terminate and return a final output. -/ | pure (a : α)
  /-- Direct query to random oracle `i` at point `t`. -/
  | roQuery (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i → CcaLeakAdv T α)
  /-- Query to `O_Dec^{U12+Leak}`, returning the U-12 outcome and its leakage trace. -/
  | decQuery (q : DecapQuery T) (k : U12Outcome T.Note × Trace → CcaLeakAdv T α)

/-- Exact query-budget certificate for `CcaLeakAdv`. -/
inductive CcaLeakQueryBound {T : XiphosTypes} {α : Type} :
    CcaLeakAdv T α → (XiphosOracleId → ℕ) → ℕ → Prop
  | pure (a : α) (qRO : XiphosOracleId → ℕ) (qD : ℕ) : CcaLeakQueryBound (.pure a) qRO qD
  | roQuery {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
      {k : (xiphosOracleSpec T).range i → CcaLeakAdv T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ} (h : ∀ r, CcaLeakQueryBound (k r) qRO qD) :
      CcaLeakQueryBound (.roQuery i t k) (Function.update qRO i (qRO i + 1)) qD
  | decQuery {q : DecapQuery T} {k : U12Outcome T.Note × Trace → CcaLeakAdv T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ} (h : ∀ out, CcaLeakQueryBound (k out) qRO qD) :
      CcaLeakQueryBound (.decQuery q k) qRO (qD + 1)

/-- Unified adaptive adversary querying `O_Dec^{U12+Leak}` over `PublicView T M`. -/
structure UnifiedCcaLeakAdversary (T : XiphosTypes) (M : ℕ) where
  /-- Adaptive adversary computation given `PublicView T M`. -/ run : PublicView T M → CcaLeakAdv T Bool
  /-- Per-oracle direct random-oracle query budget. -/ qRO : XiphosOracleId → ℕ
  /-- `O_Dec^{U12+Leak}` query budget. -/ qD : ℕ
  /-- Query budget certificate valid on every `PublicView T M`. -/
  queryBound : ∀ view, CcaLeakQueryBound (run view) qRO qD

/-- Offline simulator stripping `Trace` by recomputing `pubTrace q` locally with zero access to `s`. -/
def stripLeakAdv {T : XiphosTypes} {α : Type} (pubTrace : DecapQuery T → Trace) :
    CcaLeakAdv T α → CcaAdversary T α
  | .pure a => .pure a
  | .roQuery i t k => .roQuery i t fun r => stripLeakAdv pubTrace (k r)
  | .decQuery q k => .decQuery q fun out => stripLeakAdv pubTrace (k (out, pubTrace q))

/-- `stripLeakAdv` preserves the exact `(qRO, qD)` query budget. -/
theorem stripLeakAdv_queryBound {T : XiphosTypes} {α : Type}
    (pubTrace : DecapQuery T → Trace) {A : CcaLeakAdv T α}
    {qRO : XiphosOracleId → ℕ} {qD : ℕ} (hq : CcaLeakQueryBound A qRO qD) :
    CcaQueryBound (stripLeakAdv pubTrace A) qRO qD := by
  induction hq with
  | pure a qRO qD => exact .pure a qRO qD
  | roQuery _ ih => exact .roQuery ih
  | @decQuery q _ _ _ _ ih => exact .decQuery fun out => ih (out, pubTrace q)

/-- Convert a `UnifiedCcaLeakAdversary` into a standard `UnifiedCcaAdversary`. -/
def stripUnifiedLeakAdv {T : XiphosTypes} {M : ℕ}
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (A : UnifiedCcaLeakAdversary T M) : UnifiedCcaAdversary T M :=
  { run view := stripLeakAdv (pubTrace view) (A.run view), qRO := A.qRO, qD := A.qD
    queryBound view := stripLeakAdv_queryBound (pubTrace view) (A.queryBound view) }

/-- Compile a `CcaLeakAdv` against the real single-`matSeed` Game 0 oracle `decapU12Game0LeakComp`
whose leakage trace comes directly from `stage1U12CT`. -/
def compileCcaLeakGame0 {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (matSeed z : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) :
    CcaLeakAdv T Bool → MultiOracleComp (xiphosOracleSpec T) Bool
  | .pure b => .pure b
  | .roQuery i t k => .query i t fun r =>
      compileCcaLeakGame0 alg contracts s matSeed z ivkC challenge (k r)
  | .decQuery dq k =>
    if dq = challenge then
      compileCcaLeakGame0 alg contracts s matSeed z ivkC challenge
        (k (.botStage1, publicStage1Trace contracts dq))
    else
      decapU12Game0LeakComp alg contracts s matSeed z ivkC dq >>= fun res =>
        compileCcaLeakGame0 alg contracts s matSeed z ivkC challenge (k res)

/-- Internal helper: `compileCcaLeakGame0` reduces identically to `Model.compileCcaGame0` run by
the offline simulator `stripLeakAdv (publicStage1Trace contracts)`. -/
private theorem compileCcaLeakGame0_eq_strip_aux {T : XiphosTypes} (alg : XiphosAlg T)
    (contracts : Stage1LeafCTContracts T) (s : T.SecretVec) (matSeed z : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T) :
    ∀ A : CcaLeakAdv T Bool,
      compileCcaLeakGame0 alg contracts s matSeed z ivkC challenge A =
        compileCcaGame0 alg s matSeed z ivkC challenge
          (stripLeakAdv (publicStage1Trace contracts) A)
  | .pure _ => rfl
  | .roQuery i t k => by
    simp only [compileCcaLeakGame0, compileCcaGame0, stripLeakAdv]
    congr 1; funext r
    exact compileCcaLeakGame0_eq_strip_aux alg contracts s matSeed z ivkC challenge (k r)
  | .decQuery dq k => by
    simp only [compileCcaLeakGame0, compileCcaGame0, stripLeakAdv]
    split_ifs
    · exact compileCcaLeakGame0_eq_strip_aux alg contracts s matSeed z ivkC challenge
        (k (.botStage1, publicStage1Trace contracts dq))
    · rw [decapU12Game0LeakComp_bind_eq]
      congr 1; funext out
      exact compileCcaLeakGame0_eq_strip_aux alg contracts s matSeed z ivkC challenge
        (k (out, publicStage1Trace contracts dq))

/-- Game 0 computation with `O_Dec^{U12+Leak}` mirroring `UnifiedROM.toGame0Comp` and returning
the live `stage1U12CT` leakage trace via `decapU12Game0LeakComp`. -/
def toGame0LeakComp {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)
    (contracts : Stage1LeafCTContracts T)
    (s : T.SecretVec) (matSeed z : T.Seed)
    (mStar : T.Msg) (b : Bool) (A : UnifiedCcaLeakAdversary T M) :
    MultiOracleComp (xiphosOracleSpec T) Bool :=
  let cfg := ucfg.cfg
  queryDivSeedsFin matSeed M cfg.diversifiers >>= fun rho =>
  let inst : MLWRInstance T.Seed Sample M :=
    (rho, fun j => cfg.seededPke.keyCfg.roundProd (rho j) s)
  let pkStar := cfg.alg.derivePk s (rho cfg.challengeIdx)
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw := cfg.seededPke.encrypt (rho cfg.challengeIdx)
    (cfg.seededPke.keyCfg.roundProd (rho cfg.challengeIdx) s) (cfg.genSecret rStar) mStar
  let ctStar := cfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
  let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
  compileCcaLeakGame0 cfg.alg contracts s matSeed z cfg.ivkC view.challenge (A.run view)

section ClassicalTransfer
variable {T : XiphosTypes} {EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
  (ucfg : UnifiedConfig T EncSecret Matrix Sample CtU CtMask CtTag M)

/-- **Leakage-augmented real single-`matSeed` Unified Game 0 distribution** over `O_Dec^{U12+Leak}`,
wired directly to `stage1U12CT` via `decapU12Game0LeakComp` (no uncoupled `actualLeak` callback). -/
noncomputable def unifiedGame0LeakDist (contracts : Stage1LeafCTContracts T)
    (A : UnifiedCcaLeakAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform T.Seed).bind fun matSeed =>
      (uniform T.Seed).bind fun z =>
        (uniform T.Msg).bind fun mStar =>
          ((toGame0LeakComp ucfg contracts s matSeed z mStar b A).runRandom []).map Prod.fst

omit [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- Internal helper: `unifiedGame0LeakDist` equals `unifiedGame0Dist` on the offline simulator
`stripUnifiedLeakAdv (fun _ => publicStage1Trace contracts) A`. -/
private theorem unifiedGame0LeakDist_eq_strip_aux (contracts : Stage1LeafCTContracts T)
    (A : UnifiedCcaLeakAdversary T M) (b : Bool) :
    unifiedGame0LeakDist ucfg contracts A b =
      unifiedGame0Dist ucfg
        (stripUnifiedLeakAdv (fun _ => publicStage1Trace contracts) A) b := by
  have hcomp : ∀ s matSeed z mStar,
      toGame0LeakComp ucfg contracts s matSeed z mStar b A =
        toGame0Comp ucfg s matSeed z mStar b
          (stripUnifiedLeakAdv (fun _ => publicStage1Trace contracts) A) := by
    intro s matSeed z mStar
    unfold toGame0LeakComp toGame0Comp stripUnifiedLeakAdv
    dsimp only
    congr 1; funext rho; congr 1; funext pkhStar; congr 1; funext rStar
    congr 1; funext cthStar; congr 1; funext ssStar; congr 1; funext kStar
    exact compileCcaLeakGame0_eq_strip_aux _ _ _ _ _ _ _ _
  unfold unifiedGame0LeakDist unifiedGame0Dist
  congr 1; funext s; congr 1; funext matSeed; congr 1; funext z; congr 1; funext mStar
  rw [hcomp s matSeed z mStar]

/-- **Classical-ROM Zero-Leakage Transfer Theorem (`leakage_augmented_rom_ind_cca2_prob_le`).**
Any leakage-augmented adaptive adversary observing the live `stage1U12CT` trace on real
single-`matSeed` Game 0 achieves zero extra advantage over
`xiphos_unified_rom_ind_cca2_u12_prob_le` on the offline simulator (no uncoupled
`actualLeak` / `hct` callback). -/
theorem leakage_augmented_rom_ind_cca2_prob_le
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∑' s, ucfg.cfg.pke.keyCfg.secretDist s *
      ∑' rho : Fin M → T.Seed, (uniform (Fin M → T.Seed)) rho *
        pkeMaxKeyDfr ucfg.cfg.alg s
          (fun j => (ucfg.cfg.diversifiers j, ucfg.cfg.alg.derivePk s (rho j))) ≤ δ_DFR)
    (hSpread : ∀ pk m' ct, (uniform T.FoRand).toOuterMeasure
      {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ c, (uniform T.AeadKey).toOuterMeasure
      {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (contracts : Stage1LeafCTContracts T) (A : UnifiedCcaLeakAdversary T M) :
    let A' := stripUnifiedLeakAdv (fun _ => publicStage1Trace contracts) A
    let u12 : ℝ≥0∞ :=
      (A'.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A'.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A'.qD : ℝ≥0∞) * (ε_aead +
        ((A'.qRO .H_KDF + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A'.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A'.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    pmfDist (unifiedGame0LeakDist ucfg contracts A false)
            (unifiedGame0LeakDist ucfg contracts A true) ≤
      7 * (mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' false)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' false)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A' false) +
          mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' true)) +
          mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.seededPke (unifiedGuardOwCpaAdversary ucfg A' true)) +
          samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
            (unifiedGuardGenSecretDist ucfg A' true)) +
      (samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        samplerDistAdvantage ucfg.cfg.genSecret ucfg.cfg.pke.encSecretDist
          (game34GenSecretDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true) +
        mlwrAdvantage ucfg.cfg.seededPke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true) +
        mlwrAdvantage ucfg.cfg.seededPke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A')) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A') +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A')) +
      2 * (game01FullErr (T := T) A'.qRO A'.qD +
        δ_DFR +
        (A'.qD : ℝ≥0∞) * ε_aead +
        8 * u12 +
        7 * (((A'.qRO .H_FO + A'.qRO .H_ss + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Msg) +
        7 * (((A'.qRO .H_KDF + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret) +
        7 * (((1 + A'.qRO .H_pk + A'.qD).choose 2 : ℕ) / Fintype.card T.PkHash +
          ((A'.qRO .H_div + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card T.Seed) +
        3 * (((1 + A'.qRO .H_ct + A'.qD).choose 2 : ℕ) / Fintype.card T.CtHash) +
        8 * ((A'.qD : ℝ≥0∞) * γ) +
        (A'.qRO .H_FO : ℝ≥0∞) * γ +
        13 * ((M.choose 2 : ℕ) / Fintype.card T.Seed) +
        9 * ((M.choose 2 : ℕ) / Fintype.card T.PkHash)) := by
  rw [unifiedGame0LeakDist_eq_strip_aux ucfg contracts A false,
    unifiedGame0LeakDist_eq_strip_aux ucfg contracts A true]
  exact xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hDFR hSpread hAead
    (stripUnifiedLeakAdv (fun _ => publicStage1Trace contracts) A)

end ClassicalTransfer

/-! ## Interactive QROM: leakage-augmented `O_Dec^{U12+Leak}` and zero-leakage transfer -/

/-- Enrich a plain transcript with deterministic public leakage traces (no `[Fintype Trace]`). -/
def enrichTranscript {Q Resp : Type} (pubTrace : Q → Trace) {r : ℕ}
    (τ : Transcript Q Resp r) : Transcript Q (Resp × Trace) r :=
  fun k => ((τ k).1, ((τ k).2, pubTrace (τ k).1))

/-- `enrichTranscript` commutes with `realizeTranscript`. -/
theorem enrichTranscript_realize {Q Resp : Type} (pubTrace : Q → Trace) {qD r : ℕ}
    (hr : r ≤ qD) (O_dec : Fin qD → Q → Resp) (qs : Fin r → Q) :
    enrichTranscript pubTrace (realizeTranscript hr O_dec qs) =
      realizeTranscript hr (fun k q => (O_dec k q, pubTrace q)) qs := rfl

section QromTransfer
variable {T : XiphosTypes}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
  {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Adaptive interactive quantum adversary receiving `(U12Outcome T.Note, Trace)` per round. -/
structure InteractiveXiphosLeakQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Fixed quantum oracle schedule per inter-query block. -/ sched : Fin (qD + 1) → List XiphosOracleId
  /-- Normalized initial state prepared from `PublicView T M`. -/ initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Unit norm of `initStateOf`. -/ initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Adaptive block unitaries depending on the leakage-augmented transcript. -/
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note × Trace) r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ] QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Unitarity of every block unitary. -/ blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical decryption query extractor for round `r`. -/ queryExtractOf : PublicView T M → Fin qD → MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  /-- Final measurement projector depending on the leakage-augmented transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note × Trace) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ] QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Projector proof for `outProjOf`. -/ outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

/-- Per-oracle quantum query budget of `InteractiveXiphosLeakQAdv`. -/
def InteractiveXiphosLeakQAdv.qRO (A : InteractiveXiphosLeakQAdv T M m qD W) (i : XiphosOracleId) : ℕ :=
  totalQueryCount A.sched i

/-- Offline QROM simulator attaching public trace `pubTrace pv q` to each classical answer. -/
def stripLeakInteractiveQAdv (pubTrace : PublicView T M → DecapQuery T → Trace)
    (A : InteractiveXiphosLeakQAdv T M m qD W) : InteractiveXiphosQAdv T M m qD W where
  sched := A.sched
  initStateOf := A.initStateOf
  initStateOf_norm := A.initStateOf_norm
  blockUnitariesOf pv r τ k := A.blockUnitariesOf pv r (enrichTranscript (pubTrace pv) τ) k
  blockUnitariesOf_unitary pv r τ k := A.blockUnitariesOf_unitary pv r (enrichTranscript (pubTrace pv) τ) k
  queryExtractOf := A.queryExtractOf
  outProjOf pv τ := A.outProjOf pv (enrichTranscript (pubTrace pv) τ)
  outProjOf_isProj pv τ := A.outProjOf_isProj pv (enrichTranscript (pubTrace pv) τ)

/-- Branch state of `InteractiveXiphosLeakQAdv` against leakage-augmented oracle `O_leak`. -/
def branchStateAuxLeak (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_leak : Fin qD → DecapQuery T → U12Outcome T.Note × Trace) :
    (r : ℕ) → (hr : r ≤ qD) → (Fin r → DecapQuery T) →
      QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  | 0, _, _ => runBlockOp H (A.sched ⟨0, Nat.zero_lt_succ qD⟩)
      (A.blockUnitariesOf pv ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) (A.initStateOf pv)
  | r + 1, hr, qs => runBlockOp H (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
      (A.blockUnitariesOf pv ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_leak qs))
      (coordProj {s | A.queryExtractOf pv ⟨r, hr⟩ s = qs (Fin.last r)}
        (branchStateAuxLeak A pv H O_leak r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)))

/-- Acceptance probability of `InteractiveXiphosLeakQAdv` against `(H, O_leak)`. -/
noncomputable def interactiveProbLeak (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_leak : Fin qD → DecapQuery T → U12Outcome T.Note × Trace) : ℝ :=
  ∑ qs : Fin qD → DecapQuery T,
    measProb (A.outProjOf pv (realizeTranscript (le_refl qD) O_leak qs))
      (branchStateAuxLeak A pv H O_leak qD (le_refl qD) qs)

/-- `branchStateAuxLeak` against `(O_dec, pubTrace)` equals `branchStateAux` of the simulator. -/
theorem branchStateAuxLeak_eq_strip (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → DecapQuery T),
      branchStateAuxLeak A pv H (fun k q => (O_dec k q, pubTrace pv q)) r hr qs =
        branchStateAux ((stripLeakInteractiveQAdv pubTrace A).toInteractiveQAlg pv) H O_dec r hr qs
  | 0, _, _ => by
    simp only [branchStateAuxLeak, branchStateAux, InteractiveXiphosQAdv.toInteractiveQAlg,
      stripLeakInteractiveQAdv]
    have h0 : enrichTranscript (pubTrace pv)
        (Fin.elim0 : Transcript (DecapQuery T) (U12Outcome T.Note) 0) = Fin.elim0 :=
      funext fun k => Fin.elim0 k
    rw [h0]
  | r + 1, hr, qs => by
    simp only [branchStateAuxLeak, branchStateAux, InteractiveXiphosQAdv.toInteractiveQAlg,
      stripLeakInteractiveQAdv]
    rw [branchStateAuxLeak_eq_strip A pv pubTrace H O_dec r (Nat.le_of_succ_le hr),
      enrichTranscript_realize]; rfl

/-- **Exact QROM simulation identity.** -/
theorem interactiveProbLeak_eq_strip (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    interactiveProbLeak A pv H (fun k q => (O_dec k q, pubTrace pv q)) =
      interactiveProb ((stripLeakInteractiveQAdv pubTrace A).toInteractiveQAlg pv) H O_dec := by
  unfold interactiveProbLeak interactiveProb runInteractiveQAlg
  refine Finset.sum_congr rfl fun qs _ => ?_
  rw [branchStateAuxLeak_eq_strip A pv pubTrace H O_dec qD (le_refl qD) qs]
  simp only [InteractiveXiphosQAdv.toInteractiveQAlg, stripLeakInteractiveQAdv, enrichTranscript_realize]

/-- **Leakage-augmented Honest Live Interactive QROM Game 0 probability**, with leakage defined
directly as `stage1GameLeak` (`(stage1U12CT ...).2`) evaluated on the game's live secrets and
7-oracle table (no uncoupled `actualLeak` callback). -/
noncomputable def probHonestGame0Leak (cfg : HonestQromConfig T M m)
    (contracts : Stage1LeafCTContracts T)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed; letI : Fintype T.CtHash := T.fintypeCtHash
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    (∑ fbBits : T.CtHash → BitVec m, (∑ z : T.Seed, (∑ ms : T.Seed,
      avgCtPkFo fun hCt hPk hFO =>
        let tbl := smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO
        interactiveProbLeak A pv tbl
          (fun _ q => (honestRealDecapOracle cfg smp b ms z fbBits hCt hPk hFO q,
            stage1GameLeak cfg.alg contracts smp.secretVec z ms
              (cfg.codec.toTables tbl) cfg.ivkC q))) /
      (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
    (Fintype.card (T.CtHash → BitVec m) : ℝ)

/-- Internal helper: `probHonestGame0Leak` equals `probHonestGame0` on the offline simulator. -/
private theorem probHonestGame0Leak_eq_strip_aux (cfg : HonestQromConfig T M m)
    (contracts : Stage1LeafCTContracts T)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (b : Bool) :
    probHonestGame0Leak cfg contracts A b =
      probHonestGame0 cfg (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A) b := by
  unfold probHonestGame0Leak probHonestGame0
  simp only [stage1GameLeak_eq_publicStage1Trace]
  simp_rw [interactiveProbLeak_eq_strip (pubTrace := fun _ q => publicStage1Trace contracts q)]

/-- **Interactive-QROM zero-leakage transfer theorem (`leakage_augmented_qrom_ind_cca2_prob_le`).**
Any leakage-augmented quantum adversary observing the live `(stage1U12CT ...).2` trace on Honest
Game 0 achieves zero extra advantage over `honest_live_qrom_ind_cca2_u12_prob_le` on the offline
simulator (no uncoupled `actualLeak` / `hct` callback).

Conditional on `W12` (`LiveHop12Witness`, with `ffpGame` pinned to `canonicalMFfpNgGameOfCfg cfg`,
explicit unreduced `εTable13`/`εTable32` table-programming gaps, and remaining C3 witness-chosen
fields) and `hMatchCap`. Holds for any fixed `msgEnum : List T.Msg` (the unused `hMsgComplete`
binder was removed in Wave 10; faithful simulation of the full message space requires passing a
complete `msgEnum`). -/
theorem leakage_augmented_qrom_ind_cca2_prob_le {γ : ℕ}
    {X_ext Z_ext α_ext State_ffp Z_int : Type}
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.SecretVec] [DecidableEq T.SecretVec]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype State_ffp] [Fintype Z_int]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (contracts : Stage1LeafCTContracts T)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (msgEnum : List T.Msg)
    (hqOwPos : 0 < (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A).qRO .H_FO +
      (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A).qRO .H_ss)
    (matchCap : ℕ)
    (hMatchCap : ∀ (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) (q : DecapQuery T), q.ctX ≠ smp.challengeCt cfg →
      (simCandSsSet cfg (fun j => (smp.pubKeys cfg j).2) hCt smp.hSs hPk hFO msgEnum q).card ≤
        matchCap)
    (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A) msgEnum b) :
    let A' := stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A
    letI : Fintype T.Seed := T.fintypeSeed; letI : Nonempty T.Seed := T.nonemptySeed
    letI : Fintype T.FoRand := T.fintypeFoRand; letI : Nonempty T.FoRand := T.nonemptyFoRand
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg; letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Pk := T.decEqPk; letI : DecidableEq T.Seed := T.decEqSeed
    let perBit (b : Bool) : ℝ :=
      liveQromPerBitBound (γ := γ) cfg A'.qRO (cfg.challengePt b)
        (W12 b).intCtxtAdv (W12 b).εFresh (W12 b).ffpGame.toGame (W12 b).ffpAdv (W12 b).δInd
        (W12 b).εTable13 (W12 b).εTable32
        (honestCtCollProb cfg A' msgEnum b)
        (liveOwStepBound cfg br A' msgEnum b)
        matchCap
        (samplerDistAdvantage br.genSecret br.pke.encSecretDist
          (liveGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A' msgEnum b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg M
          (liveGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A' msgEnum b)).toReal
        (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.genMat br.encodePk br.encodeCt A' msgEnum b)).toReal
    |probHonestGame0Leak cfg contracts A false - probHonestGame0Leak cfg contracts A true| ≤
      perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A' msgEnum)).toReal := by
  rw [probHonestGame0Leak_eq_strip_aux cfg contracts A false,
    probHonestGame0Leak_eq_strip_aux cfg contracts A true]
  exact honest_live_qrom_ind_cca2_u12_prob_le cfg br
    (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A)
    msgEnum hqOwPos matchCap hMatchCap W12

/-- **Witness-free interactive-QROM zero-leakage transfer theorem.**
Any leakage-augmented quantum adversary observing the live `(stage1U12CT ...).2` trace on Honest
Game 0 achieves zero extra advantage over `honest_implicit_hq_ind_cca2_u12_prob_le`, eliminating
`LiveHop12Witness`, `liveSimOracleFull`, `hMatchCap`, `εTable13`, `εTable32`, and `hMsgComplete`.
Still conditional on `Stage1LeafCTContracts` (external per-leaf CT assumptions) and the explicit
spread/DFR/AEAD hypotheses of `honest_implicit_hq_ind_cca2_u12_prob_le`. -/
theorem leakage_augmented_implicit_hq_ind_cca2_u12_prob_le
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (contracts : Stage1LeafCTContracts T)
    (A : InteractiveXiphosLeakQAdv T M m qD W)
    (hqOwPos : 0 < (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A).qRO .H_FO +
      (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A).qRO .H_ss)
    {εSpreadUnpub εSpread εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg εSpread)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let A' := stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A
    |probHonestGame0Leak cfg contracts A false - probHonestGame0Leak cfg contracts A true| ≤
      implicitHqPerBitBound cfg br A' false hqOwPos εSpreadUnpub εSpread εDfr εFresh +
      implicitHqPerBitBound cfg br A' true hqOwPos εSpreadUnpub εSpread εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A')).toReal := by
  rw [probHonestGame0Leak_eq_strip_aux cfg contracts A false,
    probHonestGame0Leak_eq_strip_aux cfg contracts A true]
  exact honest_implicit_hq_ind_cca2_u12_prob_le cfg br
    (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A)
    hqOwPos hspreadUnpub hspread hdfr hfresh

/-- **Witness-free interactive-QROM zero-leakage transfer (linear-in-`δ` `goodCoins` bound).**
Transfers `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le` directly to any leakage-augmented
quantum adversary observing `(stage1U12CT ...).2`, eliminating `LiveHop12Witness`,
`liveSimOracleFull`, `hMatchCap`, `εTable13`, `εTable32`, and `hMsgComplete`.
Still conditional on `Stage1LeafCTContracts` (external per-leaf CT assumptions) and the explicit
spread/DFR/AEAD hypotheses of `honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le`. -/
theorem leakage_augmented_implicit_hq_goodCoins_ind_cca2_u12_prob_le
    {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (contracts : Stage1LeafCTContracts T)
    (A : InteractiveXiphosLeakQAdv T M m qD W)
    (hqOwPos : 0 < (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A).qRO .H_FO +
      (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A).qRO .H_ss)
    {εSpreadUnpub εSpread εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg εSpread)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    let A' := stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A
    |probHonestGame0Leak cfg contracts A false - probHonestGame0Leak cfg contracts A true| ≤
      implicitHqGoodCoinsPerBitBound cfg br A' false hqOwPos εSpreadUnpub εSpread εDfr εFresh +
      implicitHqGoodCoinsPerBitBound cfg br A' true hqOwPos εSpreadUnpub εSpread εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A')).toReal := by
  rw [probHonestGame0Leak_eq_strip_aux cfg contracts A false,
    probHonestGame0Leak_eq_strip_aux cfg contracts A true]
  exact honest_implicit_hq_goodCoins_ind_cca2_u12_prob_le cfg br
    (stripLeakInteractiveQAdv (fun _ q => publicStage1Trace contracts q) A)
    hqOwPos hspreadUnpub hspread hdfr hfresh

end QromTransfer

/-! ## Converse attack theorem: branching AEAD recovers a pre-FO PC oracle -/

section BranchingAttack
variable {P : XiphosPrimitives} {SymKey EncCt Plaintext Tag Note : Type}
  (B : AeadCTBundle SymKey EncCt Plaintext Tag)
  (kdf : P.K → SymKey) (extractDiv : Plaintext → P.D)

/-- Stage-1 Xiphos + Berik U-12 using **branching** AEAD decryption (`symDecryptBranching`).
Uses traceless `ctEq` for the ciphertext equality check conservatively: even with a zero-trace
ciphertext compare, branching AEAD already leaks `.branch true`. -/
def stage1U12BranchingCT (_checkNote : Plaintext → Option Note) (sk : P.Sk) (ct : P.Ct)
    (cEnc : EncCt) : CTComp (Xiphos.U12.Stage1Outcome Plaintext) :=
  let exp := XiphosExpandSecretKey P sk
  let m := P.pkeDecrypt exp.s ct
  CTComp.bind (symDecryptBranching B (kdf (P.H_ss m (P.H_ct ct))) cEnc) fun innerOpt =>
    match innerOpt with
    | none => CTComp.pure .botStage1
    | some pt =>
      let derived := XiphosDerivePublicKey P exp.s exp.matSeed (extractDiv pt)
      CTComp.bind (@ctEq P.Ct P.decEqCt ct (P.pkeEncrypt (P.H_fo m derived.pkh).pkeRand derived.pk m))
        fun ok => ctSelect ok (.okStage1 pt) .botStage1

/-- **Converse Attack Theorem (`branching_closure_recovers_pc_oracle`).** Branching AEAD exposes
`aeadTagValid (kdf (H_ss (PkeDecrypt s ct) (H_ct ct))) cEnc` even when Stage 1 outputs `.botStage1`. -/
theorem branching_closure_recovers_pc_oracle (_checkNote : Plaintext → Option Note) (sk : P.Sk)
    (ct : P.Ct) (cEnc : EncCt) :
    let res := stage1U12BranchingCT B kdf extractDiv _checkNote sk ct cEnc
    (traceTookValidTagBranch res.2 = true ↔
      aeadTagValid B (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct)))
        cEnc = true) ∧
    (aeadTagValid B (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct)))
        cEnc = true →
      (∀ pt,
        aeadDecryptOf B (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct)))
          cEnc = some pt →
        ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk (extractDiv pt))).ct) →
      res.1 = .botStage1 ∧ traceTookValidTagBranch res.2 = true) := by
  intro res
  set symKey := kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))
  have htrace : res.2 = (symDecryptBranching B symKey cEnc).2 := by
    dsimp only [res, stage1U12BranchingCT]; rw [CTComp.bind_snd]
    cases (symDecryptBranching B symKey cEnc).1 <;>
      simp only [ctEq, ctSelect, CTComp.bind_snd, CTComp.pure_snd, List.append_nil, symKey]
  refine ⟨by rw [htrace]; exact branching_trace_has_branch_true_iff B symKey cEnc, fun hvalid hfoNe => ?_⟩
  have hbr : traceTookValidTagBranch res.2 = true :=
    htrace ▸ (branching_trace_has_branch_true_iff B symKey cEnc).mpr hvalid
  have haead : (symDecryptBranching B symKey cEnc).1 = some (B.chacha20Decrypt symKey cEnc) := by
    rw [← sym_decrypt_select_val_eq_branching, symDecryptSelect_fst]; simp [aeadDecryptOf, hvalid]
  have hne := hfoNe (B.chacha20Decrypt symKey cEnc) (by simp [aeadDecryptOf, hvalid])
  refine ⟨?_, hbr⟩
  dsimp only [res, stage1U12BranchingCT]; rw [CTComp.bind_fst, haead]
  simp only [CTComp.bind_fst, ctEq_fst, ctSelect_fst]
  exact ite_eq_right fun hc => hne (@of_decide_eq_true _ (P.decEqCt _ _) hc)

/-- **Branching leakage breaks non-interference behind `.botStage1`.** -/
theorem branching_closure_distinguishes_behind_botStage1 (_checkNote : Plaintext → Option Note)
    (sk : P.Sk) (ct : P.Ct) (cGood cBad : EncCt)
    (hGood : aeadTagValid B
      (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cGood = true)
    (hBad : aeadTagValid B
      (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cBad = false)
    (hFoNe : ∀ pt,
      aeadDecryptOf B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cGood = some pt →
      ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk (extractDiv pt))).ct) :
    let rGood := stage1U12BranchingCT B kdf extractDiv _checkNote sk ct cGood
    let rBad := stage1U12BranchingCT B kdf extractDiv _checkNote sk ct cBad
    rGood.1 = .botStage1 ∧ rBad.1 = .botStage1 ∧
      traceTookValidTagBranch rGood.2 = true ∧ traceTookValidTagBranch rBad.2 = false := by
  intro rGood rBad
  have ⟨hg1, hg2⟩ := (branching_closure_recovers_pc_oracle B kdf extractDiv _checkNote sk ct cGood).2
    hGood hFoNe
  have hbadVal : rBad.1 = .botStage1 := by
    have haead : (symDecryptBranching B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cBad).1 = none := by
      rw [← sym_decrypt_select_val_eq_branching, symDecryptSelect_fst]; simp [aeadDecryptOf, hBad]
    dsimp only [rBad, stage1U12BranchingCT]; rw [CTComp.bind_fst, haead]; rfl
  have hbadTrace : traceTookValidTagBranch rBad.2 = false := by
    cases h : traceTookValidTagBranch rBad.2 with
    | false => rfl
    | true =>
      exact absurd ((branching_closure_recovers_pc_oracle B kdf extractDiv _checkNote sk ct cBad).1.mp h)
        (by simp [hBad])
  exact ⟨hg1, hbadVal, hg2, hbadTrace⟩

end BranchingAttack

end Xiphos.Leakage
