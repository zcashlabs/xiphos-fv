module

public import Xiphos.Leakage.ConstantTime
public import Xiphos.Leakage.Stage1CT
public import Xiphos.QROM.LiveCapstone
public import Xiphos.Security.UnifiedROM

@[expose] public section

/-!
# Zero-leakage transfer bridge (Classical ROM and Interactive QROM) and PC-oracle attack

Connects `Xiphos.Leakage.Stage1CT` to the end-to-end Classical-ROM (`UnifiedROM`) and Interactive
QROM (`LiveCapstone`) IND-CCA2 + Berik U-12 security theorems:

* **Classical ROM transfer**: `CcaLeakAdversary`, offline simulator `stripLeakAdv` (zero access to
  `s`), `unifiedGame0LeakDist_eq_strip`, and **`leakage_augmented_rom_ind_cca2_prob_le`** (zero
  extra advantage over `xiphos_unified_rom_ind_cca2_u12_prob_le`).
* **Interactive QROM transfer**: `InteractiveXiphosLeakQAdv`, offline simulator
  `stripLeakInteractiveQAdv`, `interactiveProbLeak_eq_strip`, `probGame0Avg3Leak_eq_strip`,
  `probHonestGame0Leak_eq_strip`, and **`leakage_augmented_qrom_ind_cca2_prob_le`** (zero extra
  advantage over the zero-residual `honest_live_qrom_ind_cca2_u12_prob_le`).
* **Converse attack theorem**: `stage1U12BranchingCT` and
  **`branching_closure_recovers_pc_oracle`** showing that replacing `symDecryptSelect` with
  Rust-style `symDecryptBranching` leaks `aeadTagValid (KDF (H_ss (PkeDecrypt s ct) (H_ct ct)))
  encCt` **before** FO re-encryption rejects `ct` (a direct 1-bit plaintext-checking oracle).
-/

namespace Xiphos.QROM

open Xiphos.Oracle Xiphos.Security Xiphos.Spec

/-- Local `Fintype` instance for `DecapQuery T`. -/
local instance instFintypeDecapQuerySBQ (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α`. -/
local instance instFintypeU12OutcomeSBQ (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-- Disjoint union of three oracle domains sharing codomain `BitVec m`. -/
abbrev CompDom3 (D₁ D₂ D₃ : Type) := D₁ ⊕ D₂ ⊕ D₃

/-- Xiphos specialization packing `(H_ct, H_pk, H_FO)` into one `CompDom3` domain. -/
abbrev XiphosCompDom3 (T : XiphosTypes) := CompDom3 T.Ct T.Pk (T.Msg × T.PkHash)

/-- Table family excluding three distinguished oracle slots `i₁, i₂, i₃`. -/
abbrev OtherTables3 (ι : Type) (dom : ι → Type) (outBits : ι → ℕ) (i₁ i₂ i₃ : ι) :=
  (j : {j : ι // j ≠ i₁ ∧ j ≠ i₂ ∧ j ≠ i₃}) → (dom j.1 → BitVec (outBits j.1))

/-- Drop three oracles `i₁, i₂, i₃` from a full table family. -/
def dropOracle3 {ι : Type} {dom : ι → Type} {outBits : ι → ℕ}
    (H : MultiTables ι dom outBits) (i₁ i₂ i₃ : ι) : OtherTables3 ι dom outBits i₁ i₂ i₃ :=
  fun j => H j.1

/-- Merge `H_rest3` with three oracle tables `(H₁, H₂, H₃)`. -/
def mergeTables3 {ι : Type} [DecidableEq ι] {dom : ι → Type} {outBits : ι → ℕ}
    (i₁ i₂ i₃ : ι) (H_rest3 : OtherTables3 ι dom outBits i₁ i₂ i₃)
    (H₁ : dom i₁ → BitVec (outBits i₁))
    (H₂ : dom i₂ → BitVec (outBits i₂))
    (H₃ : dom i₃ → BitVec (outBits i₃)) : MultiTables ι dom outBits := fun j =>
  if h1 : j = i₁ then h1 ▸ H₁
  else if h2 : j = i₂ then h2 ▸ H₂
  else if h3 : j = i₃ then h3 ▸ H₃
  else H_rest3 ⟨j, h1, h2, h3⟩

/-- Uniform average over all `(H_ct, H_pk, H_FO)` table triples (packed as
`XiphosCompDom3 T → BitVec m`). Inlined from the superseded `MultiCompressed` module to preserve
`probGame0Avg3Leak` and `probGame0Avg3Leak_eq_strip`. -/
noncomputable def avgCompDom3 {T : XiphosTypes} [Fintype T.Ct] [Fintype T.Pk] {m : ℕ}
    (f : (XiphosCompDom3 T → BitVec m) → ℝ) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  (∑ H : XiphosCompDom3 T → BitVec m, f H) /
    (Fintype.card (XiphosCompDom3 T → BitVec m) : ℝ)

/-- Replace `(H_ct, H_pk, H_FO)` slots of `H` with the three slices of `H3`. Inlined from the
superseded `MultiCompressed` module to preserve `probGame0Avg3Leak` and
`probGame0Avg3Leak_eq_strip`. -/
def spliceTables3 {T : XiphosTypes} {m : ℕ}
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (H3 : XiphosCompDom3 T → BitVec m) : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) :=
  mergeTables3 .H_ct .H_pk .H_FO (dropOracle3 H .H_ct .H_pk .H_FO)
    (fun c => H3 (Sum.inl c))
    (fun p => H3 (Sum.inr (Sum.inl p)))
    (fun x => H3 (Sum.inr (Sum.inr x)))

/-- Uniform-`(H_ct, H_pk, H_FO)` Game 0 probability (`H_div(mat_seed,·)` and `H_fb(z,·)` coupled;
classical `O_dec` fixed on `E.baseTables`). Inlined from the superseded `MultiCompressed` module
to preserve `probGame0Avg3Leak_eq_strip`. -/
noncomputable def InteractiveXiphosEnv.probGame0Avg3 {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.Msg := T.fintypeMsg; letI : Fintype T.PkHash := T.fintypePkHash
  avgCompDom3 fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProb (A.toInteractiveQAlg pv) (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
          (fun _ => E.realDecapOracle s.2.2 ss pv)) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))

end Xiphos.QROM

namespace Xiphos.Leakage

open Xiphos.Oracle Xiphos.QROM Xiphos.Security Xiphos.Spec
open scoped ENNReal

/-- Local `Fintype` instance for `DecapQuery T`. -/
local instance instFintypeDecapQuerySB (T : XiphosTypes)
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Ct] : Fintype (DecapQuery T) :=
  instFintypeDecapQuery T

/-- Local `Fintype` instance for `U12Outcome α`. -/
local instance instFintypeU12OutcomeSB (α : Type) [Fintype α] : Fintype (U12Outcome α) :=
  instFintypeU12Outcome α

/-! ## Classical ROM: leakage-augmented `O_Dec^{U12+Leak}` and zero-leakage transfer -/

/-- Adaptive CCA adversary receiving `(U12Outcome T.Note, Trace)` from every `O_Dec^{U12+Leak}`
decryption query, while keeping full direct access to all seven random oracles. -/
inductive CcaLeakAdv (T : XiphosTypes) (α : Type) where
  /-- Terminate and return a final output. -/
  | pure (a : α)
  /-- Direct query to random oracle `i` at point `t`. -/
  | roQuery (i : XiphosOracleId) (t : (xiphosOracleSpec T).domain i)
      (k : (xiphosOracleSpec T).range i → CcaLeakAdv T α)
  /-- Query to `O_Dec^{U12+Leak}`, returning both the 3-outcome U-12 result and a leakage trace. -/
  | decQuery (q : DecapQuery T) (k : U12Outcome T.Note × Trace → CcaLeakAdv T α)

/-- Exact query-budget certificate for `CcaLeakAdv`. -/
inductive CcaLeakQueryBound {T : XiphosTypes} {α : Type} :
    CcaLeakAdv T α → (XiphosOracleId → ℕ) → ℕ → Prop
  | pure (a : α) (qRO : XiphosOracleId → ℕ) (qD : ℕ) :
      CcaLeakQueryBound (.pure a) qRO qD
  | roQuery {i : XiphosOracleId} {t : (xiphosOracleSpec T).domain i}
      {k : (xiphosOracleSpec T).range i → CcaLeakAdv T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ r, CcaLeakQueryBound (k r) qRO qD) :
      CcaLeakQueryBound (.roQuery i t k) (Function.update qRO i (qRO i + 1)) qD
  | decQuery {q : DecapQuery T} {k : U12Outcome T.Note × Trace → CcaLeakAdv T α}
      {qRO : XiphosOracleId → ℕ} {qD : ℕ}
      (h : ∀ out, CcaLeakQueryBound (k out) qRO qD) :
      CcaLeakQueryBound (.decQuery q k) qRO (qD + 1)

/-- Unified adaptive adversary querying `O_Dec^{U12+Leak}` over `PublicView T M`. -/
structure UnifiedCcaLeakAdversary (T : XiphosTypes) (M : ℕ) where
  /-- Adaptive adversary computation given `PublicView T M`. -/
  run : PublicView T M → CcaLeakAdv T Bool
  /-- Per-oracle direct random-oracle query budget. -/
  qRO : XiphosOracleId → ℕ
  /-- `O_Dec^{U12+Leak}` query budget. -/
  qD : ℕ
  /-- Query budget certificate valid on every `PublicView T M`. -/
  queryBound : ∀ view, CcaLeakQueryBound (run view) qRO qD

/-- Offline simulator stripping `Trace` from `CcaLeakAdv` by recomputing the public trace
`pubTrace q` locally with zero access to any secret key `s`. -/
def stripLeakAdv {T : XiphosTypes} {α : Type} (pubTrace : DecapQuery T → Trace) :
    CcaLeakAdv T α → CcaAdversary T α
  | .pure a => .pure a
  | .roQuery i t k => .roQuery i t fun r => stripLeakAdv pubTrace (k r)
  | .decQuery q k => .decQuery q fun out => stripLeakAdv pubTrace (k (out, pubTrace q))

/-- `stripLeakAdv` preserves the exact `(qRO, qD)` query budget. -/
theorem stripLeakAdv_queryBound {T : XiphosTypes} {α : Type}
    (pubTrace : DecapQuery T → Trace) {A : CcaLeakAdv T α}
    {qRO : XiphosOracleId → ℕ} {qD : ℕ}
    (hq : CcaLeakQueryBound A qRO qD) :
    CcaQueryBound (stripLeakAdv pubTrace A) qRO qD := by
  induction hq with
  | pure a qRO qD => exact .pure a qRO qD
  | roQuery _ ih => exact .roQuery ih
  | @decQuery q _ _ _ _ ih => exact .decQuery fun out => ih (out, pubTrace q)

/-- Convert a `UnifiedCcaLeakAdversary` into a standard `UnifiedCcaAdversary` by simulating the
public leakage trace offline with zero access to `s`. -/
def stripUnifiedLeakAdv {T : XiphosTypes} {M : ℕ}
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (A : UnifiedCcaLeakAdversary T M) : UnifiedCcaAdversary T M where
  run view := stripLeakAdv (pubTrace view) (A.run view)
  qRO := A.qRO
  qD := A.qD
  queryBound view := stripLeakAdv_queryBound (pubTrace view) (A.queryBound view)

/-- Compile a `CcaLeakAdv` against real `O_Dec^{U12+Leak}` answering `(out, actualLeak q)`. -/
def compileCcaLeakGame0 {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (actualLeak : DecapQuery T → Trace) :
    CcaLeakAdv T Bool → MultiOracleComp (xiphosOracleSpec T) Bool
  | .pure b => .pure b
  | .roQuery i t k => .query i t fun r =>
      compileCcaLeakGame0 alg s pubKeys unpubSeed ivkC challenge actualLeak (k r)
  | .decQuery dq k =>
    if dq = challenge then
      compileCcaLeakGame0 alg s pubKeys unpubSeed ivkC challenge actualLeak
        (k (.botStage1, actualLeak dq))
    else
      decapU12Game1Comp alg s pubKeys unpubSeed ivkC dq >>= fun out =>
        compileCcaLeakGame0 alg s pubKeys unpubSeed ivkC challenge actualLeak
          (k (out, actualLeak dq))

/-- **Exact simulation identity for `compileCcaLeakGame0`.** Whenever `actualLeak dq = pubTrace dq`
for every query, the real leakage-augmented compiler equals `compileCcaGame1` composed with the
offline simulator `stripLeakAdv`. -/
theorem compileCcaLeakGame0_eq_strip {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (unpubSeed : T.Seed)
    (ivkC : T.ClassicalIvk) (challenge : DecapQuery T)
    (actualLeak pubTrace : DecapQuery T → Trace)
    (heq : ∀ dq, actualLeak dq = pubTrace dq) :
    ∀ A : CcaLeakAdv T Bool,
      compileCcaLeakGame0 alg s pubKeys unpubSeed ivkC challenge actualLeak A =
        compileCcaGame1 alg s pubKeys unpubSeed ivkC challenge (stripLeakAdv pubTrace A)
  | .pure _ => rfl
  | .roQuery i t k => by
    simp only [compileCcaLeakGame0, compileCcaGame1, stripLeakAdv]
    congr 1; funext r
    exact compileCcaLeakGame0_eq_strip alg s pubKeys unpubSeed ivkC challenge
      actualLeak pubTrace heq (k r)
  | .decQuery dq k => by
    simp only [compileCcaLeakGame0, compileCcaGame1, stripLeakAdv, heq dq]
    split_ifs
    · exact compileCcaLeakGame0_eq_strip alg s pubKeys unpubSeed ivkC challenge
        actualLeak pubTrace heq (k (.botStage1, pubTrace dq))
    · congr 1; funext out
      exact compileCcaLeakGame0_eq_strip alg s pubKeys unpubSeed ivkC challenge
        actualLeak pubTrace heq (k (out, pubTrace dq))

/-- Game 0 computation with `O_Dec^{U12+Leak}` returning the real Stage-1 leakage trace
`actualLeak s matSeed z unpubSeed dq`. -/
def toGame01LeakComp {T : XiphosTypes} {Sample CtU CtMask CtTag : Type} {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (s : T.SecretVec) (rho : Fin M → T.Seed) (matSeed z unpubSeed : T.Seed)
    (mStar : T.Msg) (b : Bool)
    (actualLeak : PublicView T M → T.SecretVec → T.Seed → T.Seed → T.Seed → DecapQuery T → Trace)
    (A : UnifiedCcaLeakAdversary T M) :
    MultiOracleComp (xiphosOracleSpec T) Bool :=
  let cfg := ucfg.cfg
  let inst : MLWRInstance T.Seed Sample M :=
    (rho, fun j => cfg.pke.keyCfg.roundProd (rho j) s)
  let pkStar := cfg.alg.derivePk s (rho cfg.challengeIdx)
  .query .H_pk pkStar fun pkhStar =>
  .query .H_FO (mStar, pkhStar) fun rStar =>
  let ctRaw := cfg.pke.encrypt (rho cfg.challengeIdx)
    (cfg.pke.keyCfg.roundProd (rho cfg.challengeIdx) s) rStar mStar
  let ctStar := cfg.encodeCt ctRaw
  .query .H_ct ctStar fun cthStar =>
  .query .H_ss (mStar, cthStar) fun ssStar =>
  .query .H_KDF (cfg.challengeEcdhSS, cfg.epkStar, ssStar) fun kStar =>
  let view := cfg.toPublicView inst ctRaw (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
  let pubKeys : Fin M → T.Div × T.Pk := fun j => (cfg.diversifiers j, view.pubKeys j)
  compileCcaLeakGame0 cfg.alg s pubKeys unpubSeed cfg.ivkC view.challenge
    (actualLeak view s matSeed z unpubSeed) (A.run view)

/-- **Leakage-augmented Unified Game 0 distribution** over `O_Dec^{U12+Leak}`. -/
noncomputable def unifiedGame0LeakDist {T : XiphosTypes} {Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (actualLeak : PublicView T M → T.SecretVec → T.Seed → T.Seed → T.Seed → DecapQuery T → Trace)
    (A : UnifiedCcaLeakAdversary T M) (b : Bool) : PMF Bool :=
  ucfg.cfg.pke.keyCfg.secretDist.bind fun s =>
    (uniform (Fin M → T.Seed)).bind fun rho =>
      (uniform T.Seed).bind fun unpubSeed =>
        (uniform T.Msg).bind fun mStar =>
          ((uniform T.Seed).bind fun matSeed =>
            (uniform T.Seed).bind fun z =>
              (toGame01LeakComp ucfg s rho matSeed z unpubSeed mStar b actualLeak A).runRandom
                (initLog01 ucfg.cfg.diversifiers rho matSeed z)).map Prod.fst

/-- **Zero-leakage ROM simulation identity.** If the leakage function satisfies `IsCT` (via
`actualLeak view s ms z us dq = pubTrace view dq`), then `unifiedGame0LeakDist` equals
`unifiedGame0Dist` on the offline simulator `stripUnifiedLeakAdv pubTrace A` identically. -/
theorem unifiedGame0LeakDist_eq_strip {T : XiphosTypes} {Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (actualLeak : PublicView T M → T.SecretVec → T.Seed → T.Seed → T.Seed → DecapQuery T → Trace)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (hct : ∀ view s ms z us dq, actualLeak view s ms z us dq = pubTrace view dq)
    (A : UnifiedCcaLeakAdversary T M) (b : Bool) :
    unifiedGame0LeakDist ucfg actualLeak A b =
      unifiedGame0Dist ucfg (stripUnifiedLeakAdv pubTrace A) b := by
  have hcomp : ∀ s rho ms z us mStar,
      toGame01LeakComp ucfg s rho ms z us mStar b actualLeak A =
        toGame01Comp ucfg s rho us mStar b (stripUnifiedLeakAdv pubTrace A) := by
    intro s rho ms z us mStar
    unfold toGame01LeakComp toGame01Comp stripUnifiedLeakAdv
    dsimp only
    congr 1; funext pkhStar; congr 1; funext rStar; congr 1; funext cthStar
    congr 1; funext ssStar; congr 1; funext kStar
    exact compileCcaLeakGame0_eq_strip _ _ _ _ _ _ _ _ (hct _ s ms z us) _
  unfold unifiedGame0LeakDist unifiedGame0Dist
  congr 1; funext s; congr 1; funext rho; congr 1; funext us; congr 1; funext mStar
  congr 1; congr 1; funext ms; congr 1; funext z
  rw [hcomp s rho ms z us mStar]

/-- **Classical-ROM Zero-Leakage Transfer Theorem (`leakage_augmented_rom_ind_cca2_prob_le`).**
Any leakage-augmented adaptive adversary `A` querying `O_Dec^{U12+Leak}` with a constant-time
Stage-1 leakage trace (`hct`, e.g. from `stage1_u12_isCT`) achieves **zero extra advantage** over
the standard `xiphos_unified_rom_ind_cca2_u12_prob_le` bound evaluated on `stripUnifiedLeakAdv`. -/
theorem leakage_augmented_rom_ind_cca2_prob_le {T : XiphosTypes} {Sample CtU CtMask CtTag : Type}
    [Fintype Sample] [Nonempty Sample] [Fintype CtU] [Nonempty CtU]
    [Fintype CtMask] [Nonempty CtMask] [Fintype CtTag] [Nonempty CtTag] {M : ℕ}
    (ucfg : UnifiedConfig T Sample CtU CtMask CtTag M)
    (hderivePkInj : ∀ s : T.SecretVec, Function.Injective (ucfg.cfg.alg.derivePk s))
    {δ_DFR γ ε_aead : ℝ≥0∞}
    (hDFR : ∀ (s : T.SecretVec) (rho : T.Seed) (m : T.Msg),
      (uniform T.FoRand).toOuterMeasure
        {r | ucfg.cfg.alg.pkeDecrypt s
          (ucfg.cfg.alg.pkeEncrypt r (ucfg.cfg.alg.derivePk s rho) m) ≠ m} ≤ δ_DFR)
    (hSpread : ∀ (pk : T.Pk) (m' : T.Msg) (ct : T.Ct),
      (uniform T.FoRand).toOuterMeasure {r | ucfg.cfg.alg.pkeEncrypt r pk m' = ct} ≤ γ)
    (hAead : ∀ (c : T.AeadCt),
      (uniform T.AeadKey).toOuterMeasure {k | (ucfg.cfg.alg.aeadDecrypt k c).isSome} ≤ ε_aead)
    (actualLeak : PublicView T M → T.SecretVec → T.Seed → T.Seed → T.Seed → DecapQuery T → Trace)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (hct : ∀ view s ms z us dq, actualLeak view s ms z us dq = pubTrace view dq)
    (A : UnifiedCcaLeakAdversary T M) :
    let A' := stripUnifiedLeakAdv pubTrace A
    let u12 : ℝ≥0∞ :=
      (A'.qRO .H_div : ℝ≥0∞) / Fintype.card T.Seed +
      (A'.qRO .H_FO : ℝ≥0∞) * δ_DFR +
      (A'.qD : ℝ≥0∞) * (ε_aead +
        ((A'.qRO .H_KDF + A'.qD : ℕ) : ℝ≥0∞) / Fintype.card T.SharedSecret +
        ((M + A'.qRO .H_pk : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
        (A'.qRO .H_FO : ℝ≥0∞) / Fintype.card T.PkHash + γ)
    pmfDist (unifiedGame0LeakDist ucfg actualLeak A false)
            (unifiedGame0LeakDist ucfg actualLeak A true) ≤
      7 * (mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A' false)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A' false)) +
          mlwrAdvantage ucfg.cfg.pke.keyCfg M
            (mKeyKeysDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A' true)) +
          mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
            (mKeyCtDistinguisher ucfg.cfg.pke (unifiedGuardOwCpaAdversary ucfg A' true))) +
      (mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') false) +
        mlwrAdvantage ucfg.cfg.pke.keyCfg M
          (game34KeysDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true) +
        mlwrAdvantage ucfg.cfg.pke.encMlwrConfig 1
          (game34CtDist ucfg.cfg (toGame2Adversary ucfg.cfg.alg A') true)) +
      aeadIndCpaAdvantage ucfg.cfg.aeadScheme
        (game4AeadAdversary ucfg.cfg (toGame2Adversary ucfg.cfg.alg A')) +
      (aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt0 (unifiedIntCtxtAdversary ucfg A') +
        aeadIntCtxtAdvantage ucfg.cfg.alg ucfg.cfg.pt1 (unifiedIntCtxtAdversary ucfg A')) +
      2 * (((A'.qRO .H_div + A'.qD + A'.qRO .H_fb : ℕ) : ℝ≥0∞) / Fintype.card T.Seed +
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
  rw [unifiedGame0LeakDist_eq_strip ucfg actualLeak pubTrace hct A false,
    unifiedGame0LeakDist_eq_strip ucfg actualLeak pubTrace hct A true]
  exact xiphos_unified_rom_ind_cca2_u12_prob_le ucfg hderivePkInj hDFR hSpread hAead
    (stripUnifiedLeakAdv pubTrace A)

/-- Direct specialization of `unifiedGame0LeakDist_eq_strip` to a proven constant-time
`stage1U12CT` implementation from `Xiphos.Leakage.Stage1CT`. -/
theorem stage1_u12_ct_satisfies_rom_leak_eq {P : XiphosPrimitives} {L : Xiphos.U12.NoteLayer P}
    {Epk : Type}
    (ops : Stage1CTOps P L Epk) (defaultSec : Stage1Sec P)
    (pub : Stage1Pub P L Epk) (sec : Stage1Sec P) :
    (stage1U12CT ops pub sec).2 = publicTrace (stage1U12CT ops) defaultSec pub :=
  stage1U12CT_trace_eq_publicTrace ops defaultSec pub sec

/-! ## Interactive QROM: leakage-augmented `O_Dec^{U12+Leak}` and zero-leakage transfer -/

/-- Enrich a plain `U12Outcome` transcript with deterministic public leakage traces `pubTrace q`
(no `[Fintype Trace]` required). -/
def enrichTranscript {Q Resp : Type} (pubTrace : Q → Trace) {r : ℕ}
    (τ : Transcript Q Resp r) : Transcript Q (Resp × Trace) r :=
  fun k => ((τ k).1, ((τ k).2, pubTrace (τ k).1))

/-- `enrichTranscript` commutes with `realizeTranscript`. -/
theorem enrichTranscript_realize {Q Resp : Type} (pubTrace : Q → Trace) {qD r : ℕ}
    (hr : r ≤ qD) (O_dec : Fin qD → Q → Resp) (qs : Fin r → Q) :
    enrichTranscript pubTrace (realizeTranscript hr O_dec qs) =
      realizeTranscript hr (fun k q => (O_dec k q, pubTrace q)) qs := by
  funext k; rfl

/-- Adaptive interactive quantum adversary querying all 7 quantum random oracles and receiving
`(U12Outcome T.Note, Trace)` from each of `qD` classical `O_Dec^{U12+Leak}` rounds. -/
structure InteractiveXiphosLeakQAdv (T : XiphosTypes)
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    (M m qD : ℕ) (W : Type) [Fintype W] [DecidableEq W] where
  /-- Fixed quantum oracle schedule for each of the `qD + 1` inter-query blocks. -/
  sched : Fin (qD + 1) → List XiphosOracleId
  /-- Normalized initial quantum state prepared from `PublicView T M`. -/
  initStateOf : PublicView T M → QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  /-- Normalization proof for `initStateOf`. -/
  initStateOf_norm : ∀ pv, ‖initStateOf pv‖ = 1
  /-- Adaptive block unitaries depending on the full leakage-augmented transcript. -/
  blockUnitariesOf : PublicView T M → (r : Fin (qD + 1)) →
    Transcript (DecapQuery T) (U12Outcome T.Note × Trace) r.val → Fin ((sched r).length + 1) →
      (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Unitarity proof for every block unitary. -/
  blockUnitariesOf_unitary : ∀ pv r τ k, IsUnitary (blockUnitariesOf pv r τ k)
  /-- Classical decryption query extractor for round `r`. -/
  queryExtractOf : PublicView T M → Fin qD →
    MultiReg (xiphosQDom T) (fun _ => m) W → DecapQuery T
  /-- Final measurement projector depending on the full leakage-augmented transcript. -/
  outProjOf : PublicView T M → Transcript (DecapQuery T) (U12Outcome T.Note × Trace) qD →
    (QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
      QState (MultiReg (xiphosQDom T) (fun _ => m) W))
  /-- Projector proof for `outProjOf`. -/
  outProjOf_isProj : ∀ pv τ, IsProj (outProjOf pv τ)

/-- Per-oracle quantum query budget of `InteractiveXiphosLeakQAdv`. -/
def InteractiveXiphosLeakQAdv.qRO {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosLeakQAdv T M m qD W) (i : XiphosOracleId) : ℕ :=
  totalQueryCount A.sched i

/-- Offline QROM simulator converting `InteractiveXiphosLeakQAdv` into a standard
`InteractiveXiphosQAdv` by attaching the public trace `pubTrace pv q` to each classical answer,
with **exact same** `sched`, `qRO`, and `qD`. -/
def stripLeakInteractiveQAdv {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (A : InteractiveXiphosLeakQAdv T M m qD W) :
    InteractiveXiphosQAdv T M m qD W where
  sched := A.sched
  initStateOf := A.initStateOf
  initStateOf_norm := A.initStateOf_norm
  blockUnitariesOf pv r τ k := A.blockUnitariesOf pv r (enrichTranscript (pubTrace pv) τ) k
  blockUnitariesOf_unitary pv r τ k :=
    A.blockUnitariesOf_unitary pv r (enrichTranscript (pubTrace pv) τ) k
  queryExtractOf := A.queryExtractOf
  outProjOf pv τ := A.outProjOf pv (enrichTranscript (pubTrace pv) τ)
  outProjOf_isProj pv τ := A.outProjOf_isProj pv (enrichTranscript (pubTrace pv) τ)

/-- Branch state of `InteractiveXiphosLeakQAdv` against a leakage-augmented classical oracle
`O_leak` (avoiding any `[Fintype Trace]` requirement). -/
def branchStateAuxLeak {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_leak : Fin qD → DecapQuery T → U12Outcome T.Note × Trace) :
    (r : ℕ) → (hr : r ≤ qD) → (Fin r → DecapQuery T) →
      QState (MultiReg (xiphosQDom T) (fun _ => m) W)
  | 0, _, _ =>
      runBlockOp H (A.sched ⟨0, Nat.zero_lt_succ qD⟩)
        (A.blockUnitariesOf pv ⟨0, Nat.zero_lt_succ qD⟩ Fin.elim0) (A.initStateOf pv)
  | r + 1, hr, qs =>
      runBlockOp H (A.sched ⟨r + 1, Nat.lt_succ_of_le hr⟩)
        (A.blockUnitariesOf pv ⟨r + 1, Nat.lt_succ_of_le hr⟩ (realizeTranscript hr O_leak qs))
        (coordProj {s | A.queryExtractOf pv ⟨r, hr⟩ s = qs (Fin.last r)}
          (branchStateAuxLeak A pv H O_leak r (Nat.le_of_succ_le hr) (fun k => qs k.castSucc)))

/-- Total acceptance probability of `InteractiveXiphosLeakQAdv` against quantum tables `H` and
leakage-augmented classical decryption oracle `O_leak`. -/
noncomputable def interactiveProbLeak {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_leak : Fin qD → DecapQuery T → U12Outcome T.Note × Trace) : ℝ :=
  ∑ qs : Fin qD → DecapQuery T,
    measProb (A.outProjOf pv (realizeTranscript (le_refl qD) O_leak qs))
      (branchStateAuxLeak A pv H O_leak qD (le_refl qD) qs)

/-- `branchStateAuxLeak` against `(O_dec, pubTrace)` equals `branchStateAux` of the offline
simulator `stripLeakInteractiveQAdv`. -/
theorem branchStateAuxLeak_eq_strip {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → DecapQuery T),
      branchStateAuxLeak A pv H (fun k q => (O_dec k q, pubTrace pv q)) r hr qs =
        branchStateAux ((stripLeakInteractiveQAdv pubTrace A).toInteractiveQAlg pv) H O_dec r hr qs
  | 0, _, _ => by
    simp only [branchStateAuxLeak, branchStateAux, InteractiveXiphosQAdv.toInteractiveQAlg,
      stripLeakInteractiveQAdv]
    have h0 : enrichTranscript (pubTrace pv) (Fin.elim0 : Transcript (DecapQuery T) (U12Outcome T.Note) 0) =
        Fin.elim0 := funext fun k => Fin.elim0 k
    rw [h0]
  | r + 1, hr, qs => by
    simp only [branchStateAuxLeak, branchStateAux, InteractiveXiphosQAdv.toInteractiveQAlg,
      stripLeakInteractiveQAdv]
    rw [branchStateAuxLeak_eq_strip A pv pubTrace H O_dec r (Nat.le_of_succ_le hr),
      enrichTranscript_realize]
    rfl

/-- **Exact QROM simulation identity.** `interactiveProbLeak` against a public-trace oracle
equals `interactiveProb` of the offline simulator `stripLeakInteractiveQAdv`. -/
theorem interactiveProbLeak_eq_strip {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : InteractiveXiphosLeakQAdv T M m qD W) (pv : PublicView T M)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (H : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note) :
    interactiveProbLeak A pv H (fun k q => (O_dec k q, pubTrace pv q)) =
      interactiveProb ((stripLeakInteractiveQAdv pubTrace A).toInteractiveQAlg pv) H O_dec := by
  unfold interactiveProbLeak interactiveProb runInteractiveQAlg
  refine Finset.sum_congr rfl fun qs _ => ?_
  rw [branchStateAuxLeak_eq_strip A pv pubTrace H O_dec qD (le_refl qD) qs]
  simp only [InteractiveXiphosQAdv.toInteractiveQAlg, stripLeakInteractiveQAdv,
    enrichTranscript_realize]

/-- **Leakage-augmented Uniform-`(H_ct, H_pk, H_FO)` Interactive QROM Game 0 probability.** -/
noncomputable def probGame0Avg3Leak {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (actualLeak : PublicView T M → T.AeadKey → T.SharedSecret → T.Seed → T.Seed →
      DecapQuery T → Trace)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey
  letI : Fintype T.SharedSecret := T.fintypeSharedSecret
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.Msg := T.fintypeMsg
  letI : Fintype T.PkHash := T.fintypePkHash
  avgCompDom3 fun H3 =>
    ∑ s, (E.gameRealSampleDist s).toReal *
      ((∑ ss : T.SharedSecret, (∑ z : T.Seed, (∑ ms : T.Seed,
        let pv := E.viewOf s.1 s.2.1 (E.alg.aeadEncrypt s.2.2 (if b then E.pt1 else E.pt0))
        interactiveProbLeak A pv (spliceTables3 (E.game0Tables s.2.2 ss ms z) H3)
          (fun _ q => (E.realDecapOracle s.2.2 ss pv q, actualLeak pv s.2.2 ss ms z q))) /
        (Fintype.card T.Seed : ℝ)) / (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.SharedSecret : ℝ))

/-- Exact equality between `probGame0Avg3Leak` and `E.probGame0Avg3` on the offline simulator
whenever `actualLeak` is constant-time (`actualLeak pv kStar ss ms z q = pubTrace pv q`). -/
theorem probGame0Avg3Leak_eq_strip {T : XiphosTypes}
    {Secret EncSecret Matrix Sample CtU CtMask : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (E : InteractiveXiphosEnv T Secret EncSecret Matrix Sample CtU CtMask M m)
    (actualLeak : PublicView T M → T.AeadKey → T.SharedSecret → T.Seed → T.Seed →
      DecapQuery T → Trace)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (hct : ∀ pv kStar ss ms z q, actualLeak pv kStar ss ms z q = pubTrace pv q)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (b : Bool) :
    probGame0Avg3Leak E actualLeak A b =
      E.probGame0Avg3 (stripLeakInteractiveQAdv pubTrace A) b := by
  unfold probGame0Avg3Leak InteractiveXiphosEnv.probGame0Avg3
  simp_rw [hct, interactiveProbLeak_eq_strip]

/-- **Leakage-augmented Honest Live Interactive QROM Game 0 probability** over
`HonestQromConfig`, mirroring `probHonestGame0` with `O_Dec^{U12+Leak}`. -/
noncomputable def probHonestGame0Leak {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (actualLeak : PublicView T M → HonestSample T m → T.Seed → T.Seed → DecapQuery T → Trace)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.CtHash := T.fintypeCtHash
  honestSampleAvg cfg fun smp =>
    let pv := honestView cfg smp b
    (∑ fbBits : T.CtHash → BitVec m,
      (∑ z : T.Seed,
        (∑ ms : T.Seed,
          avgCtPkFo fun hCt hPk hFO =>
            interactiveProbLeak A pv
              (smp.honestGame0Tables cfg ms z fbBits hCt hPk hFO)
              (fun _ q => (honestRealDecapOracle cfg smp b ms z fbBits hCt hPk hFO q,
                actualLeak pv smp ms z q))) /
        (Fintype.card T.Seed : ℝ)) /
      (Fintype.card T.Seed : ℝ)) /
    (Fintype.card (T.CtHash → BitVec m) : ℝ)

/-- Exact equality between `probHonestGame0Leak` and `probHonestGame0` on the offline simulator
whenever `actualLeak` is constant-time (`actualLeak pv smp ms z q = pubTrace pv q`). -/
theorem probHonestGame0Leak_eq_strip {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note]
    {M m qD : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (cfg : HonestQromConfig T M m)
    (actualLeak : PublicView T M → HonestSample T m → T.Seed → T.Seed → DecapQuery T → Trace)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (hct : ∀ pv smp ms z q, actualLeak pv smp ms z q = pubTrace pv q)
    (A : InteractiveXiphosLeakQAdv T M m qD W) (b : Bool) :
    probHonestGame0Leak cfg actualLeak A b =
      probHonestGame0 cfg (stripLeakInteractiveQAdv pubTrace A) b := by
  unfold probHonestGame0Leak probHonestGame0
  simp_rw [hct, interactiveProbLeak_eq_strip]

/-- **Interactive-QROM Zero-Leakage Transfer Theorem (`leakage_augmented_qrom_ind_cca2_prob_le`).**
Any leakage-augmented adaptive quantum adversary `A` receiving constant-time Stage-1 traces
(`hct`, e.g. from `stage1_u12_isCT`) gains **zero extra advantage** over the zero-residual
`honest_live_qrom_ind_cca2_u12_prob_le` bound evaluated on `stripLeakInteractiveQAdv`. Contains
**zero** `CompressedClosureFoResidual` and **zero** `LiveClosureFoResidual` parameters. -/
theorem leakage_augmented_qrom_ind_cca2_prob_le
    {T : XiphosTypes} {M m qD γ : ℕ}
    {W X_ext Z_ext α_ext PubData SecData State_ffp Z_int : Type}
    {Secret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
    [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
    [Fintype X_ext] [DecidableEq X_ext] [Fintype Z_ext]
    [Fintype α_ext] [DecidableEq α_ext]
    [Fintype PubData] [Fintype SecData] [Fintype State_ffp] [Fintype Z_int]
    [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
    [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
    [Fintype CtTag] [Nonempty CtTag]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (Matrix := Matrix) (Sample := Sample)
      (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (actualLeak : PublicView T M → HonestSample T m → T.Seed → T.Seed → DecapQuery T → Trace)
    (pubTrace : PublicView T M → DecapQuery T → Trace)
    (hct : ∀ pv smp ms z q, actualLeak pv smp ms z q = pubTrace pv q)
    (A : InteractiveXiphosLeakQAdv T M m qD W)
    (msgEnum : List T.Msg)
    (hqOwPos : 0 < (stripLeakInteractiveQAdv pubTrace A).qRO .H_FO +
      (stripLeakInteractiveQAdv pubTrace A).qRO .H_ss)
    (W12 : ∀ b : Bool, LiveHop12Witness (X_ext := X_ext) (Z_ext := Z_ext) (α_ext := α_ext)
      (PubData := PubData) (SecData := SecData) (State_ffp := State_ffp) (Z_int := Z_int)
      (γ := γ) cfg (stripLeakInteractiveQAdv pubTrace A) msgEnum b)
    (hOwStep : ∀ b : Bool,
      let A' := stripLeakInteractiveQAdv pubTrace A
      letI : Fintype T.Msg := T.fintypeMsg
      letI : Nonempty T.Msg := T.nonemptyMsg
      letI : Fintype T.PkHash := T.fintypePkHash
      letI : Nonempty T.PkHash := T.nonemptyPkHash
      letI : Fintype T.CtHash := T.fintypeCtHash
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      letI : DecidableEq T.Msg := T.decEqMsg
      let hne : (XiphosOracleId.H_FO : XiphosOracleId) ≠ XiphosOracleId.H_ss := by decide
      let x₁₀ : T.Msg × T.PkHash := (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)
      let μ := (mlwrRealDist br.pke.keyCfg M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
          br.pke.encSecretDist.bind fun rStar =>
            (uniform (BitVec m)).bind fun kStarBits =>
              (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
                (uniform (T.Ct → BitVec m)).bind fun hCt =>
                  (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
                    (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
                      (uniform (T.Pk → BitVec m)).bind fun hPk =>
                        (uniform (T.Msg × T.PkHash → BitVec m)).bind fun hFO =>
                          (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
                            (inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf)
      |probHonestGame2 cfg A' msgEnum b - probHonestGame25 cfg A' msgEnum b| ≤
        ∑ x, (μ x).toReal *
          let ⟨inst, mStar, rStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hFO, hKdf⟩ := x
          let pk := fun j => br.encodePk (inst.1 j) (inst.2 j)
          let ctStar := br.encodeCt (br.pke.encrypt (inst.1 cfg.challengeIdx) (inst.2 cfg.challengeIdx) rStar mStar)
          let kStar := cfg.codec.toAeadKeyEquiv kStarBits
          let pv : PublicView T M :=
            ⟨cfg.diversifiers, pk, cfg.ivkC, ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩⟩
          let tbl := mkLiveTables hDiv hCt hSs hFb hPk hFO hKdf
          let Hrest2 := dropOracle2 tbl .H_FO .H_ss
          let Odec : Fin qD → DecapQuery T → U12Outcome T.Note :=
            fun _ => liveSimOracleFull cfg pk ctStar hDiv hCt hSs hFb hPk hFO hKdf msgEnum
          let B := projectToTwoOracles (A'.toInteractiveQAlg pv) hne rfl rfl x₁₀ Hrest2 Odec
          let S : Set ((T.Msg × T.PkHash) ⊕ (T.Msg × T.CtHash)) := {q | Sum.elim Prod.fst Prod.fst q = mStar}
          2 * Real.sqrt (((A'.qRO .H_FO + A'.qRO .H_ss : ℕ) : ℝ) *
            sumFindProbBitVec B (Sum.elim hFO hSs) S))
    (kdf23Alg : Bool → @QAlg (T.ClassicalSS × T.Epk × T.SharedSecret) (BitVec m) Z_int
      (@instFintypeProd T.ClassicalSS (T.Epk × T.SharedSecret) _
        (@instFintypeProd T.Epk T.SharedSecret _ T.fintypeSharedSecret)) _ _
      ((stripLeakInteractiveQAdv pubTrace A).qRO .H_KDF))
    (kdf23G : Bool → T.SharedSecret → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (kdf23H : Bool → T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)
    (kdf23Agree : ∀ b ss t, t.2.2 ≠ ss → kdf23G b ss t = kdf23H b t)
    (kdf23Proj : Bool → QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_int) →ₗ[ℂ]
      QState ((T.ClassicalSS × T.Epk × T.SharedSecret) × BitVec m × Z_int))
    (kdf23Proj_isProj : ∀ b,
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      IsProj (kdf23Proj b))
    (hKdf23Start : ∀ b,
      let A' := stripLeakInteractiveQAdv pubTrace A
      letI : Fintype T.SharedSecret := T.fintypeSharedSecret
      probHonestGame25 cfg A' msgEnum b =
        (∑ ss : T.SharedSecret, measProb (kdf23Proj b) (runQAlgBitVec (kdf23Alg b) (kdf23G b ss))) /
          (Fintype.card T.SharedSecret : ℝ))
    (hKdf23End : ∀ b,
      probHonestGame3 cfg (stripLeakInteractiveQAdv pubTrace A) msgEnum b =
        measProb (kdf23Proj b) (runQAlgBitVec (kdf23Alg b) (kdf23H b)))
    (hGame3Match : ∀ b,
      probHonestGame3 cfg (stripLeakInteractiveQAdv pubTrace A) msgEnum b =
        probHonestGame3Mlwr cfg br.pke br.encodePk br.encodeCt
          (stripLeakInteractiveQAdv pubTrace A) msgEnum b) :
    let A' := stripLeakInteractiveQAdv pubTrace A
    letI : Fintype T.AeadKey := T.fintypeAeadKey
    letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Nonempty T.Msg := T.nonemptyMsg
    letI : DecidableEq T.Msg := T.decEqMsg
    let perBit (b : Bool) : ℝ :=
      2 * ((A'.qRO .H_div : ℝ) + (A'.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      (((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) +
        unpubDivError M (A'.qRO .H_div) (A'.qRO .H_pk) qD (2 ^ m) (2 ^ m) γ +
        ((aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (W12 b).intCtxtAdv).toReal +
          (qD : ℝ) * (W12 b).εFresh +
          2 * (A'.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
        gammaSpreadError qD (A'.qRO .H_FO) γ +
        (2 * ((qD : ℝ) + 1) * mFfpNgBitGuessAdv (W12 b).ffpGame (W12 b).ffpAdv +
          ((qD : ℝ) + 1) * ((W12 b).ffpTailT +
            min 1 (8 * (A'.qRO .H_FO : ℝ) ^ 2 * (W12 b).ffpTailG (W12 b).ffpTailT)))) +
      (2 * ((A'.qRO .H_FO + A'.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt (((mKeyOwCpaGame br.pke
          (liveOwCpaAdversary cfg br.encodePk br.encodeCt A' msgEnum b hqOwPos)) true).toReal) +
        2 * (A'.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
      ((mlwrAdvantage br.pke.keyCfg M
          (liveGame34KeysDist cfg br.pke br.encodePk br.encodeCt A' msgEnum b)).toReal +
        (mlwrAdvantage br.pke.encMlwrConfig 1
          (liveGame34CtDist cfg br.pke br.encodePk br.encodeCt A' msgEnum b)).toReal)
    |probHonestGame0Leak cfg actualLeak A false - probHonestGame0Leak cfg actualLeak A true| ≤
      perBit false + perBit true +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (liveAeadIndCpaAdv cfg br.encodePk br.encodeCt A' msgEnum)).toReal := by
  rw [probHonestGame0Leak_eq_strip cfg actualLeak pubTrace hct A false,
    probHonestGame0Leak_eq_strip cfg actualLeak pubTrace hct A true]
  exact honest_live_qrom_ind_cca2_u12_prob_le cfg br (stripLeakInteractiveQAdv pubTrace A)
    msgEnum hqOwPos W12 hOwStep kdf23Alg kdf23G kdf23H kdf23Agree kdf23Proj kdf23Proj_isProj
    hKdf23Start hKdf23End hGame3Match

/-! ## Converse attack theorem: branching AEAD recovers a pre-FO PC oracle -/

/-- Stage-1 Xiphos + Berik U-12 execution using **branching** AEAD decryption
(`symDecryptBranching`, modeling Rust `chacha20poly1305` skipping ChaCha20 on invalid Poly1305 tag)
instead of `symDecryptSelect`. Returns both the `Stage1Outcome` and its leakage trace. -/
def stage1U12BranchingCT {P : XiphosPrimitives} {SymKey EncCt Plaintext Tag Note : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : P.K → SymKey) (extractDiv : Plaintext → P.D) (_checkNote : Plaintext → Option Note)
    (sk : P.Sk) (ct : P.Ct) (cEnc : EncCt) : CTComp (Xiphos.U12.Stage1Outcome Plaintext) :=
  let exp := XiphosExpandSecretKey P sk
  let m := P.pkeDecrypt exp.s ct
  let cth := P.H_ct ct
  let k := P.H_ss m cth
  let symKey := kdf k
  CTComp.bind (symDecryptBranching B symKey cEnc) fun innerOpt =>
    match innerOpt with
    | none => CTComp.pure .botStage1
    | some pt =>
      let derived := XiphosDerivePublicKey P exp.s exp.matSeed (extractDiv pt)
      let cprime := P.pkeEncrypt (P.H_fo m derived.pkh).pkeRand derived.pk m
      CTComp.bind (@ctEq P.Ct P.decEqCt ct cprime) fun ok =>
        ctSelect ok (.okStage1 pt) .botStage1

/-- **Converse Attack Theorem (`branching_closure_recovers_pc_oracle`).** When Stage 1 uses
branching AEAD decryption (`symDecryptBranching`), observing the 1-bit leakage predicate
`traceTookValidTagBranch` directly decides
`aeadTagValid (kdf (H_ss (PkeDecrypt s ct) (H_ct ct))) encCt` — a plaintext-checking (PC) oracle
on `m = PkeDecrypt(s, ct)` available **even when Stage 1 outputs `.botStage1`** (before FO
re-encryption). -/
theorem branching_closure_recovers_pc_oracle
    {P : XiphosPrimitives} {SymKey EncCt Plaintext Tag Note : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : P.K → SymKey) (extractDiv : Plaintext → P.D) (_checkNote : Plaintext → Option Note)
    (sk : P.Sk) (ct : P.Ct) (cEnc : EncCt) :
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
  have htrace : res.2 =
      (symDecryptBranching B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cEnc).2 := by
    dsimp only [res, stage1U12BranchingCT]
    rw [CTComp.bind_snd]
    cases h : (symDecryptBranching B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cEnc).1 with
    | none => simp
    | some pt => simp [ctEq, ctSelect]
  constructor
  · rw [htrace]; exact branching_trace_has_branch_true_iff B _ cEnc
  · intro hvalid hfoNe
    refine ⟨?_, (by rw [htrace]; exact (branching_trace_has_branch_true_iff B _ cEnc).mpr hvalid)⟩
    have haead : (symDecryptBranching B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cEnc).1 =
        some (B.chacha20Decrypt
          (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cEnc) := by
      rw [← sym_decrypt_select_val_eq_branching, symDecryptSelect_fst]
      simp [aeadDecryptOf, hvalid]
    have hne : ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct)
        (XiphosSkToPk P sk (extractDiv (B.chacha20Decrypt
          (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cEnc)))).ct :=
      hfoNe (B.chacha20Decrypt
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cEnc)
        (by simp [aeadDecryptOf, hvalid])
    dsimp only [res, stage1U12BranchingCT]
    rw [CTComp.bind_fst, haead]
    simp only [CTComp.bind_fst, ctEq_fst, ctSelect_fst]
    exact ite_eq_right (by
      intro hc
      exact hne (@of_decide_eq_true _ (P.decEqCt _ _) hc))

/-- **Branching leakage breaks non-interference even when FO rejects every query.** Contrasts an
FO-invalid ciphertext with valid AEAD tag (`res.1 = .botStage1`, `branch true`) against one with
invalid AEAD tag (`res.1 = .botStage1`, `branch false`). -/
theorem branching_closure_distinguishes_behind_botStage1
    {P : XiphosPrimitives} {SymKey EncCt Plaintext Tag Note : Type}
    (B : AeadCTBundle SymKey EncCt Plaintext Tag)
    (kdf : P.K → SymKey) (extractDiv : Plaintext → P.D) (_checkNote : Plaintext → Option Note)
    (sk : P.Sk) (ct : P.Ct) (cGood cBad : EncCt)
    (hGood : aeadTagValid B
      (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cGood = true)
    (hBad : aeadTagValid B
      (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cBad = false)
    (hFoNe : ∀ pt,
      aeadDecryptOf B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cGood =
        some pt →
      ct ≠ (XiphosEncap P (XiphosPkeDecrypt P sk ct) (XiphosSkToPk P sk (extractDiv pt))).ct) :
    let rGood := stage1U12BranchingCT B kdf extractDiv _checkNote sk ct cGood
    let rBad := stage1U12BranchingCT B kdf extractDiv _checkNote sk ct cBad
    rGood.1 = .botStage1 ∧ rBad.1 = .botStage1 ∧
      traceTookValidTagBranch rGood.2 = true ∧ traceTookValidTagBranch rBad.2 = false := by
  intro rGood rBad
  have h1 := branching_closure_recovers_pc_oracle B kdf extractDiv _checkNote sk ct cGood
  have h2 := branching_closure_recovers_pc_oracle B kdf extractDiv _checkNote sk ct cBad
  have hgoodRes := h1.2 hGood hFoNe
  have hbadVal : rBad.1 = .botStage1 := by
    have haead : (symDecryptBranching B
        (kdf (P.H_ss (P.pkeDecrypt (XiphosExpandSecretKey P sk).s ct) (P.H_ct ct))) cBad).1 =
        none := by
      rw [← sym_decrypt_select_val_eq_branching, symDecryptSelect_fst]
      simp [aeadDecryptOf, hBad]
    dsimp only [rBad, stage1U12BranchingCT]
    rw [CTComp.bind_fst, haead]
    rfl
  have hbadTrace : traceTookValidTagBranch rBad.2 = false := by
    cases h : traceTookValidTagBranch rBad.2 with
    | false => rfl
    | true => exact absurd (h2.1.mp h) (by simp [hBad])
  exact ⟨hgoodRes.1, hbadVal, hgoodRes.2, hbadTrace⟩

end Xiphos.Leakage
