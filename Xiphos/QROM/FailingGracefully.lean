module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Xiphos.QROM.Hilbert
public import Xiphos.QROM.Oracle
public import Xiphos.QROM.O2H
public import Xiphos.QROM.CompressedOracle
public import Xiphos.Security.Model

@[expose] public section

/-!
# HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption Simulation in the QROM

Non-generic decryption-failure framework of HHM22 (ePrint 2022/365) combined with straight-line
compressed-oracle online extraction (DFMS22, ePrint 2021/280) for Xiphos's explicit-reject
Closure-FO transform with Berik U-12 deferred note checks.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security

/-! ## HHM22 / DFMS22 `γ`-spread and Zhandry collision error formulas -/

/-- Exact HHM22 / DFMS22 `γ`-spread error term:
`24 * qD * (qG + 2 * qD) * 2 ^ (-γ / 2) + 4 * qD * 2 ^ (-γ)`. -/
noncomputable def gammaSpreadError (qD qG γ : ℕ) : ℝ :=
  24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ +
    4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹

/-- `Real.sqrt ((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k`. -/
theorem sqrt_two_pow_two_mul (k : ℕ) : Real.sqrt ((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k := by
  rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm],
    Real.sqrt_sq (by positivity)]

/-- `gammaSpreadError` evaluated at even spread parameter `γ = 2 * k`. -/
theorem gammaSpreadError_even (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  unfold gammaSpreadError; rw [sqrt_two_pow_two_mul]

/-- `gammaSpreadError` is monotone in both query budgets `qD` and `qG`. -/
theorem gammaSpreadError_mono_queries {qD₁ qD₂ qG₁ qG₂ γ : ℕ}
    (hD : qD₁ ≤ qD₂) (hG : qG₁ ≤ qG₂) :
    gammaSpreadError qD₁ qG₁ γ ≤ gammaSpreadError qD₂ qG₂ γ := by
  unfold gammaSpreadError
  have : (qD₁ : ℝ) ≤ qD₂ := Nat.cast_le.mpr hD
  have : (qG₁ : ℝ) ≤ qG₂ := Nat.cast_le.mpr hG; gcongr

/-- Zhandry's quantum collision bound `8 * q ^ 3 / 2 ^ m`. -/
noncomputable def qromCollBound (q m : ℕ) : ℝ := 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ)

/-- `qromCollBound` is monotone in `q`. -/
theorem qromCollBound_mono {q₁ q₂ m : ℕ} (hq : q₁ ≤ q₂) :
    qromCollBound q₁ m ≤ qromCollBound q₂ m := by
  unfold qromCollBound; have : (q₁ : ℝ) ≤ q₂ := Nat.cast_le.mpr hq; gcongr

/-- Combined HHM22 + DFMS22 Closure-FO decryption-simulation error bound. -/
noncomputable def closureFoSimBound (qD qFO qCt qPk m γ : ℕ)
    (advFfpNg ε_ik aeadForge : ℝ) : ℝ :=
  2 * ((qD : ℝ) + 1) * advFfpNg + ε_ik + gammaSpreadError qD qFO γ +
    qromCollBound qCt m + qromCollBound qPk m + aeadForge

/-! ## Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`) -/

section MFFPNG

variable {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]
  (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand) (s : T.SecretVec)
  (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)

/-- `(j, msg)` triggers a PKE decryption failure under `s`, `pubKeys`, `pubPkh`, and `hFO`. -/
def IsFailingPlaintext (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) : Prop :=
  alg.pkeDecrypt s (alg.pkeEncrypt (hFO (msg, pubPkh j)) (pubKeys j).2 msg) ≠ msg

/-- Decidability of `IsFailingPlaintext` from `DecidableEq T.Msg`. -/
instance instDecidableIsFailingPlaintext (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) :
    Decidable (IsFailingPlaintext alg s pubKeys pubPkh hFO j msg) := by
  letI := T.decEqMsg; exact inferInstanceAs (Decidable (_ ≠ _))

/-- Non-fabricable `M-FFP-NG` witness: `(idx, msg)` failing PKE decryption under `s` and `hFO`. -/
structure MFfpNgWitness (hFO : T.Msg × T.PkHash → T.FoRand) where
  /-- Index of the diversified public key witnessing the failure. -/
  idx : Fin M
  /-- Message whose FO re-encryption fails decryption under `s`. -/
  msg : T.Msg
  /-- Failure certificate under `s` and `hFO`. -/
  fails : IsFailingPlaintext alg s pubKeys pubPkh hFO idx msg

/-- Non-fabricability: a perfectly correct PKE on secret `s` admits no `MFfpNgWitness`. -/
theorem MFfpNgWitness.isEmpty_of_perfect_correctness (hFO : T.Msg × T.PkHash → T.FoRand)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    IsEmpty (MFfpNgWitness alg s pubKeys pubPkh hFO) := ⟨fun w => w.fails (hcorr _ _ _)⟩

/-- Orthogonal projector onto workspace states outputting a failing pair `(j, msg)`. -/
def ffpOutputProj (hFO : T.Msg × T.PkHash → BitVec m) (extractOutput : Z → Fin M × T.Msg) :
    QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z) :=
  letI := T.decEqMsg
  coordProj {t | IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
    (extractOutput t.2.2).1 (extractOutput t.2.2).2}

/-- `ffpOutputProj` is an orthogonal projector. -/
theorem ffpOutputProj_isProj (hFO : T.Msg × T.PkHash → BitVec m)
    (extractOutput : Z → Fin M × T.Msg) :
    IsProj (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO extractOutput) := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; exact coordProj_isProj _

/-- A `q`-query quantum `M-FFP-NG` adversary holding all `M` keys and classical `ivk_c`. -/
structure MFfpNgAdversary (T : XiphosTypes) (M m : ℕ) (Z : Type*) [Fintype Z] (q : ℕ) where
  /-- Quantum algorithm instantiated on `pubKeys` and classical `ivk_c`. -/
  algOf : (Fin M → T.Div × T.Pk) → T.ClassicalIvk →
    @QAlg (T.Msg × T.PkHash) (BitVec m) Z
      (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash) (instFintypeBitVec m) _ q
  /-- Classical readout extracting `(j, msg)` from the workspace register. -/
  extractOutput : Z → Fin M × T.Msg

/-- Winning probability of `A` averaged uniformly over `hFO : T.Msg × T.PkHash → BitVec m`. -/
noncomputable def mFfpNgAdvantage (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q) : ℝ :=
  letI := T.fintypeMsg; letI := T.fintypePkHash; letI := T.decEqMsg; letI := T.decEqPkHash
  (∑ hFO : T.Msg × T.PkHash → BitVec m,
    measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
      (runQAlgBitVec (A.algOf pubKeys ivkC) hFO)) /
    (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)

/-- Perfect correctness on secret `s` forces `mFfpNgAdvantage = 0` for every adversary. -/
theorem mFfpNgAdvantage_eq_zero_of_correct (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 0 := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; let _ := T.decEqMsg; let _ := T.decEqPkHash
  unfold mFfpNgAdvantage
  have hzero : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 0 := fun hFO => by
    unfold measProb
    have hp : ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 0 := by
      ext t
      have hnf : ¬ IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 := fun h => h (hcorr _ _ _)
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 then _ else 0) = 0
      simp [hnf]
    simp [hp]
  simp [hzero]

/-- Non-vacuity: an always-failing pair `(j₀, m₀)` yields a `0`-query adversary with advantage `1`. -/
theorem mFfpNgAdvantage_eq_one_of_always_failing (ivkC : T.ClassicalIvk) (j₀ : Fin M) (m₀ : T.Msg)
    (hfail : ∀ r : T.FoRand, alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j₀).2 m₀) ≠ m₀) :
    ∃ A : MFfpNgAdversary T M m Unit 0,
      mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 1 := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; let _ := T.decEqMsg; let _ := T.decEqPkHash
  let A : MFfpNgAdversary T M m Unit 0 :=
    { algOf := fun _ _ => QAlg.trivial (m₀, pubPkh j₀) (0 : BitVec m) () 0
      extractOutput := fun _ => (j₀, m₀) }
  refine ⟨A, ?_⟩; unfold mFfpNgAdvantage
  have hone : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 1 := fun hFO => by
    unfold measProb
    have hfix : ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) =
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO := by
      ext t
      have hf : IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ := hfail _
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ then
        _ else 0) = _
      simp [hf]
    rw [hfix, norm_runQAlgBitVec, one_pow]
  simp [hone, Finset.sum_const]

end MFFPNG

/-! ## Compressed-DB FO encryption relation and DFMS22 straight-line extraction -/

section FoExtract

variable {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
  (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)

/-- `H_FO` entry `(msg, pkh) ↦ r` re-encrypting under some published key to `ct`. -/
def foEncRel : (T.Msg × T.PkHash) → BitVec m → Prop :=
  fun x r => ∃ j : Fin M, x.2 = pubPkh j ∧ alg.pkeEncrypt (toFoRand r) (pubKeys j).2 x.1 = ct

/-- Decidability of `foEncRel` from `DecidableEq T.PkHash` and `DecidableEq T.Ct`. -/
instance instDecidableRelFoEncRel : DecidableRel (foEncRel alg toFoRand pubKeys pubPkh ct) :=
  fun _ _ => by letI := T.decEqPkHash; letI := T.decEqCt; exact Fintype.decidableExistsFintype

/-- Under injective `pubPkh` and `Γ`-bounded encryption fibers, `foEncRel` fibers have card `≤ Γ`. -/
theorem foEncRel_fiber_card_le (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (x : T.Msg × T.PkHash) :
    (Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x)).card ≤ Γ := by
  by_cases hex : ∃ j : Fin M, x.2 = pubPkh j
  · rcases hex with ⟨j, hj⟩
    refine (Finset.card_le_card fun r hr => ?_).trans (hspread (pubKeys j).2 x.1 ct)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, foEncRel] at hr ⊢
    rcases hr with ⟨j', hj', hct⟩; rwa [hinjPkh (hj'.symm.trans hj)] at hct
  · have : Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, foEncRel]; exact fun ⟨j, hj, _⟩ => hex ⟨j, hj⟩
    rw [this, Finset.card_empty]; exact Nat.zero_le Γ

/-- **DFMS22 single-step straight-line extraction disturbance on `H_FO`.** -/
theorem qrom_fo_extract_disturbance_error_bound {q₂ γ : ℕ} {Z : Type*} [Fintype Z]
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (hγ : (Γ : ℝ) / (2 ^ m : ℝ) ≤ ((2 : ℝ) ^ γ)⁻¹)
    (step : Fin (q₂ + 1) →
      (QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
        QState ((T.Msg × T.PkHash) × BitVec m × Z)))
    (hstep : ∀ k : Fin (q₂ + 1), IsUnitary (step k))
    {P : QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z)} (hP : IsProj P)
    {ψ : QState ((T.Msg × T.PkHash) × BitVec m × Z × DB (T.Msg × T.PkHash) m)} (hψ : ‖ψ‖ ≤ 1) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.Msg := T.decEqMsg
    letI : DecidableEq T.PkHash := T.decEqPkHash
    let R := foEncRel alg toFoRand pubKeys pubPkh ct
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj R ψ)))| ≤
      8 * (q₂ : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  let _ := T.fintypeMsg; let _ := T.fintypePkHash; let _ := T.decEqMsg; let _ := T.decEqPkHash
  have hbase := online_extract_error_bound step hstep (foEncRel alg toFoRand pubKeys pubPkh ct) Γ
    (foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread) hP hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ :=
    (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_inv _)
  exact hbase.trans (by gcongr)

end FoExtract

/-! ## Secret-free compressed-DB simulator and omitted-`pkh_d` soundness -/

section Sim

variable {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
  (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
  (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)

/-- Scan `js` for a published key whose `D_FO (msg, H_pk pk_j)` entry passes Stage 1. -/
def matchDbKey? (q : DecapQuery T) (msg : T.Msg) : List (Fin M) → Option (Fin M × T.Plaintext)
  | [] => none
  | j :: rest =>
    letI := T.decEqCt; letI := T.decEqDiv
    let (dJ, pkJ) := pubKeys j
    match D_FO (msg, O .H_pk pkJ) with
    | some rBits =>
      if alg.pkeEncrypt (toFoRand rBits) pkJ msg = q.ctX then
        let kEnc := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))
        match alg.aeadDecrypt kEnc q.aeadCt with
        | some pt => if alg.extractDiv pt = dJ then some (j, pt)
            else matchDbKey? q msg rest
        | none => matchDbKey? q msg rest
      else matchDbKey? q msg rest
    | none => matchDbKey? q msg rest

/-- Soundness of `matchDbKey?`. -/
theorem matchDbKey_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msg : T.Msg} {js : List (Fin M)} {j : Fin M} {pt : T.Plaintext}
    (h : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg js = some (j, pt)) :
    j ∈ js ∧ ∃ rBits : BitVec m, D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧ alg.extractDiv pt = (pubKeys j).1 := by
  let _ := T.decEqCt; let _ := T.decEqDiv
  induction js with
  | nil => simp [matchDbKey?] at h
  | cons _ rest ih =>
    simp only [matchDbKey?] at h; repeat split at h
    all_goals first
      | (cases h; exact ⟨List.mem_cons_self, _, ‹_›, ‹_›, ‹_›, ‹_›⟩)
      | (obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩)

/-- Completeness of `matchDbKey?`. -/
theorem matchDbKey_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msg : T.Msg} {js : List (Fin M)}
    (h : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg js = none) :
    ∀ j ∈ js, ∀ (rBits : BitVec m) (pt : T.Plaintext),
      D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt → alg.extractDiv pt = (pubKeys j).1 → False := by
  let _ := T.decEqCt; let _ := T.decEqDiv
  induction js with
  | nil => intro _ hj; cases hj
  | cons _ rest ih =>
    intro j hj rBits pt hd hct haead hdiv; simp only [matchDbKey?] at h
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [hd] at h; simp [hct, haead, hdiv] at h
    · repeat split at h
      all_goals first | cases h | exact ih h j hj' rBits pt hd hct haead hdiv

/-- Scan candidate messages `msgs` for a Stage-1 match in `D_FO` (zero access to `s`). -/
def findDbCandidate? (q : DecapQuery T) : List T.Msg → Option (Fin M × T.Msg × T.Plaintext)
  | [] => none
  | msg :: rest =>
    match matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg (List.finRange M) with
    | some (j, pt) => some (j, msg, pt)
    | none => findDbCandidate? q rest

/-- Soundness of `findDbCandidate?`. -/
theorem findDbCandidate_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg} {j : Fin M} {msg : T.Msg} {pt : T.Plaintext}
    (h : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs = some (j, msg, pt)) :
    msg ∈ msgs ∧ ∃ rBits : BitVec m, D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧ alg.extractDiv pt = (pubKeys j).1 := by
  induction msgs with
  | nil => simp [findDbCandidate?] at h
  | cons m₀ rest ih =>
    simp only [findDbCandidate?] at h
    cases hm : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q m₀ (List.finRange M) with
    | some jp => rw [hm] at h; cases h; exact ⟨List.mem_cons_self, (matchDbKey_some hm).2⟩
    | none => rw [hm] at h; obtain ⟨hmem, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hmem, w⟩

/-- Completeness of `findDbCandidate?`. -/
theorem findDbCandidate_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg}
    (h : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs = none) :
    ∀ (j : Fin M) (msg : T.Msg) (rBits : BitVec m) (pt : T.Plaintext),
      msg ∈ msgs → D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt → alg.extractDiv pt = (pubKeys j).1 → False := by
  induction msgs with
  | nil => intro _ _ _ _ hm; cases hm
  | cons _ rest ih =>
    intro j msg rBits pt hmem hd hct haead hdiv; simp only [findDbCandidate?] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact matchDbKey_none ‹_› j (List.mem_finRange j) rBits pt hd hct haead hdiv
      · exact ih h j msg rBits pt hmem' hd hct haead hdiv

/-- **Secret-free compressed-DB U-12 simulator (`simDecapU12FromDB`).** Uses only `pubKeys`,
classical `ivk_c`, and `D_FO` (zero access to `s`). -/
def simDecapU12FromDB (msgs : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  match findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | none => .botStage1
  | some (_, _, pt) =>
    match alg.checkNote ivkC q.epk pt with | none => .botStage2 | some n => .note n

/-- Non-fabricable break data for disagreement between real `O_Dec^{U12}` and `simDecapU12FromDB`. -/
inductive QromClosureFoBreak (alg : XiphosAlg T) (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (msgs : List T.Msg) (q : DecapQuery T) where
  /-- Concrete `M-FFP-NG` decryption-failure witness found in `D_FO`. -/
  | ffpWitness (w : MFfpNgWitness alg s pubKeys (fun j => O .H_pk (pubKeys j).2) (O .H_FO))
  /-- Valid ciphertext for a published key whose `(msg, pkh_j)` is missing from `D_FO` or `msgs`. -/
  | unextractedValidCt (j : Fin M) (msg : T.Msg) (pt : T.Plaintext)
      (hm : msg = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt = some pt)
      (hdiv : alg.extractDiv pt = (pubKeys j).1)
      (hreenc : alg.pkeEncrypt (O .H_FO (msg, O .H_pk (pubKeys j).2)) (pubKeys j).2 msg = q.ctX)
      (hmissing : D_FO (msg, O .H_pk (pubKeys j).2) = none ∨ msg ∉ msgs)
  /-- Valid ciphertext on an unpublished diversifier `d`. -/
  | unpublishedDivForge (d : T.Div) (msg : T.Msg) (pt : T.Plaintext)
      (hm : msg = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt = some pt)
      (hdiv : alg.extractDiv pt = d)
      (hreenc : alg.pkeEncrypt
        (O .H_FO (msg, O .H_pk (alg.derivePk s (rhoOf d)))) (alg.derivePk s (rhoOf d)) msg = q.ctX)
      (hunpub : ∀ j : Fin M, (pubKeys j).1 ≠ d)

/-- Search `js` for an index `j` with `(pubKeys j).1 = d`. -/
def findDivIndex? (pubKeys : Fin M → T.Div × T.Pk) (d : T.Div) :
    List (Fin M) → Option { j : Fin M // (pubKeys j).1 = d }
  | [] => none
  | j :: rest =>
    letI := T.decEqDiv
    if h : (pubKeys j).1 = d then some ⟨j, h⟩ else findDivIndex? pubKeys d rest

/-- Completeness of `findDivIndex?`. -/
theorem findDivIndex_none {pubKeys : Fin M → T.Div × T.Pk} {d : T.Div} {js : List (Fin M)}
    (h : findDivIndex? pubKeys d js = none) : ∀ j ∈ js, (pubKeys j).1 ≠ d := by
  let _ := T.decEqDiv
  induction js with
  | nil => intro _ hj; cases hj
  | cons _ rest ih =>
    intro j hj; simp only [findDivIndex?] at h; split_ifs at h with heq
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact heq
    · exact ih h j hj'

/-- **Computable QROM Closure-FO decryption-simulation reduction.** -/
def closureFoSimReduction (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T)
    (hne : decapU12With alg s rhoOf ivkC O q ≠
      simDecapU12FromDB alg toFoRand pubKeys ivkC O D_FO msgs q) :
    QromClosureFoBreak alg s rhoOf pubKeys ivkC O D_FO msgs q :=
  letI := T.decEqMsg; letI := T.decEqCt
  match hcand : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | some (j, mSim, ptSim) =>
    .ffpWitness ⟨j, mSim, by
      rcases (findDbCandidate_some hcand).2 with ⟨rBits, hd, hct, ha, hdiv⟩
      rw [hcons _ _ hd] at hct; intro hrec; apply hne
      have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hct]; exact hrec
      have hpk : alg.derivePk s (rhoOf (alg.extractDiv ptSim)) = (pubKeys j).2 := by
        rw [hdiv, ← hpub j]
      dsimp only [decapU12With, simDecapU12FromDB]
      rw [hcand, hm, ha]; dsimp only; rw [hpk, hct, ite_eq_left rfl]; rfl⟩
  | none =>
    let mReal := alg.pkeDecrypt s q.ctX
    let kReal := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (mReal, O .H_ct q.ctX))
    match haead : alg.aeadDecrypt kReal q.aeadCt with
    | none => False.elim (hne (by simp [decapU12With, simDecapU12FromDB, hcand, mReal, kReal, haead]))
    | some ptReal =>
      let dReal := alg.extractDiv ptReal; let pkReal := alg.derivePk s (rhoOf dReal)
      have hreenc : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk pkReal)) pkReal mReal = q.ctX := by
        by_contra hctne; apply hne
        simp [decapU12With, simDecapU12FromDB, hcand, mReal, kReal, haead, dReal, pkReal, Ne.symm hctne]
      match hdiv : findDivIndex? pubKeys dReal (List.finRange M) with
      | none => .unpublishedDivForge dReal mReal ptReal rfl haead rfl hreenc
          fun j => findDivIndex_none hdiv j (List.mem_finRange j)
      | some ⟨j, hj⟩ =>
        have hreenc' : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk (pubKeys j).2)) (pubKeys j).2 mReal =
            q.ctX := by simpa only [show (pubKeys j).2 = pkReal by rw [hpub j, hj]] using hreenc
        if hmem : mReal ∈ msgs then
          match hd : D_FO (mReal, O .H_pk (pubKeys j).2) with
          | none => .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inl hd)
          | some rBits => False.elim <| findDbCandidate_none hcand j mReal rBits ptReal hmem hd
              ((hcons _ _ hd).symm ▸ hreenc') haead hj.symm
        else .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inr hmem)

/-- **Why omitting `pkh_d` from `H_ss(m || cth)` stays QROM-IND-CCA secure.** -/
theorem closure_fo_hss_omits_pkh_binding (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hinjPk : Function.Injective (fun j : Fin M => (pubKeys j).2))
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T) (ctChallenge : T.Ct) (msgChallenge : T.Msg)
    (hctNe : q.ctX ≠ ctChallenge)
    (hctInj : ∀ ct₁ ct₂, O .H_ct ct₁ = O .H_ct ct₂ → ct₁ = ct₂)
    (hpkInj : ∀ pk₁ pk₂, O .H_pk pk₁ = O .H_pk pk₂ → pk₁ = pk₂)
    (hnoBreak : IsEmpty (QromClosureFoBreak alg s rhoOf pubKeys ivkC O D_FO msgs q)) :
    (∀ msg : T.Msg, (msg, O .H_ct q.ctX) ≠ (msgChallenge, O .H_ct ctChallenge)) ∧
      Function.Injective (fun j : Fin M => O .H_pk (pubKeys j).2) ∧
      decapU12With alg s rhoOf ivkC O q =
        simDecapU12FromDB alg toFoRand pubKeys ivkC O D_FO msgs q := by
  refine ⟨fun _ heq => hctNe (hctInj _ _ (congrArg Prod.snd heq)),
    fun _ _ heq => hinjPk (hpkInj _ _ heq), ?_⟩
  by_contra hne
  exact hnoBreak.false (closureFoSimReduction alg toFoRand pubKeys ivkC O D_FO s rhoOf hpub hcons msgs q hne)

end Sim

/-! ## HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption-Simulation Theorem -/

/-- Zhandry `H_ct` collision bound from `CompressedOracle.qrom_collision_prob_le`. -/
theorem qrom_hct_collision_prob_le {T : XiphosTypes} {m qCt : ℕ} {Z : Type*}
    [Fintype T.Ct] [Fintype Z] (A_ct : QAlg T.Ct (BitVec m) Z qCt) :
    letI : DecidableEq T.Ct := T.decEqCt
    measProb dbCollisionProj (runCompAlg A_ct) ≤ qromCollBound qCt m := by
  let _ := T.decEqCt; exact qrom_collision_prob_le A_ct

/-- Zhandry `H_pk` collision bound from `CompressedOracle.qrom_collision_prob_le`. -/
theorem qrom_hpk_collision_prob_le {T : XiphosTypes} {m qPk : ℕ} {Z : Type*}
    [Fintype T.Pk] [Fintype Z] (A_pk : QAlg T.Pk (BitVec m) Z qPk) :
    letI : DecidableEq T.Pk := T.decEqPk
    measProb dbCollisionProj (runCompAlg A_pk) ≤ qromCollBound qPk m := by
  let _ := T.decEqPk; exact qrom_collision_prob_le A_pk

/-- Hybrid-chain decomposition for HHM22 + DFMS22 Closure-FO decryption simulation. -/
structure QromClosureFoHybrid {T : XiphosTypes} {M m qD qFO qCt qPk : ℕ}
    {Z_ffp Z_ct Z_pk : Type*} [Fintype T.Ct] [Fintype T.Pk]
    [Fintype Z_ffp] [Fintype Z_ct] [Fintype Z_pk]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (γ : ℕ) (ε_ik aeadForge : ℝ) where
  /-- Acceptance probability with real `O_Dec^{U12}` using `s`. -/
  probReal : ℝ
  /-- Acceptance probability after excluding `H_ct` and `H_pk` collisions. -/
  probNoColl : ℝ
  /-- Acceptance probability after compressed-database online extraction on `H_FO`. -/
  probExt : ℝ
  /-- Acceptance probability with the secret-free simulator (zero access to `s`). -/
  probSim : ℝ
  /-- `H_ct` collision-finding `QAlg` projection. -/
  ctCollAlg : QAlg T.Ct (BitVec m) Z_ct qCt
  /-- `H_pk` collision-finding `QAlg` projection. -/
  pkCollAlg : QAlg T.Pk (BitVec m) Z_pk qPk
  /-- Extracted `M-FFP-NG` adversary. -/
  ffpAdv : MFfpNgAdversary T M m Z_ffp qFO
  /-- Collision-exclusion step bounded by `ctCollAlg` and `pkCollAlg`. -/
  hCollStep :
    |probReal - probNoColl| ≤
      @measProb (T.Ct × BitVec m × Z_ct × DB T.Ct m) _
        (@dbCollisionProj T.Ct Z_ct _ T.decEqCt m)
        (@runCompAlg T.Ct Z_ct _ _ m qCt T.decEqCt ctCollAlg) +
      @measProb (T.Pk × BitVec m × Z_pk × DB T.Pk m) _
        (@dbCollisionProj T.Pk Z_pk _ T.decEqPk m)
        (@runCompAlg T.Pk Z_pk _ _ m qPk T.decEqPk pkCollAlg)
  /-- Extraction + `γ`-spread + key-independent failure + AEAD forgery step. -/
  hExtStep : |probNoColl - probExt| ≤ ε_ik + gammaSpreadError qD qFO γ + aeadForge
  /-- HHM22 non-generic decryption-failure step across `qD + 1` points. -/
  hFfpStep :
    |probExt - probSim| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC ffpAdv

/-- **HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption-Simulation Theorem.** -/
theorem qrom_closure_fo_sim_prob_le {T : XiphosTypes} {M m qD qFO qCt qPk : ℕ}
    {Z_ffp Z_ct Z_pk : Type*} [Fintype T.Ct] [Fintype T.Pk]
    [Fintype Z_ffp] [Fintype Z_ct] [Fintype Z_pk]
    {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {s : T.SecretVec} {pubKeys : Fin M → T.Div × T.Pk} {pubPkh : Fin M → T.PkHash}
    {ivkC : T.ClassicalIvk} {γ : ℕ} {ε_ik aeadForge : ℝ}
    (H : QromClosureFoHybrid (qD := qD) (qFO := qFO) (qCt := qCt) (qPk := qPk)
      (Z_ffp := Z_ffp) (Z_ct := Z_ct) (Z_pk := Z_pk)
      alg toFoRand s pubKeys pubPkh ivkC γ ε_ik aeadForge) :
    |H.probReal - H.probSim| ≤
      closureFoSimBound qD qFO qCt qPk m γ
        (mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC H.ffpAdv) ε_ik aeadForge := by
  let _ := T.decEqCt; let _ := T.decEqPk
  have h1 := H.hCollStep.trans
    (add_le_add (qrom_hct_collision_prob_le H.ctCollAlg) (qrom_hpk_collision_prob_le H.pkCollAlg))
  unfold closureFoSimBound
  linarith [H.hExtStep, H.hFfpStep, abs_sub_le H.probReal H.probNoColl H.probExt,
    abs_sub_le H.probReal H.probExt H.probSim]

end Xiphos.QROM