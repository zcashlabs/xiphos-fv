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

Non-generic decryption-failure framework of (Hövelmanns–Hülsing–Majenz,
<a href="https://eprint.iacr.org/2022/365">Failing gracefully</a>) combined with straight-line
compressed-oracle online extraction (Don–Fehr–Majenz–Schaffner,
<a href="https://eprint.iacr.org/2021/280">Online-Extractability in the QROM</a>) for Xiphos's
explicit-reject Closure-FO transform with Berik U-12 deferred note checks.

## What is here

* **Error formulas**: `gammaSpreadError`, `qromCollBound` (`8 * q ^ 3 / 2 ^ m`), and
  `closureFoSimBound`.
* **Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`)**: `IsFailingPlaintext`,
  `MFfpNgWitness`, `MFfpNgAdversary` (holding classical `ivk_c` and all `M` diversified public
  keys), and `mFfpNgAdvantage` with non-vacuity checks (`mFfpNgAdvantage_eq_zero_of_correct`,
  `mFfpNgAdvantage_eq_one_of_always_failing`).
* **Omitted-`pkh_d` soundness and secret-free simulator**: `foEncRel` with
  `foEncRel_fiber_card_le`, straight-line disturbance bound
  `qrom_fo_extract_disturbance_error_bound`, secret-free `simDecapU12FromDB` (zero access to `s`),
  `QromClosureFoBreak`, `closureFoSimReduction`, and `closure_fo_hss_omits_pkh_binding`.
* **Decryption-simulation theorem**: `QromClosureFoHybrid` and `qrom_closure_fo_sim_prob_le`,
  discharging `H_ct`/`H_pk` collision bounds via `CompressedOracle.qrom_collision_prob_le`.

## Scope and modeling boundary

Zhandry `H_ct`/`H_pk` collisions, single-step DFMS22 extraction disturbance on `foEncRel`,
`M-FFP-NG` non-vacuity, deterministic Closure-FO + omitted-`pkh_d` binding, and the hybrid
triangle inequality are proved directly in the Hilbert-space kernel. `QromClosureFoHybrid` carries
explicit hybrid-step fields for the interactive projection (`hCollStep`), multi-query DFMS22
extraction/spread/AEAD (`hExtStep`), and multi-query `M-FFP-NG` (`hFfpStep`); `M-FFP-NG`, `ε_ik`,
`γ`-spreadness, and `aeadForge` remain explicit residual terms.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security

/-! ## HHM22 / DFMS22 `γ`-spread and Zhandry collision error formulas -/

/-- Exact HHM22 / DFMS22 `γ`-spread error term for `qD` decryption queries and `qG` queries to
`H_FO`: `24 * qD * (qG + 2 * qD) * 2 ^ (-γ / 2) + 4 * qD * 2 ^ (-γ)`. Writing `2 ^ (-γ / 2)` as
`(Real.sqrt ((2 : ℝ) ^ γ))⁻¹` avoids `Real.rpow` while matching `2 ^ (-k)` at even `γ = 2 * k`. -/
noncomputable def gammaSpreadError (qD qG γ : ℕ) : ℝ :=
  24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ +
    4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹

/-- `gammaSpreadError` is always nonnegative. -/
theorem gammaSpreadError_nonneg (qD qG γ : ℕ) : 0 ≤ gammaSpreadError qD qG γ := by
  unfold gammaSpreadError; positivity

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

/-- `gammaSpreadError` is antitone in `γ`. -/
theorem gammaSpreadError_anti_gamma {qD qG γ₁ γ₂ : ℕ} (hγ : γ₁ ≤ γ₂) :
    gammaSpreadError qD qG γ₂ ≤ gammaSpreadError qD qG γ₁ := by
  unfold gammaSpreadError
  have hpow : (2 : ℝ) ^ γ₁ ≤ (2 : ℝ) ^ γ₂ := pow_le_pow_right₀ (by norm_num) hγ
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ γ₁ := by positivity
  have hinv_sqrt := inv_anti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_le_sqrt hpow)
  have hinv_pow := inv_anti₀ hpos1 hpow
  gcongr

/-- `gammaSpreadError` is monotone in both query budgets `qD` and `qG`. -/
theorem gammaSpreadError_mono_queries {qD₁ qD₂ qG₁ qG₂ γ : ℕ}
    (hD : qD₁ ≤ qD₂) (hG : qG₁ ≤ qG₂) :
    gammaSpreadError qD₁ qG₁ γ ≤ gammaSpreadError qD₂ qG₂ γ := by
  unfold gammaSpreadError
  have hD' : (qD₁ : ℝ) ≤ qD₂ := Nat.cast_le.mpr hD
  have hG' : (qG₁ : ℝ) ≤ qG₂ := Nat.cast_le.mpr hG
  gcongr

/-- Zhandry's quantum collision bound `8 * q ^ 3 / 2 ^ m`, matching
`CompressedOracle.qrom_collision_prob_le`. -/
noncomputable def qromCollBound (q m : ℕ) : ℝ :=
  8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ)

/-- `qromCollBound` is always nonnegative. -/
theorem qromCollBound_nonneg (q m : ℕ) : 0 ≤ qromCollBound q m := by
  unfold qromCollBound; positivity

/-- `qromCollBound` is monotone in `q`. -/
theorem qromCollBound_mono {q₁ q₂ m : ℕ} (hq : q₁ ≤ q₂) :
    qromCollBound q₁ m ≤ qromCollBound q₂ m := by
  unfold qromCollBound
  have hq' : (q₁ : ℝ) ≤ q₂ := Nat.cast_le.mpr hq
  gcongr

/-- Combined HHM22 + DFMS22 Closure-FO decryption-simulation error bound. -/
noncomputable def closureFoSimBound (qD qFO qCt qPk m γ : ℕ)
    (advFfpNg ε_ik aeadForge : ℝ) : ℝ :=
  2 * ((qD : ℝ) + 1) * advFfpNg + ε_ik + gammaSpreadError qD qFO γ +
    qromCollBound qCt m + qromCollBound qPk m + aeadForge

/-! ## Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`) -/

section MFFPNG

variable {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]

/-- `(j, msg)` triggers a PKE decryption failure under secret `s`, `pubKeys`, `pubPkh`, and `hFO`. -/
def IsFailingPlaintext (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) : Prop :=
  alg.pkeDecrypt s (alg.pkeEncrypt (hFO (msg, pubPkh j)) (pubKeys j).2 msg) ≠ msg

/-- Decidability of `IsFailingPlaintext` from `DecidableEq T.Msg`. -/
instance instDecidableIsFailingPlaintext (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) :
    Decidable (IsFailingPlaintext alg s pubKeys pubPkh hFO j msg) := by
  letI : DecidableEq T.Msg := T.decEqMsg
  exact inferInstanceAs (Decidable (_ ≠ _))

/-- Non-fabricable `M-FFP-NG` witness: a diversifier index `idx` and message `msg` failing PKE
decryption under `s` and `hFO`. -/
structure MFfpNgWitness (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand) where
  /-- Index of the diversified public key witnessing the failure. -/
  idx : Fin M
  /-- Message whose FO re-encryption fails decryption under `s`. -/
  msg : T.Msg
  /-- Failure certificate under `s` and `hFO`. -/
  fails : IsFailingPlaintext alg s pubKeys pubPkh hFO idx msg

/-- Non-fabricability: a perfectly correct PKE on secret `s` admits no `MFfpNgWitness`. -/
theorem MFfpNgWitness.isEmpty_of_perfect_correctness (alg : XiphosAlg T) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    IsEmpty (MFfpNgWitness alg s pubKeys pubPkh hFO) :=
  ⟨fun w => w.fails (hcorr _ _ _)⟩

/-- Orthogonal projector onto workspace states outputting a failing pair `(j, msg)`. -/
def ffpOutputProj (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → BitVec m) (extractOutput : Z → Fin M × T.Msg) :
    QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z) :=
  letI : DecidableEq T.Msg := T.decEqMsg
  coordProj {t | IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
    (extractOutput t.2.2).1 (extractOutput t.2.2).2}

/-- `ffpOutputProj` is an orthogonal projector. -/
theorem ffpOutputProj_isProj (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → BitVec m) (extractOutput : Z → Fin M × T.Msg) :
    IsProj (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO extractOutput) := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  exact coordProj_isProj _

/-- A `q`-query quantum `M-FFP-NG` adversary receiving all `M` diversified public keys and
classical `ivk_c`, querying `H_FO` in superposition, and outputting a candidate pair `(j, msg)`. -/
structure MFfpNgAdversary (T : XiphosTypes) (M m : ℕ) (Z : Type*) [Fintype Z] (q : ℕ) where
  /-- Quantum algorithm instantiated on `pubKeys` and classical `ivk_c`. -/
  algOf : (Fin M → T.Div × T.Pk) → T.ClassicalIvk →
    @QAlg (T.Msg × T.PkHash) (BitVec m) Z
      (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash) (instFintypeBitVec m) _ q
  /-- Classical readout extracting `(j, msg)` from the workspace register. -/
  extractOutput : Z → Fin M × T.Msg

/-- Winning probability of `A` on secret `s` and `(pubKeys, pubPkh, ivkC)`, averaged uniformly over
all `hFO : T.Msg × T.PkHash → BitVec m`. -/
noncomputable def mFfpNgAdvantage (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q) : ℝ :=
  letI : Fintype T.Msg := T.fintypeMsg
  letI : Fintype T.PkHash := T.fintypePkHash
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  (∑ hFO : T.Msg × T.PkHash → BitVec m,
    measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
      (runQAlgBitVec (A.algOf pubKeys ivkC) hFO)) /
    (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ)

/-- `mFfpNgAdvantage` is always nonnegative. -/
theorem mFfpNgAdvantage_nonneg (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q) :
    0 ≤ mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)

/-- `mFfpNgAdvantage` is at most `1`. -/
theorem mFfpNgAdvantage_le_one (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q) :
    mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold mFfpNgAdvantage
  have hpos : (0 : ℝ) < (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
    rw [Fintype.card_fun, card_bitVec]; positivity
  rw [div_le_one hpos]
  calc
    _ ≤ ∑ _hFO : T.Msg × T.PkHash → BitVec m, (1 : ℝ) :=
        Finset.sum_le_sum fun hFO _ =>
          measProb_le_one (ffpOutputProj_isProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
            (norm_runQAlgBitVec _ _).le
    _ = _ := by simp [Finset.sum_const]

/-- Perfect correctness on secret `s` forces `mFfpNgAdvantage = 0` for every adversary. -/
theorem mFfpNgAdvantage_eq_zero_of_correct (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 0 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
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
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 then
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO t else 0) = 0
      simp [hnf]
    rw [hp, norm_zero, zero_pow (by norm_num)]
  simp [hzero]

/-- Non-vacuity: an always-failing pair `(j₀, m₀)` yields a `0`-query adversary with advantage `1`. -/
theorem mFfpNgAdvantage_eq_one_of_always_failing (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand) (s : T.SecretVec)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ivkC : T.ClassicalIvk)
    (j₀ : Fin M) (m₀ : T.Msg)
    (hfail : ∀ r : T.FoRand, alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j₀).2 m₀) ≠ m₀) :
    ∃ A : MFfpNgAdversary T M m Unit 0,
      mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let A : MFfpNgAdversary T M m Unit 0 :=
    { algOf := fun _ _ => QAlg.trivial (m₀, pubPkh j₀) (0 : BitVec m) () 0
      extractOutput := fun _ => (j₀, m₀) }
  refine ⟨A, ?_⟩
  unfold mFfpNgAdvantage
  have hone : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 1 := fun hFO => by
    unfold measProb
    have hfix : ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) =
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO := by
      ext t
      have hf : IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ :=
        hfail _
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ then
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO t else 0) = _
      simp [hf]
    rw [hfix, norm_runQAlgBitVec, one_pow]
  simp [hone, Finset.sum_const]

end MFFPNG

/-! ## Compressed-DB FO encryption relation and DFMS22 straight-line extraction -/

section FoExtract

variable {T : XiphosTypes} {M m : ℕ}

/-- Compressed-database relation characterizing an `H_FO` entry `(msg, pkh) ↦ r` that re-encrypts
under some published key `(d_j, pk_j)` (with `pubPkh j = pkh`) to target ciphertext `ct`. -/
def foEncRel (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct) :
    (T.Msg × T.PkHash) → BitVec m → Prop :=
  fun x r => ∃ j : Fin M, x.2 = pubPkh j ∧ alg.pkeEncrypt (toFoRand r) (pubKeys j).2 x.1 = ct

/-- Decidability of `foEncRel` from `DecidableEq T.PkHash` and `DecidableEq T.Ct`. -/
instance instDecidableRelFoEncRel (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct) :
    DecidableRel (foEncRel alg toFoRand pubKeys pubPkh ct) := fun _ _ => by
  letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : DecidableEq T.Ct := T.decEqCt
  exact Fintype.decidableExistsFintype

/-- Under injective `pubPkh` and `Γ`-bounded encryption fibers, every fiber of `foEncRel` has
cardinality at most `Γ`. -/
theorem foEncRel_fiber_card_le (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (x : T.Msg × T.PkHash) :
    (Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x)).card ≤ Γ := by
  by_cases hex : ∃ j : Fin M, x.2 = pubPkh j
  · rcases hex with ⟨j, hj⟩
    refine (Finset.card_le_card fun r hr => ?_).trans (hspread (pubKeys j).2 x.1 ct)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, foEncRel] at hr ⊢
    rcases hr with ⟨j', hj', hct⟩
    rwa [hinjPkh (hj'.symm.trans hj)] at hct
  · have hemp : Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, foEncRel]
      exact fun ⟨j, hj, _⟩ => hex ⟨j, hj⟩
    rw [hemp, Finset.card_empty]; exact Nat.zero_le Γ

/-- **DFMS22 single-step straight-line extraction disturbance on `H_FO`.** Measuring
`dbRelProj (foEncRel ... ct)` before a `q₂`-query suffix disturbs any measurement `P` by at most
`8 * q₂ * 2 ^ (-γ / 2)` when `pubPkh` is injective and `Γ / 2 ^ m ≤ 2 ^ (-γ)`. -/
theorem qrom_fo_extract_disturbance_error_bound {q₂ γ : ℕ} {Z : Type*} [Fintype Z]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)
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
    {ψ : QState ((T.Msg × T.PkHash) × BitVec m × Z × DB (T.Msg × T.PkHash) m)}
    (hψ : ‖ψ‖ ≤ 1) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.Msg := T.decEqMsg
    letI : DecidableEq T.PkHash := T.decEqPkHash
    let R := foEncRel alg toFoRand pubKeys pubPkh ct
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj R ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj R ψ)))| ≤
      8 * (q₂ : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.PkHash := T.decEqPkHash
  have hbase := online_extract_error_bound step hstep
    (foEncRel alg toFoRand pubKeys pubPkh ct) Γ
    (foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread) hP hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ :=
    (Real.sqrt_le_sqrt hγ).trans_eq (Real.sqrt_inv _)
  exact hbase.trans (by gcongr)

end FoExtract

/-! ## Secret-free compressed-DB simulator and omitted-`pkh_d` soundness -/

section Sim

variable {T : XiphosTypes} {M m : ℕ}

/-- Scan `js` for a published key `pubKeys j` whose recorded `D_FO (msg, H_pk pk_j)` entry
re-encrypts `msg` to `q.ctX` and passes Stage-1 AEAD decryption with matching diversifier. -/
def matchDbKey? (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (q : DecapQuery T) (msg : T.Msg) : List (Fin M) → Option (Fin M × T.Plaintext)
  | [] => none
  | j :: rest =>
    letI : DecidableEq T.Ct := T.decEqCt
    letI : DecidableEq T.Div := T.decEqDiv
    let (dJ, pkJ) := pubKeys j
    match D_FO (msg, O .H_pk pkJ) with
    | some rBits =>
      if alg.pkeEncrypt (toFoRand rBits) pkJ msg = q.ctX then
        let kEnc := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))
        match alg.aeadDecrypt kEnc q.aeadCt with
        | some pt =>
          if alg.extractDiv pt = dJ then some (j, pt)
          else matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest
        | none => matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest
      else matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest
    | none => matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest

/-- Soundness of `matchDbKey?`. -/
theorem matchDbKey_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msg : T.Msg} {js : List (Fin M)} {j : Fin M} {pt : T.Plaintext}
    (h : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg js = some (j, pt)) :
    j ∈ js ∧
    ∃ rBits : BitVec m,
      D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧
      alg.extractDiv pt = (pubKeys j).1 := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Div := T.decEqDiv
  induction js with
  | nil => simp [matchDbKey?] at h
  | cons j₀ rest ih =>
    simp only [matchDbKey?] at h
    split at h
    · split_ifs at h with hct
      · split at h
        · split_ifs at h with hdiv
          · cases h; exact ⟨List.mem_cons_self, _, ‹_›, hct, ‹_›, hdiv⟩
          · obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩
        · obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩
      · obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩
    · obtain ⟨hm, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, w⟩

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
        some pt →
      alg.extractDiv pt = (pubKeys j).1 → False := by
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Div := T.decEqDiv
  induction js with
  | nil => intro _ hj; cases hj
  | cons j₀ rest ih =>
    intro j hj rBits pt hd hct haead hdiv
    simp only [matchDbKey?] at h
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [hd] at h; dsimp only at h; rw [ite_eq_left hct, haead] at h; dsimp only at h
      rw [ite_eq_left hdiv] at h; cases h
    · cases hd₀ : D_FO (msg, O .H_pk (pubKeys j₀).2) with
      | none => rw [hd₀] at h; exact ih h j hj' rBits pt hd hct haead hdiv
      | some r₀ =>
        rw [hd₀] at h; dsimp only at h
        by_cases hct₀ : alg.pkeEncrypt (toFoRand r₀) (pubKeys j₀).2 msg = q.ctX
        · rw [ite_eq_left hct₀] at h
          cases ha₀ : alg.aeadDecrypt
              (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt with
          | none => rw [ha₀] at h; exact ih h j hj' rBits pt hd hct haead hdiv
          | some pt₀ =>
            rw [ha₀] at h; dsimp only at h
            by_cases hdiv₀ : alg.extractDiv pt₀ = (pubKeys j₀).1
            · rw [ite_eq_left hdiv₀] at h; cases h
            · rw [ite_eq_right hdiv₀] at h; exact ih h j hj' rBits pt hd hct haead hdiv
        · rw [ite_eq_right hct₀] at h; exact ih h j hj' rBits pt hd hct haead hdiv

/-- Scan candidate messages `msgs` for a Stage-1 match in `D_FO` (zero access to `s`). -/
def findDbCandidate? (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (q : DecapQuery T) : List T.Msg → Option (Fin M × T.Msg × T.Plaintext)
  | [] => none
  | msg :: rest =>
    match matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg (List.finRange M) with
    | some (j, pt) => some (j, msg, pt)
    | none => findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q rest

/-- Soundness of `findDbCandidate?`. -/
theorem findDbCandidate_some {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg} {j : Fin M} {msg : T.Msg} {pt : T.Plaintext}
    (h : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs = some (j, msg, pt)) :
    msg ∈ msgs ∧
    ∃ rBits : BitVec m,
      D_FO (msg, O .H_pk (pubKeys j).2) = some rBits ∧
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX ∧
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt ∧
      alg.extractDiv pt = (pubKeys j).1 := by
  induction msgs with
  | nil => simp [findDbCandidate?] at h
  | cons m₀ rest ih =>
    simp only [findDbCandidate?] at h
    cases hm : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q m₀ (List.finRange M) with
    | some jp =>
      rw [hm] at h; cases h; exact ⟨List.mem_cons_self, (matchDbKey_some hm).2⟩
    | none =>
      rw [hm] at h; obtain ⟨hmem, w⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hmem, w⟩

/-- Completeness of `findDbCandidate?`. -/
theorem findDbCandidate_none {alg : XiphosAlg T} {toFoRand : BitVec m → T.FoRand}
    {pubKeys : Fin M → T.Div × T.Pk} {ivkC : T.ClassicalIvk}
    {O : (xiphosOracleSpec T).Tables} {D_FO : DB (T.Msg × T.PkHash) m}
    {q : DecapQuery T} {msgs : List T.Msg}
    (h : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs = none) :
    ∀ (j : Fin M) (msg : T.Msg) (rBits : BitVec m) (pt : T.Plaintext),
      msg ∈ msgs →
      D_FO (msg, O .H_pk (pubKeys j).2) = some rBits →
      alg.pkeEncrypt (toFoRand rBits) (pubKeys j).2 msg = q.ctX →
      alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt →
      alg.extractDiv pt = (pubKeys j).1 → False := by
  induction msgs with
  | nil => intro _ _ _ _ hm; cases hm
  | cons m₀ rest ih =>
    intro j msg rBits pt hmem hd hct haead hdiv
    simp only [findDbCandidate?] at h
    cases hm : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q m₀ (List.finRange M) with
    | some _ => rw [hm] at h; cases h
    | none =>
      rw [hm] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact matchDbKey_none hm j (List.mem_finRange j) rBits pt hd hct haead hdiv
      · exact ih h j msg rBits pt hmem' hd hct haead hdiv

/-- **Secret-free compressed-DB U-12 simulator (`simDecapU12FromDB`).** Simulates all three U-12
outcomes using only `pubKeys`, classical `ivk_c`, and `D_FO` (zero access to `s`). -/
def simDecapU12FromDB (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (msgs : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  match findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | none => .botStage1
  | some (_, _, pt) =>
    match alg.checkNote ivkC q.epk pt with
    | none => .botStage2
    | some n => .note n

/-- Non-fabricable break data for any discrepancy between real `O_Dec^{U12}` and
`simDecapU12FromDB`. -/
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
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt)
      (hdiv : alg.extractDiv pt = (pubKeys j).1)
      (hreenc : alg.pkeEncrypt (O .H_FO (msg, O .H_pk (pubKeys j).2)) (pubKeys j).2 msg = q.ctX)
      (hmissing : D_FO (msg, O .H_pk (pubKeys j).2) = none ∨ msg ∉ msgs)
  /-- Valid ciphertext on an unpublished diversifier `d`. -/
  | unpublishedDivForge (d : T.Div) (msg : T.Msg) (pt : T.Plaintext)
      (hm : msg = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt)
      (hdiv : alg.extractDiv pt = d)
      (hreenc : alg.pkeEncrypt
        (O .H_FO (msg, O .H_pk (alg.derivePk s (rhoOf d))))
        (alg.derivePk s (rhoOf d)) msg = q.ctX)
      (hunpub : ∀ j : Fin M, (pubKeys j).1 ≠ d)

/-- Search `js` for an index `j` with `(pubKeys j).1 = d`. -/
def findDivIndex? (pubKeys : Fin M → T.Div × T.Pk) (d : T.Div) :
    List (Fin M) → Option { j : Fin M // (pubKeys j).1 = d }
  | [] => none
  | j :: rest =>
    letI : DecidableEq T.Div := T.decEqDiv
    if h : (pubKeys j).1 = d then some ⟨j, h⟩ else findDivIndex? pubKeys d rest

/-- Completeness of `findDivIndex?`. -/
theorem findDivIndex_none {pubKeys : Fin M → T.Div × T.Pk} {d : T.Div} {js : List (Fin M)}
    (h : findDivIndex? pubKeys d js = none) :
    ∀ j ∈ js, (pubKeys j).1 ≠ d := by
  let _ : DecidableEq T.Div := T.decEqDiv
  induction js with
  | nil => intro _ hj; cases hj
  | cons j₀ rest ih =>
    intro j hj; simp only [findDivIndex?] at h
    by_cases heq : (pubKeys j₀).1 = d
    · rw [dite_eq_left heq] at h; cases h
    · rw [dite_eq_right heq] at h
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq
      · exact ih h j hj'

/-- **Computable QROM Closure-FO decryption-simulation reduction.** Given database consistency
`hcons`, any disagreement between real `O_Dec^{U12}` and `simDecapU12FromDB` computes a concrete
`QromClosureFoBreak`. -/
def closureFoSimReduction (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T)
    (hne : decapU12With alg s rhoOf ivkC O q ≠
      simDecapU12FromDB alg toFoRand pubKeys ivkC O D_FO msgs q) :
    QromClosureFoBreak alg s rhoOf pubKeys ivkC O D_FO msgs q :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.Ct := T.decEqCt
  match hcand : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | some (j, mSim, ptSim) =>
    have hfail : IsFailingPlaintext alg s pubKeys (fun k => O .H_pk (pubKeys k).2) (O .H_FO) j mSim := by
      rcases (findDbCandidate_some hcand).2 with ⟨rBits, hd, hct, ha, hdiv⟩
      rw [hcons _ _ hd] at hct
      intro hrec; apply hne
      have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hct]; exact hrec
      have hpk : alg.derivePk s (rhoOf (alg.extractDiv ptSim)) = (pubKeys j).2 := by
        rw [hdiv, ← hpub j]
      dsimp only [decapU12With, simDecapU12FromDB]
      rw [hcand, hm, ha]; dsimp only; rw [hpk, hct, ite_eq_left rfl]; rfl
    .ffpWitness ⟨j, mSim, hfail⟩
  | none =>
    let mReal := alg.pkeDecrypt s q.ctX
    let kReal := O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (mReal, O .H_ct q.ctX))
    match haead : alg.aeadDecrypt kReal q.aeadCt with
    | none => False.elim (hne (by simp [decapU12With, simDecapU12FromDB, hcand, mReal, kReal, haead]))
    | some ptReal =>
      let dReal := alg.extractDiv ptReal
      let pkReal := alg.derivePk s (rhoOf dReal)
      have hreenc : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk pkReal)) pkReal mReal = q.ctX := by
        by_contra hctne; apply hne
        simp [decapU12With, simDecapU12FromDB, hcand, mReal, kReal, haead, dReal, pkReal,
          Ne.symm hctne]
      match hdiv : findDivIndex? pubKeys dReal (List.finRange M) with
      | none =>
        .unpublishedDivForge dReal mReal ptReal rfl haead rfl hreenc
          (fun j => findDivIndex_none hdiv j (List.mem_finRange j))
      | some ⟨j, hj⟩ =>
        have hreenc' : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk (pubKeys j).2)) (pubKeys j).2 mReal =
            q.ctX := by simpa only [show (pubKeys j).2 = pkReal by rw [hpub j, hj]] using hreenc
        if hmem : mReal ∈ msgs then
          match hd : D_FO (mReal, O .H_pk (pubKeys j).2) with
          | none => .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inl hd)
          | some rBits => False.elim <| findDbCandidate_none hcand j mReal rBits ptReal hmem hd
              ((hcons _ _ hd).symm ▸ hreenc') haead hj.symm
        else .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inr hmem)

/-- **Why omitting `pkh_d` from `H_ss(m || cth)` stays QROM-IND-CCA secure.**
Collision-free `H_ct` separates non-challenge `H_ss` inputs from the challenge, collision-free
`H_pk` makes `j ↦ H_pk pk_j` injective (discharging `foEncRel_fiber_card_le`), and absence of
`QromClosureFoBreak` gives exact agreement between real `O_Dec^{U12}` and `simDecapU12FromDB`. -/
theorem closure_fo_hss_omits_pkh_binding (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hinjPk : Function.Injective (fun j : Fin M => (pubKeys j).2))
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T)
    (ctChallenge : T.Ct) (msgChallenge : T.Msg) (hctNe : q.ctX ≠ ctChallenge)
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
  exact hnoBreak.false
    (closureFoSimReduction alg toFoRand s rhoOf pubKeys hpub ivkC O D_FO hcons msgs q hne)

end Sim

/-! ## HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption-Simulation Theorem -/

/-- Zhandry `H_ct` collision bound from `CompressedOracle.qrom_collision_prob_le`. -/
theorem qrom_hct_collision_prob_le {T : XiphosTypes} {m qCt : ℕ} {Z : Type*}
    [Fintype T.Ct] [Fintype Z] (A_ct : QAlg T.Ct (BitVec m) Z qCt) :
    letI : DecidableEq T.Ct := T.decEqCt
    measProb dbCollisionProj (runCompAlg A_ct) ≤ qromCollBound qCt m := by
  let _ : DecidableEq T.Ct := T.decEqCt; exact qrom_collision_prob_le A_ct

/-- Zhandry `H_pk` collision bound from `CompressedOracle.qrom_collision_prob_le`. -/
theorem qrom_hpk_collision_prob_le {T : XiphosTypes} {m qPk : ℕ} {Z : Type*}
    [Fintype T.Pk] [Fintype Z] (A_pk : QAlg T.Pk (BitVec m) Z qPk) :
    letI : DecidableEq T.Pk := T.decEqPk
    measProb dbCollisionProj (runCompAlg A_pk) ≤ qromCollBound qPk m := by
  let _ : DecidableEq T.Pk := T.decEqPk; exact qrom_collision_prob_le A_pk

/-- Hybrid-chain decomposition for HHM22 + DFMS22 Closure-FO decryption simulation:
`probReal → probNoColl` (`H_ct`/`H_pk` collisions), `probNoColl → probExt` (extraction, `γ`-spread,
`ε_ik`, `aeadForge`), and `probExt → probSim` (`M-FFP-NG`, secret-free). -/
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
        (@runCompAlg T.Ct Z_ct _ T.decEqCt _ m qCt ctCollAlg) +
      @measProb (T.Pk × BitVec m × Z_pk × DB T.Pk m) _
        (@dbCollisionProj T.Pk Z_pk _ T.decEqPk m)
        (@runCompAlg T.Pk Z_pk _ T.decEqPk _ m qPk pkCollAlg)
  /-- Extraction + `γ`-spread + key-independent failure + AEAD forgery step. -/
  hExtStep : |probNoColl - probExt| ≤ ε_ik + gammaSpreadError qD qFO γ + aeadForge
  /-- HHM22 non-generic decryption-failure step across `qD + 1` points. -/
  hFfpStep :
    |probExt - probSim| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC ffpAdv

/-- **HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption-Simulation Theorem.**
Bounds `|H.probReal - H.probSim|` by `closureFoSimBound`, discharging `H_ct` and `H_pk`
collision terms via `CompressedOracle.qrom_collision_prob_le`. -/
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
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Pk := T.decEqPk
  have h1 := H.hCollStep.trans
    (add_le_add (qrom_hct_collision_prob_le H.ctCollAlg) (qrom_hpk_collision_prob_le H.pkCollAlg))
  have ht1 := abs_sub_le H.probReal H.probNoColl H.probExt
  have ht2 := abs_sub_le H.probReal H.probExt H.probSim
  unfold closureFoSimBound
  linarith [H.hExtStep, H.hFfpStep]

end Xiphos.QROM
