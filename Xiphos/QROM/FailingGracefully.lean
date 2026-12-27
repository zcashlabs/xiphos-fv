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

This module formalizes the non-generic decryption-failure framework of
(Hövelmanns–Hülsing–Majenz, <a href="https://eprint.iacr.org/2022/365">Failing gracefully:
Decryption failures and the Fujisaki–Okamoto transform</a>) combined with straight-line
compressed-oracle online extraction
(Don–Fehr–Majenz–Schaffner, <a href="https://eprint.iacr.org/2021/280">Online-Extractability in
the Quantum Random-Oracle Model</a>) for Xiphos's explicit-reject Closure-FO transform with
Berik U-12 deferred note checks.

## What is here

* **Exact HHM22 / DFMS22 statistical formulas**: `gammaSpreadError`
  (`24 * q_D * (q_G + 2 * q_D) * 2 ^ (-γ / 2) + 4 * q_D * 2 ^ (-γ)`), Zhandry's collision term
  `qromCollBound` (`8 * q ^ 3 / 2 ^ m`, matching `CompressedOracle.qrom_collision_prob_le`), and
  the combined decryption-simulation bound `closureFoSimBound`.
* **Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`)**: `IsFailingPlaintext`,
  non-fabricable break witness `MFfpNgWitness`, quantum adversary `MFfpNgAdversary` (explicitly
  receiving classical `ivk_c` and all `M` diversified public keys `{pk^X_{d_j}}` with
  superposition access to `H_FO`), and `mFfpNgAdvantage` with non-vacuity theorems
  (`mFfpNgAdvantage_eq_zero_of_correct`, `mFfpNgAdvantage_eq_one_of_always_failing`).
* **Omitted-`pkh_d` soundness and compressed-DB simulator**: `foEncRel` (with fiber-size bound
  `foEncRel_fiber_card_le` under injective `H_pk` and `γ`-spread encryption), straight-line
  disturbance bound `qrom_fo_extract_disturbance_error_bound` (invoking
  `CompressedOracle.online_extract_error_bound`), computable secret-free simulator
  `simDecapU12FromDB` (zero access to `s`), non-fabricable break data `QromClosureFoBreak`,
  computable reduction `closureFoSimReduction`, and `closure_fo_hss_omits_pkh_binding` proving
  explicitly why omitting `pkh_d` from `H_ss(m || cth)` stays QROM-IND-CCA secure whenever `H_ct`
  and `H_pk` are collision-free.
* **Explicit-Reject Closure-FO Decryption-Simulation Theorem (`qrom_closure_fo_sim_prob_le`)**:
  combines Zhandry's `qrom_collision_prob_le` on `H_ct` and `H_pk`, `M-FFP-NG`, key-independent
  error `ε_{δ_ik}`, `γ`-spread error `ε_γ(q_D, q_FO, γ)`, and AEAD integrity `aeadForge` to bound
  the real-vs-simulated decryption-oracle gap across `q_D` classical `O_Dec^{U12}` queries.

## Scope and modeling boundary

* **Proved directly in the finite-dimensional Hilbert-space kernel:** compressed-oracle
  purification equivalence (`CompressedOracle`), exact Zhandry `8 * q ^ 3 / 2 ^ m` collision
  bounds on `H_ct` and `H_pk` (`qrom_hct_collision_prob_le`, `qrom_hpk_collision_prob_le`),
  single-step DFMS22 extraction disturbance on `foEncRel`
  (`qrom_fo_extract_disturbance_error_bound`), `mFfpNgAdvantage` non-vacuity
  (`mFfpNgAdvantage_eq_zero_of_correct`, `mFfpNgAdvantage_eq_one_of_always_failing`), deterministic
  Closure-FO + omitted-`pkh_d` binding (`closureFoSimReduction`,
  `closure_fo_hss_omits_pkh_binding`), and the three-stage hybrid triangle inequality
  (`qrom_closure_fo_sim_prob_le`).
* **Explicit hybrid-step fields in `QromClosureFoHybrid` (not derived from an interactive
  multi-oracle quantum state machine in Lean):** `hCollStep` projects the interactive adversary
  onto `ctCollAlg` and `pkCollAlg` (whose collision probabilities are then discharged directly by
  `qrom_collision_prob_le`); `hExtStep` states the multi-query (`q_D`-query) DFMS22/HHM22
  `ε_ik + ε_γ(q_D, q_FO, γ) + aeadForge` bound; and `hFfpStep` states the multi-query HHM22
  `2 * (q_D + 1) * Adv^{M-FFP-NG}` bound.
* **Residual assumptions:** computational hardness of `M-FFP-NG`, key-independent `ε_{δ_ik}`,
  Kopis `γ`-spreadness, and AEAD integrity remain explicit residual terms.
-/

namespace Xiphos.QROM

open Finset Xiphos.Security

/-! ## HHM22 / DFMS22 `γ`-spread and Zhandry collision error formulas -/

/-- Exact HHM22 / DFMS22 ciphertext `γ`-spreadness error term for `qD` classical decryption
queries and `qG` quantum queries to the FO randomness oracle `H_FO`:
`ε_γ(qD, qG, γ) = 24 * qD * (qG + 2 * qD) * 2 ^ (-γ / 2) + 4 * qD * 2 ^ (-γ)`.
Writing `2 ^ (-γ / 2)` as `(Real.sqrt ((2 : ℝ) ^ γ))⁻¹` avoids `Real.rpow` while matching
`2 ^ (-k)` identically at every even `γ = 2 * k`. -/
noncomputable def gammaSpreadError (qD qG γ : ℕ) : ℝ :=
  24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ +
    4 * (qD : ℝ) * ((2 : ℝ) ^ γ)⁻¹

/-- `gammaSpreadError` is always nonnegative. -/
theorem gammaSpreadError_nonneg (qD qG γ : ℕ) : 0 ≤ gammaSpreadError qD qG γ := by
  unfold gammaSpreadError
  positivity

/-- Exact simplification of `Real.sqrt ((2 : ℝ) ^ (2 * k))` to `(2 : ℝ) ^ k`. -/
theorem sqrt_two_pow_two_mul (k : ℕ) : Real.sqrt ((2 : ℝ) ^ (2 * k)) = (2 : ℝ) ^ k := by
  have hsq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
    rw [← pow_mul, mul_comm]
  rw [← hsq, Real.sqrt_sq (by positivity)]

/-- Exact evaluation of `gammaSpreadError` at any even spread parameter `γ = 2 * k`:
`24 * qD * (qG + 2 * qD) * (2 ^ k)⁻¹ + 4 * qD * (2 ^ (2 * k))⁻¹`. -/
theorem gammaSpreadError_even (qD qG k : ℕ) :
    gammaSpreadError qD qG (2 * k) =
      24 * (qD : ℝ) * ((qG : ℝ) + 2 * (qD : ℝ)) * ((2 : ℝ) ^ k)⁻¹ +
        4 * (qD : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  unfold gammaSpreadError
  rw [sqrt_two_pow_two_mul]

/-- `gammaSpreadError` is antitone in the ciphertext spread parameter `γ`. -/
theorem gammaSpreadError_anti_gamma {qD qG γ₁ γ₂ : ℕ} (hγ : γ₁ ≤ γ₂) :
    gammaSpreadError qD qG γ₂ ≤ gammaSpreadError qD qG γ₁ := by
  unfold gammaSpreadError
  have hpow : (2 : ℝ) ^ γ₁ ≤ (2 : ℝ) ^ γ₂ :=
    pow_le_pow_right₀ (by norm_num) hγ
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ γ₁ := by positivity
  have hsqrt : Real.sqrt ((2 : ℝ) ^ γ₁) ≤ Real.sqrt ((2 : ℝ) ^ γ₂) :=
    Real.sqrt_le_sqrt hpow
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ γ₁) := Real.sqrt_pos.mpr hpos1
  have hinv_sqrt : (Real.sqrt ((2 : ℝ) ^ γ₂))⁻¹ ≤ (Real.sqrt ((2 : ℝ) ^ γ₁))⁻¹ :=
    inv_anti₀ hsqrt_pos hsqrt
  have hinv_pow : ((2 : ℝ) ^ γ₂)⁻¹ ≤ ((2 : ℝ) ^ γ₁)⁻¹ :=
    inv_anti₀ hpos1 hpow
  gcongr

/-- `gammaSpreadError` is monotone in both query budgets `qD` and `qG`. -/
theorem gammaSpreadError_mono_queries {qD₁ qD₂ qG₁ qG₂ γ : ℕ}
    (hD : qD₁ ≤ qD₂) (hG : qG₁ ≤ qG₂) :
    gammaSpreadError qD₁ qG₁ γ ≤ gammaSpreadError qD₂ qG₂ γ := by
  unfold gammaSpreadError
  have hD' : (qD₁ : ℝ) ≤ (qD₂ : ℝ) := Nat.cast_le.mpr hD
  have hG' : (qG₁ : ℝ) ≤ (qG₂ : ℝ) := Nat.cast_le.mpr hG
  gcongr

/-- Zhandry's quantum random-oracle collision probability bound `8 * q ^ 3 / 2 ^ m`, matching the
exact constant proved in `CompressedOracle.qrom_collision_prob_le`. -/
noncomputable def qromCollBound (q m : ℕ) : ℝ :=
  8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ)

/-- `qromCollBound` is always nonnegative. -/
theorem qromCollBound_nonneg (q m : ℕ) : 0 ≤ qromCollBound q m := by
  unfold qromCollBound
  positivity

/-- `qromCollBound` is monotone in the query count `q`. -/
theorem qromCollBound_mono {q₁ q₂ m : ℕ} (hq : q₁ ≤ q₂) :
    qromCollBound q₁ m ≤ qromCollBound q₂ m := by
  unfold qromCollBound
  have hq' : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr hq
  gcongr

/-- Combined HHM22 + DFMS22 explicit-reject Closure-FO decryption-simulation error bound,
explicitly separating computational `M-FFP-NG` from key-independent `ε_{δ_ik}`, ciphertext
`γ`-spreadness `ε_γ`, Zhandry `H_ct` and `H_pk` collision bounds, and AEAD forgery `aeadForge`. -/
noncomputable def closureFoSimBound (qD qFO qCt qPk m γ : ℕ)
    (advFfpNg ε_ik aeadForge : ℝ) : ℝ :=
  2 * ((qD : ℝ) + 1) * advFfpNg + ε_ik + gammaSpreadError qD qFO γ +
    qromCollBound qCt m + qromCollBound qPk m + aeadForge

/-! ## Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`) -/

/-- Predicate asserting that `(j, msg)` is a concrete failing plaintext for the *given* secret
vector `s`, diversified public keys `pubKeys`, public-key hashes `pubPkh`, and FO randomness map
`hFO`: `PkeDecrypt s (PkeEncrypt (hFO (msg, pubPkh j)) (pubKeys j).2 msg) ≠ msg`. -/
def IsFailingPlaintext {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) : Prop :=
  alg.pkeDecrypt s (alg.pkeEncrypt (hFO (msg, pubPkh j)) (pubKeys j).2 msg) ≠ msg

/-- Decidability of `IsFailingPlaintext`, inherited from `DecidableEq T.Msg`. -/
instance instDecidableIsFailingPlaintext {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand) (j : Fin M) (msg : T.Msg) :
    Decidable (IsFailingPlaintext alg s pubKeys pubPkh hFO j msg) := by
  letI : DecidableEq T.Msg := T.decEqMsg
  unfold IsFailingPlaintext
  exact inferInstance

/-- Non-fabricable witness for the Multi-Key Non-Generic Find-Failing-Plaintext (`M-FFP-NG`)
problem: a concrete diversifier index `idx` and message `msg` that actually trigger a decryption
failure under the given secret key `s` and oracle `hFO`. -/
structure MFfpNgWitness {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand) where
  /-- Index of the diversified public key `pk^X_{d_idx}` witnessing the failure. -/
  idx : Fin M
  /-- Plaintext message `m` whose FO re-encryption fails decryption under `s`. -/
  msg : T.Msg
  /-- Certificate that `(idx, msg)` fails PKE decryption under `s` and `hFO`. -/
  fails : IsFailingPlaintext alg s pubKeys pubPkh hFO idx msg

/-- Non-fabricability check: for a perfectly correct PKE on secret `s`, no witness can inhabit
`MFfpNgWitness`. -/
theorem MFfpNgWitness.isEmpty_of_perfect_correctness {T : XiphosTypes} {M : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → T.FoRand)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    IsEmpty (MFfpNgWitness alg s pubKeys pubPkh hFO) :=
  ⟨fun w => w.fails (hcorr (hFO (w.msg, pubPkh w.idx)) (pubKeys w.idx).2 w.msg)⟩

/-- Orthogonal projector onto workspace states whose extracted output `(j, msg)` is a concrete
failing plaintext for `(s, pubKeys, pubPkh, hFO)`. -/
def ffpOutputProj {T : XiphosTypes} {M m : ℕ} {Z : Type*}
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → BitVec m) (extractOutput : Z → Fin M × T.Msg) :
    QState ((T.Msg × T.PkHash) × BitVec m × Z) →ₗ[ℂ]
      QState ((T.Msg × T.PkHash) × BitVec m × Z) :=
  letI : DecidableEq T.Msg := T.decEqMsg
  coordProj {t : (T.Msg × T.PkHash) × BitVec m × Z |
    let out := extractOutput t.2.2
    IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) out.1 out.2}

/-- `ffpOutputProj` is an orthogonal projector. -/
theorem ffpOutputProj_isProj {T : XiphosTypes} {M m : ℕ} {Z : Type*}
    [Fintype Z] (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (hFO : T.Msg × T.PkHash → BitVec m) (extractOutput : Z → Fin M × T.Msg) :
    IsProj (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO extractOutput) := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  unfold ffpOutputProj
  exact coordProj_isProj _

/-- A `q`-query quantum `M-FFP-NG` adversary: given all `M` diversified public keys `pubKeys` and
the classical incoming viewing key `ivk_c`, it runs a `q`-query quantum algorithm against `H_FO`
and extracts a candidate failing pair `(j, msg)` from its workspace register `Z`. -/
structure MFfpNgAdversary (T : XiphosTypes) (M m : ℕ) (Z : Type*) [Fintype Z] (q : ℕ) where
  /-- Quantum algorithm instantiated on the published keys `pubKeys` and classical `ivk_c`. -/
  algOf : (Fin M → T.Div × T.Pk) → T.ClassicalIvk →
    @QAlg (T.Msg × T.PkHash) (BitVec m) Z
      (@instFintypeProd T.Msg T.PkHash T.fintypeMsg T.fintypePkHash)
      (instFintypeBitVec m) _ q
  /-- Deterministic classical output map reading `(j, msg)` from the final workspace register. -/
  extractOutput : Z → Fin M × T.Msg

/-- Winning probability of an `M-FFP-NG` adversary `A` on a fixed secret `s` and published key
tuple `(pubKeys, pubPkh, ivkC)`, averaged uniformly over all random oracles
`hFO : T.Msg × T.PkHash → BitVec m`. -/
noncomputable def mFfpNgAdvantage {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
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
theorem mFfpNgAdvantage_nonneg {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q) :
    0 ≤ mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold mFfpNgAdvantage
  refine div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)

/-- `mFfpNgAdvantage` is at most `1`. -/
theorem mFfpNgAdvantage_le_one {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q) :
    mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold mFfpNgAdvantage
  have hcard_pos : (0 : ℝ) < (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
    rw [Fintype.card_fun, card_bitVec]
    positivity
  rw [div_le_one hcard_pos]
  calc
    ∑ hFO : T.Msg × T.PkHash → BitVec m,
        measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
          (runQAlgBitVec (A.algOf pubKeys ivkC) hFO)
        ≤ ∑ _hFO : T.Msg × T.PkHash → BitVec m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun hFO _ => ?_
          refine measProb_le_one (ffpOutputProj_isProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput) ?_
          rw [norm_runQAlgBitVec]
    _ = (Fintype.card (T.Msg × T.PkHash → BitVec m) : ℝ) := by
          simp [Finset.sum_const]

/-- **Sanity check (perfect correctness implies zero `M-FFP-NG` advantage).** If the PKE never
fails decryption under `s`, every quantum `M-FFP-NG` adversary achieves advantage exactly `0`. -/
theorem mFfpNgAdvantage_eq_zero_of_correct {T : XiphosTypes} {M m q : ℕ} {Z : Type*} [Fintype Z]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (A : MFfpNgAdversary T M m Z q)
    (hcorr : ∀ r pk msg, alg.pkeDecrypt s (alg.pkeEncrypt r pk msg) = msg) :
    mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 0 := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  unfold mFfpNgAdvantage
  have hzero : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 0 := by
    intro hFO
    unfold measProb
    have hp : ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 0 := by
      ext t
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 then
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO t else 0) = 0
      have hnf : ¬ IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x))
          (A.extractOutput t.2.2).1 (A.extractOutput t.2.2).2 :=
        fun h => h (hcorr _ _ _)
      simp [hnf]
    rw [hp, norm_zero, zero_pow (by norm_num)]
  simp [hzero]

/-- **Non-vacuity witness for `M-FFP-NG`.** Whenever some pair `(j₀, m₀)` fails decryption for
every FO randomness value `r`, the trivial 0-query quantum adversary outputting `(j₀, m₀)`
achieves `mFfpNgAdvantage = 1`. -/
theorem mFfpNgAdvantage_eq_one_of_always_failing {T : XiphosTypes} {M m : ℕ}
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (j₀ : Fin M) (m₀ : T.Msg)
    (hfail : ∀ r : T.FoRand, alg.pkeDecrypt s (alg.pkeEncrypt r (pubKeys j₀).2 m₀) ≠ m₀) :
    ∃ A : MFfpNgAdversary T M m Unit 0,
      mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC A = 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let A : MFfpNgAdversary T M m Unit 0 :=
    { algOf := fun _ _ => QAlg.trivial (m₀, pubPkh j₀) (0 : BitVec m) () 0
      extractOutput := fun _ => (j₀, m₀) }
  refine ⟨A, ?_⟩
  unfold mFfpNgAdvantage
  have hone : ∀ hFO : T.Msg × T.PkHash → BitVec m,
      measProb (ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput)
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) = 1 := by
    intro hFO
    unfold measProb
    have hfix : ffpOutputProj alg toFoRand s pubKeys pubPkh hFO A.extractOutput
        (runQAlgBitVec (A.algOf pubKeys ivkC) hFO) =
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO := by
      ext t
      change (if IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ then
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO t else 0) =
        runQAlgBitVec (A.algOf pubKeys ivkC) hFO t
      have hf : IsFailingPlaintext alg s pubKeys pubPkh (fun x => toFoRand (hFO x)) j₀ m₀ :=
        hfail _
      simp [hf]
    rw [hfix, norm_runQAlgBitVec, one_pow]
  simp [hone, Finset.sum_const]

/-! ## Compressed-DB FO encryption relation and DFMS22 straight-line extraction -/

/-- Compressed-database relation characterizing an `H_FO` entry `(m, pkh) ↦ r` that re-encrypts
under some published key `(d_j, pk_j)` (with `pubPkh j = pkh`) to target ciphertext `ct`. -/
def foEncRel {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct) :
    (T.Msg × T.PkHash) → BitVec m → Prop :=
  fun x r => ∃ j : Fin M, x.2 = pubPkh j ∧ alg.pkeEncrypt (toFoRand r) (pubKeys j).2 x.1 = ct

/-- Decidability of `foEncRel`, inherited from `DecidableEq T.PkHash` and `DecidableEq T.Ct`. -/
instance instDecidableRelFoEncRel {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct) :
    DecidableRel (foEncRel alg toFoRand pubKeys pubPkh ct) := fun _ _ => by
  letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : DecidableEq T.Ct := T.decEqCt
  unfold foEncRel
  exact Fintype.decidableExistsFintype

/-- **Fiber-size bound for `foEncRel` under `H_pk` injectivity and `γ`-spreadness.** When
`pubPkh` is injective (no `H_pk` collision across the `M` published keys) and every `(pk, m, ct)`
has at most `Γ` preimage bitvectors `r : BitVec m`, every fiber of `foEncRel` has cardinality at
most `Γ`. -/
theorem foEncRel_fiber_card_le {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash) (ct : T.Ct)
    (hinjPkh : Function.Injective pubPkh) (Γ : ℕ)
    (hspread : ∀ (pk : T.Pk) (msg : T.Msg) (c : T.Ct),
      (Finset.univ.filter fun r : BitVec m => alg.pkeEncrypt (toFoRand r) pk msg = c).card ≤ Γ)
    (x : T.Msg × T.PkHash) :
    (Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x)).card ≤ Γ := by
  by_cases hex : ∃ j : Fin M, x.2 = pubPkh j
  · rcases hex with ⟨j, hj⟩
    have hsub :
        Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x) ⊆
          Finset.univ.filter fun r : BitVec m =>
            alg.pkeEncrypt (toFoRand r) (pubKeys j).2 x.1 = ct := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, foEncRel] at hr ⊢
      rcases hr with ⟨j', hj', hct⟩
      have hjeq : j' = j := hinjPkh (hj'.symm.trans hj)
      rwa [hjeq] at hct
    exact (Finset.card_le_card hsub).trans (hspread (pubKeys j).2 x.1 ct)
  · have hemp : Finset.univ.filter (foEncRel alg toFoRand pubKeys pubPkh ct x) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        foEncRel]
      rintro ⟨j, hj, _⟩
      exact hex ⟨j, hj⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le Γ

/-- **DFMS22 single-step straight-line extraction disturbance on `H_FO`.** Measuring the compressed
`H_FO` database projector `dbRelProj (foEncRel ... ct)` immediately before a `q₂`-query suffix
`compSuffixOp step` disturbs any final measurement `P` by at most `8 * q₂ * 2 ^ (-γ / 2)` when
`pubPkh` is injective and Kopis encryption is `γ`-spread (`Γ / 2 ^ m ≤ 2 ^ (-γ)`). Connects
directly to `CompressedOracle.online_extract_error_bound`. -/
theorem qrom_fo_extract_disturbance_error_bound {T : XiphosTypes} {M m q₂ γ : ℕ} {Z : Type*}
    [Fintype Z] (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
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
  let _ : Fintype T.Msg := T.fintypeMsg
  let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  dsimp only
  have hfib := foEncRel_fiber_card_le alg toFoRand pubKeys pubPkh ct hinjPkh Γ hspread
  have hbase := online_extract_error_bound step hstep
    (foEncRel alg toFoRand pubKeys pubPkh ct) Γ hfib hP hψ
  have hsqrt : Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) ≤ (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by
    calc
      Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ))
          ≤ Real.sqrt (((2 : ℝ) ^ γ)⁻¹) := Real.sqrt_le_sqrt hγ
      _ = (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := Real.sqrt_inv ((2 : ℝ) ^ γ)
  calc
    |measProb (liftAdvOp P) (compSuffixOp step ψ) -
      (measProb (liftAdvOp P) (compSuffixOp step (dbRelProj (foEncRel alg toFoRand pubKeys pubPkh ct) ψ)) +
       measProb (liftAdvOp P) (compSuffixOp step (ψ - dbRelProj (foEncRel alg toFoRand pubKeys pubPkh ct) ψ)))|
        ≤ 8 * (q₂ : ℝ) * Real.sqrt ((Γ : ℝ) / (2 ^ m : ℝ)) := hbase
    _ ≤ 8 * (q₂ : ℝ) * (Real.sqrt ((2 : ℝ) ^ γ))⁻¹ := by gcongr

/-! ## Secret-free compressed-DB simulator and omitted-`pkh_d` soundness -/

/-- Scan a list of published indices for a key `pubKeys j` whose recorded `H_FO` entry
`D_FO (msg, O .H_pk (pubKeys j).2) = some r` re-encrypts `msg` to `q.ctX` and passes Stage-1 AEAD
decryption with matching diversifier `(pubKeys j).1`. Takes **zero access to `s`**. -/
def matchDbKey? {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (q : DecapQuery T) (msg : T.Msg) : List (Fin M) → Option (Fin M × T.Plaintext)
  | [] => none
  | j :: rest =>
    letI : DecidableEq T.Ct := T.decEqCt
    letI : DecidableEq T.Div := T.decEqDiv
    let (dJ, pkJ) := pubKeys j
    let pkhJ := O .H_pk pkJ
    match D_FO (msg, pkhJ) with
    | none => matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest
    | some rBits =>
      if alg.pkeEncrypt (toFoRand rBits) pkJ msg = q.ctX then
        let cth := O .H_ct q.ctX
        let ssX := O .H_ss (msg, cth)
        let ecdhSS := alg.kaAgree ivkC q.epk
        let kEnc := O .H_KDF (ecdhSS, q.epk, ssX)
        match alg.aeadDecrypt kEnc q.aeadCt with
        | some pt =>
          if alg.extractDiv pt = dJ then some (j, pt)
          else matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest
        | none => matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest
      else matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg rest

/-- Soundness of `matchDbKey?`: any returned `(j, pt)` comes from a populated `D_FO` entry
matching `q.ctX`, Stage-1 AEAD decryption, and diversifier `(pubKeys j).1`. -/
theorem matchDbKey_some {T : XiphosTypes} {M m : ℕ} {alg : XiphosAlg T}
    {toFoRand : BitVec m → T.FoRand}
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
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Div := T.decEqDiv
  induction js with
  | nil => simp [matchDbKey?] at h
  | cons j₀ rest ih =>
    simp only [matchDbKey?] at h
    cases hd : D_FO (msg, O .H_pk (pubKeys j₀).2) with
    | none =>
      rw [hd] at h
      obtain ⟨hmem, rBits, hr, hct, haead, hdiv⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, rBits, hr, hct, haead, hdiv⟩
    | some rBits =>
      rw [hd] at h
      dsimp only at h
      by_cases hct : alg.pkeEncrypt (toFoRand rBits) (pubKeys j₀).2 msg = q.ctX
      · rw [ite_eq_left hct] at h
        rcases Option.eq_none_or_eq_some (alg.aeadDecrypt
            (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt) with
            haead | ⟨pt₀, haead⟩
        · rw [haead] at h
          dsimp only at h
          obtain ⟨hmem, r', hr', hct', ha', hdiv'⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hmem, r', hr', hct', ha', hdiv'⟩
        · rw [haead] at h
          dsimp only at h
          by_cases hdiv : alg.extractDiv pt₀ = (pubKeys j₀).1
          · rw [ite_eq_left hdiv] at h
            cases h
            exact ⟨List.mem_cons_self, rBits, hd, hct, haead, hdiv⟩
          · rw [ite_eq_right hdiv] at h
            obtain ⟨hmem, r', hr', hct', ha', hdiv'⟩ := ih h
            exact ⟨List.mem_cons_of_mem _ hmem, r', hr', hct', ha', hdiv'⟩
      · rw [ite_eq_right hct] at h
        obtain ⟨hmem, r', hr', hct', ha', hdiv'⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hmem, r', hr', hct', ha', hdiv'⟩

/-- Completeness of `matchDbKey?`: if it returns `none`, no `j ∈ js` has a populated `D_FO` entry
satisfying all Stage-1 checks for `msg`. -/
theorem matchDbKey_none {T : XiphosTypes} {M m : ℕ} {alg : XiphosAlg T}
    {toFoRand : BitVec m → T.FoRand}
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
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Div := T.decEqDiv
  induction js with
  | nil => intro j hj; cases hj
  | cons j₀ rest ih =>
    intro j hj rBits pt hd hct haead hdiv
    simp only [matchDbKey?] at h
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [hd] at h
      dsimp only at h
      rw [ite_eq_left hct, haead] at h
      dsimp only at h
      rw [ite_eq_left hdiv] at h
      cases h
    · cases hd₀ : D_FO (msg, O .H_pk (pubKeys j₀).2) with
      | none =>
        rw [hd₀] at h
        exact ih h j hj' rBits pt hd hct haead hdiv
      | some r₀ =>
        rw [hd₀] at h
        dsimp only at h
        by_cases hct₀ : alg.pkeEncrypt (toFoRand r₀) (pubKeys j₀).2 msg = q.ctX
        · rw [ite_eq_left hct₀] at h
          cases ha₀ : alg.aeadDecrypt
              (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt with
          | none =>
            rw [ha₀] at h
            exact ih h j hj' rBits pt hd hct haead hdiv
          | some pt₀ =>
            rw [ha₀] at h
            dsimp only at h
            by_cases hdiv₀ : alg.extractDiv pt₀ = (pubKeys j₀).1
            · rw [ite_eq_left hdiv₀] at h; cases h
            · rw [ite_eq_right hdiv₀] at h
              exact ih h j hj' rBits pt hd hct haead hdiv
        · rw [ite_eq_right hct₀] at h
          exact ih h j hj' rBits pt hd hct haead hdiv

/-- Scan a candidate message list extracted from the compressed `H_FO` database `D_FO` for a
matching Stage-1 decryption candidate. Takes **zero access to `s`**. -/
def findDbCandidate? {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (q : DecapQuery T) : List T.Msg → Option (Fin M × T.Msg × T.Plaintext)
  | [] => none
  | msg :: rest =>
    match matchDbKey? alg toFoRand pubKeys ivkC O D_FO q msg (List.finRange M) with
    | some (j, pt) => some (j, msg, pt)
    | none => findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q rest

/-- Soundness of `findDbCandidate?`. -/
theorem findDbCandidate_some {T : XiphosTypes} {M m : ℕ} {alg : XiphosAlg T}
    {toFoRand : BitVec m → T.FoRand}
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
      rw [hm] at h
      obtain ⟨j₀, pt₀⟩ := jp
      cases h
      obtain ⟨-, rBits, hd, hct, haead, hdiv⟩ := matchDbKey_some hm
      exact ⟨List.mem_cons_self, rBits, hd, hct, haead, hdiv⟩
    | none =>
      rw [hm] at h
      obtain ⟨hmem, rBits, hd, hct, haead, hdiv⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hmem, rBits, hd, hct, haead, hdiv⟩

/-- Completeness of `findDbCandidate?`. -/
theorem findDbCandidate_none {T : XiphosTypes} {M m : ℕ} {alg : XiphosAlg T}
    {toFoRand : BitVec m → T.FoRand}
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
  | nil => intro _ _ _ _ hmem; cases hmem
  | cons m₀ rest ih =>
    intro j msg rBits pt hmem hd hct haead hdiv
    simp only [findDbCandidate?] at h
    cases hm : matchDbKey? alg toFoRand pubKeys ivkC O D_FO q m₀ (List.finRange M) with
    | some jp => rw [hm] at h; cases h
    | none =>
      rw [hm] at h
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact matchDbKey_none hm j (List.mem_finRange j) rBits pt hd hct haead hdiv
      · exact ih h j msg rBits pt hmem' hd hct haead hdiv

/-- **Secret-free QROM compressed-database U-12 decryption simulator (`simDecapU12FromDB`).**
Simulates all three U-12 outcomes (`botStage1`, `botStage2`, `note`) using ONLY `pubKeys`,
classical `ivk_c`, and the compressed `H_FO` database `D_FO` (with candidate messages `msgs`) —
**zero access to the Xiphos secret vector `s`**. -/
def simDecapU12FromDB {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (msgs : List T.Msg) (q : DecapQuery T) : U12Outcome T.Note :=
  match findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | none => .botStage1
  | some (_, _, pt) =>
    match alg.checkNote ivkC q.epk pt with
    | none => .botStage2
    | some n => .note n

/-- Non-fabricable break data certifying any discrepancy between real `O_Dec^{U12}` (using `s`)
and the secret-free compressed-database simulator `simDecapU12FromDB` on a query `q`. -/
inductive QromClosureFoBreak {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk) (ivkC : T.ClassicalIvk)
    (O : (xiphosOracleSpec T).Tables) (D_FO : DB (T.Msg × T.PkHash) m)
    (msgs : List T.Msg) (q : DecapQuery T) where
  /-- Concrete `M-FFP-NG` decryption-failure witness found in `D_FO`. -/
  | ffpWitness (w : MFfpNgWitness alg s pubKeys (fun j => O .H_pk (pubKeys j).2) (O .H_FO))
  /-- Valid ciphertext for a published key `(d_j, pk_j)` whose `(m, pkh_j)` was not recorded in
  `D_FO` (or not in `msgs`), bounded by DFMS22 extraction + `γ`-spreadness. -/
  | unextractedValidCt (j : Fin M) (msg : T.Msg) (pt : T.Plaintext)
      (hm : msg = alg.pkeDecrypt s q.ctX)
      (haead : alg.aeadDecrypt
        (O .H_KDF (alg.kaAgree ivkC q.epk, q.epk, O .H_ss (msg, O .H_ct q.ctX))) q.aeadCt =
        some pt)
      (hdiv : alg.extractDiv pt = (pubKeys j).1)
      (hreenc : alg.pkeEncrypt (O .H_FO (msg, O .H_pk (pubKeys j).2)) (pubKeys j).2 msg = q.ctX)
      (hmissing : D_FO (msg, O .H_pk (pubKeys j).2) = none ∨ msg ∉ msgs)
  /-- Stage-1 AEAD decryption and FO re-encryption succeeded on an unpublished diversifier `d`,
  bounded by AEAD integrity / unqueried key-derivation hardness. -/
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

/-- Computable helper searching `js` for an index `j` with `(pubKeys j).1 = d`. -/
def findDivIndex? {T : XiphosTypes} {M : ℕ} (pubKeys : Fin M → T.Div × T.Pk) (d : T.Div) :
    List (Fin M) → Option { j : Fin M // (pubKeys j).1 = d }
  | [] => none
  | j :: rest =>
    letI : DecidableEq T.Div := T.decEqDiv
    if h : (pubKeys j).1 = d then some ⟨j, h⟩ else findDivIndex? pubKeys d rest

/-- Completeness of `findDivIndex?`: returning `none` rules out every `j ∈ js`. -/
theorem findDivIndex_none {T : XiphosTypes} {M : ℕ} {pubKeys : Fin M → T.Div × T.Pk}
    {d : T.Div} {js : List (Fin M)} (h : findDivIndex? pubKeys d js = none) :
    ∀ j ∈ js, (pubKeys j).1 ≠ d := by
  let _ : DecidableEq T.Div := T.decEqDiv
  induction js with
  | nil => intro j hj; cases hj
  | cons j₀ rest ih =>
    intro j hj
    simp only [findDivIndex?] at h
    by_cases heq : (pubKeys j₀).1 = d
    · rw [dite_eq_left heq] at h; cases h
    · rw [dite_eq_right heq] at h
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq
      · exact ih h j hj'

/-- **Computable QROM Closure-FO decryption-simulation reduction.** Whenever real `O_Dec^{U12}`
disagrees with the secret-free compressed-database simulator `simDecapU12FromDB` (given database
consistency `hcons` on populated entries of `D_FO`), computably extracts a concrete
`QromClosureFoBreak` (either an `M-FFP-NG` witness, an unextracted valid ciphertext, or an
unpublished-diversifier AEAD forgery). -/
def closureFoSimReduction {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables)
    (D_FO : DB (T.Msg × T.PkHash) m)
    (hcons : ∀ x rBits, D_FO x = some rBits → toFoRand rBits = O .H_FO x)
    (msgs : List T.Msg) (q : DecapQuery T)
    (hne : decapU12With alg s rhoOf ivkC O q ≠
      simDecapU12FromDB alg toFoRand pubKeys ivkC O D_FO msgs q) :
    QromClosureFoBreak alg s rhoOf pubKeys ivkC O D_FO msgs q :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.Ct := T.decEqCt
  match hcand : findDbCandidate? alg toFoRand pubKeys ivkC O D_FO q msgs with
  | some (j, mSim, ptSim) =>
    let hinfo := findDbCandidate_some hcand
    let haead := hinfo.2
    -- If `pkeDecrypt s q.ctX = mSim`, real and simulated outcomes coincide identically,
    -- so any disagreement yields a concrete `MFfpNgWitness` at `(j, mSim)`.
    have hfail : IsFailingPlaintext alg s pubKeys (fun k => O .H_pk (pubKeys k).2) (O .H_FO) j mSim := by
      rcases haead with ⟨rBits, hd, hct, ha, hdiv⟩
      have hr : toFoRand rBits = O .H_FO (mSim, O .H_pk (pubKeys j).2) := hcons _ _ hd
      rw [hr] at hct
      intro hrec
      apply hne
      have hm : alg.pkeDecrypt s q.ctX = mSim := by rw [← hct]; exact hrec
      have hpk : alg.derivePk s (rhoOf (alg.extractDiv ptSim)) = (pubKeys j).2 := by
        rw [hdiv, ← hpub j]
      dsimp only [decapU12With, simDecapU12FromDB]
      rw [hcand, hm, ha]
      dsimp only
      rw [hpk, hct, ite_eq_left rfl]
      rfl
    .ffpWitness ⟨j, mSim, hfail⟩
  | none =>
    let mReal := alg.pkeDecrypt s q.ctX
    let cth := O .H_ct q.ctX
    let ssReal := O .H_ss (mReal, cth)
    let ecdhSS := alg.kaAgree ivkC q.epk
    let kReal := O .H_KDF (ecdhSS, q.epk, ssReal)
    match haead : alg.aeadDecrypt kReal q.aeadCt with
    | none =>
      False.elim (hne (by
        simp [decapU12With, simDecapU12FromDB, hcand, mReal, cth, ssReal, ecdhSS, kReal, haead]))
    | some ptReal =>
      let dReal := alg.extractDiv ptReal
      let pkReal := alg.derivePk s (rhoOf dReal)
      let pkhReal := O .H_pk pkReal
      have hreenc : alg.pkeEncrypt (O .H_FO (mReal, pkhReal)) pkReal mReal = q.ctX := by
        by_contra hctne
        apply hne
        have hne' : q.ctX ≠ alg.pkeEncrypt (O .H_FO (mReal, pkhReal)) pkReal mReal := Ne.symm hctne
        simp [decapU12With, simDecapU12FromDB, hcand, mReal, cth, ssReal, ecdhSS, kReal, haead,
          dReal, pkReal, pkhReal, hne']
      match hdiv : findDivIndex? pubKeys dReal (List.finRange M) with
      | none =>
        .unpublishedDivForge dReal mReal ptReal rfl haead rfl hreenc
          (fun j => findDivIndex_none hdiv j (List.mem_finRange j))
      | some ⟨j, hj⟩ =>
        have hpkj : (pubKeys j).2 = pkReal := by rw [hpub j, hj]
        have hreenc' : alg.pkeEncrypt (O .H_FO (mReal, O .H_pk (pubKeys j).2)) (pubKeys j).2 mReal =
            q.ctX := by
          simpa only [hpkj] using hreenc
        if hmem : mReal ∈ msgs then
          match hd : D_FO (mReal, O .H_pk (pubKeys j).2) with
          | none =>
            .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inl hd)
          | some rBits =>
            False.elim <| by
              have hr : toFoRand rBits = O .H_FO (mReal, O .H_pk (pubKeys j).2) := hcons _ _ hd
              exact findDbCandidate_none hcand j mReal rBits ptReal hmem hd (hr.symm ▸ hreenc')
                haead hj.symm
        else
          .unextractedValidCt j mReal ptReal rfl haead hj.symm hreenc' (Or.inr hmem)

/-- **Why omitting `pkh_d` from `H_ss(m || cth)` stays QROM-IND-CCA secure.**
Even though Xiphos computes `ss_X = H_ss(m, H_ct(ct_X))` without hashing `pkh_d` into `H_ss`:
1. Collision-free `H_ct` (`hctInj`) separates every non-challenge decryption query `q.ctX ≠ ctChallenge`
   from the challenge input `(msgChallenge, H_ct(ctChallenge))` at `H_ss`, even if `msg = msgChallenge`.
2. Collision-free `H_pk` (`hpkInj`) together with distinct published keys (`hinjPk`) makes
   `j ↦ O .H_pk (pubKeys j).2` injective, directly discharging `foEncRel_fiber_card_le`'s `hinjPkh`.
3. Whenever no `QromClosureFoBreak` occurs, real `O_Dec^{U12}` and the secret-free compressed-DB
   simulator `simDecapU12FromDB` agree on all three U-12 outcomes (`botStage1`, `botStage2`,
   `note`). -/
theorem closure_fo_hss_omits_pkh_binding {T : XiphosTypes} {M m : ℕ} (alg : XiphosAlg T)
    (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (rhoOf : T.Div → T.Seed)
    (pubKeys : Fin M → T.Div × T.Pk)
    (hpub : ∀ j : Fin M, (pubKeys j).2 = alg.derivePk s (rhoOf (pubKeys j).1))
    (hinjPk : Function.Injective (fun j : Fin M => (pubKeys j).2))
    (ivkC : T.ClassicalIvk) (O : (xiphosOracleSpec T).Tables)
    (D_FO : DB (T.Msg × T.PkHash) m)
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
  refine ⟨?_, ?_, ?_⟩
  · intro msg heq
    exact hctNe (hctInj q.ctX ctChallenge (congrArg Prod.snd heq))
  · intro j₁ j₂ heq
    exact hinjPk (hpkInj (pubKeys j₁).2 (pubKeys j₂).2 heq)
  · by_contra hne
    exact hnoBreak.false
      (closureFoSimReduction alg toFoRand s rhoOf pubKeys hpub ivkC O D_FO hcons msgs q hne)

/-! ## HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption-Simulation Theorem -/

/-- Zhandry `H_ct` collision bound specialized from `CompressedOracle.qrom_collision_prob_le` to a
`qCt`-query quantum algorithm accessing `H_ct : T.Ct → BitVec m`. -/
theorem qrom_hct_collision_prob_le {T : XiphosTypes} {m qCt : ℕ} {Z : Type*}
    [Fintype T.Ct] [Fintype Z] (A_ct : QAlg T.Ct (BitVec m) Z qCt) :
    letI : DecidableEq T.Ct := T.decEqCt
    measProb dbCollisionProj (runCompAlg A_ct) ≤ qromCollBound qCt m := by
  let _ : DecidableEq T.Ct := T.decEqCt
  exact qrom_collision_prob_le A_ct

/-- Zhandry `H_pk` collision bound specialized from `CompressedOracle.qrom_collision_prob_le` to a
`qPk`-query quantum algorithm accessing `H_pk : T.Pk → BitVec m`. -/
theorem qrom_hpk_collision_prob_le {T : XiphosTypes} {m qPk : ℕ} {Z : Type*}
    [Fintype T.Pk] [Fintype Z] (A_pk : QAlg T.Pk (BitVec m) Z qPk) :
    letI : DecidableEq T.Pk := T.decEqPk
    measProb dbCollisionProj (runCompAlg A_pk) ≤ qromCollBound qPk m := by
  let _ : DecidableEq T.Pk := T.decEqPk
  exact qrom_collision_prob_le A_pk

/-- Named hybrid-chain decomposition for the HHM22 + DFMS22 explicit-reject Closure-FO decryption
simulation of a quantum adversary making `qD` classical `O_Dec^{U12}` queries and `(qFO, qCt, qPk)`
superposition queries to `(H_FO, H_ct, H_pk)` while holding classical `ivk_c` and all `M`
diversified public keys `{pk^X_{d_j}}`.

Each intermediate hybrid probability is recorded explicitly:
* `probReal`: acceptance probability with real `O_Dec^{U12}` using `s`.
* `probNoColl`: after aborting on `H_ct` or `H_pk` collisions in the compressed databases.
* `probExt`: after switching to straight-line `D_FO` extraction (incurring `γ`-spread disturbance
  `ε_γ`, key-independent error `ε_{δ_ik}`, and AEAD forgery `aeadForge`).
* `probSim`: after dropping `pkeDecrypt s` via the `M-FFP-NG` reduction across `qD + 1` points
  (completely secret-free: zero access to `s`). -/
structure QromClosureFoHybrid {T : XiphosTypes} {M m qD qFO qCt qPk : ℕ}
    {Z_ffp Z_ct Z_pk : Type*} [Fintype T.Ct] [Fintype T.Pk]
    [Fintype Z_ffp] [Fintype Z_ct] [Fintype Z_pk]
    (alg : XiphosAlg T) (toFoRand : BitVec m → T.FoRand)
    (s : T.SecretVec) (pubKeys : Fin M → T.Div × T.Pk) (pubPkh : Fin M → T.PkHash)
    (ivkC : T.ClassicalIvk) (γ : ℕ) (ε_ik aeadForge : ℝ) where
  /-- Acceptance probability in the real QROM game (real `O_Dec^{U12}` using `s`). -/
  probReal : ℝ
  /-- Acceptance probability after excluding `H_ct` and `H_pk` collisions. -/
  probNoColl : ℝ
  /-- Acceptance probability after compressed-database online extraction on `H_FO`. -/
  probExt : ℝ
  /-- Acceptance probability in the secret-free simulated game (zero access to `s`). -/
  probSim : ℝ
  /-- `H_ct` collision-finding `QAlg` projection induced by the interactive adversary. -/
  ctCollAlg : QAlg T.Ct (BitVec m) Z_ct qCt
  /-- `H_pk` collision-finding `QAlg` projection induced by the interactive adversary. -/
  pkCollAlg : QAlg T.Pk (BitVec m) Z_pk qPk
  /-- `M-FFP-NG` adversary extracted from real-vs-simulated decryption discrepancies. -/
  ffpAdv : MFfpNgAdversary T M m Z_ffp qFO
  /-- Hybrid 1 (collision exclusion): bounded by the compressed-database collision probabilities of
  `ctCollAlg` and `pkCollAlg`. -/
  hCollStep :
    |probReal - probNoColl| ≤
      @measProb (T.Ct × BitVec m × Z_ct × DB T.Ct m) _
        (@dbCollisionProj T.Ct Z_ct _ T.decEqCt m)
        (@runCompAlg T.Ct Z_ct _ T.decEqCt _ m qCt ctCollAlg) +
      @measProb (T.Pk × BitVec m × Z_pk × DB T.Pk m) _
        (@dbCollisionProj T.Pk Z_pk _ T.decEqPk m)
        (@runCompAlg T.Pk Z_pk _ T.decEqPk _ m qPk pkCollAlg)
  /-- Hybrid 2 (DFMS22 compressed extraction + `γ`-spread + key-independent error + AEAD). -/
  hExtStep :
    |probNoColl - probExt| ≤ ε_ik + gammaSpreadError qD qFO γ + aeadForge
  /-- Hybrid 3 (HHM22 non-generic decryption-failure replacement across `qD` queries + final
  check): bounded by `2 * (qD + 1) * Adv^{M-FFP-NG}`. -/
  hFfpStep :
    |probExt - probSim| ≤
      2 * ((qD : ℝ) + 1) * mFfpNgAdvantage alg toFoRand s pubKeys pubPkh ivkC ffpAdv

/-- **HHM22 + DFMS22 Explicit-Reject Closure-FO Decryption-Simulation Theorem.**
Bounds the real-vs-simulated `O_Dec^{U12}` distinguishing gap for a QROM adversary with classical
`ivk_c` and `qD` decryption queries by:
`2 * (qD + 1) * Adv^{M-FFP-NG} + ε_{δ_ik} + ε_γ(qD, qFO, γ) + 8 * qCt ^ 3 / 2 ^ m + 8 * qPk ^ 3 / 2 ^ m + aeadForge`,
discharging the `H_ct` and `H_pk` collision terms directly via `CompressedOracle.qrom_collision_prob_le`. -/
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
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.Pk := T.decEqPk
  have hCt : measProb dbCollisionProj (runCompAlg H.ctCollAlg) ≤ qromCollBound qCt m :=
    qrom_hct_collision_prob_le H.ctCollAlg
  have hPk : measProb dbCollisionProj (runCompAlg H.pkCollAlg) ≤ qromCollBound qPk m :=
    qrom_hpk_collision_prob_le H.pkCollAlg
  have h1 : |H.probReal - H.probNoColl| ≤ qromCollBound qCt m + qromCollBound qPk m :=
    H.hCollStep.trans (add_le_add hCt hPk)
  have htri : |H.probReal - H.probSim| ≤
      |H.probReal - H.probNoColl| + |H.probNoColl - H.probExt| + |H.probExt - H.probSim| := by
    have h12 : |H.probReal - H.probExt| ≤
        |H.probReal - H.probNoColl| + |H.probNoColl - H.probExt| := by
      have heq : H.probReal - H.probExt = (H.probReal - H.probNoColl) + (H.probNoColl - H.probExt) := by
        ring
      rw [heq]
      exact abs_add_le _ _
    have h23 : |H.probReal - H.probSim| ≤
        |H.probReal - H.probExt| + |H.probExt - H.probSim| := by
      have heq : H.probReal - H.probSim = (H.probReal - H.probExt) + (H.probExt - H.probSim) := by
        ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  unfold closureFoSimBound
  linarith [H.hExtStep, H.hFfpStep]

end Xiphos.QROM
