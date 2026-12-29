module

public import Xiphos.QROM.HonestExperiment
public import Xiphos.QROM.MixedCompressed
public import Xiphos.QROM.LocalValidation
public import Xiphos.QROM.CandidateExtraction
public import Xiphos.QROM.FailureReduction
public import Xiphos.QROM.FailingGracefully
public import Xiphos.QROM.UnpublishedAndIntegrity
public import Xiphos.QROM.LiveCapstone
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Implicit `H_q(ct)` QROM Reduction for Multi-Key Xiphos with Berik U-12

Redesigns the live QROM IND-CCA2 + U-12 reduction using the SXY18/JZCWM18 implicit-`H_q(ct)`
change of variables (`hSsOfQ`) paired with a secret-free, `msgEnum`-free decryption simulator
(`implicitHqRecordedOracle`) that reads only the compressed `H_FO` database `D_FO`, eliminating
`liveSimOracleFull`, `hMsgComplete`, `hMatchCap`, `εTable13`, `εTable32`, and `LiveHop12Witness`.

## Contents
* **Change of variables `hSsOfQ`**: defines `firstGoodPublishedIdx`, `hSsSlot`, and `hSsOfQ`,
  proving unconditional injectivity (`hSsSlot_injective`) and exact uniformity preservation
  (`hSsOfQ_uniform_eq`) even across multi-key cross-collisions, `H_pk`/`H_ct` collisions, and
  partial PKE decryption failures.
* **Secret-free implicit-`H_q(ct)` simulator**: defines `implicitHqRecordedOracle`, which derives
  `ssX := H_q(q.ctX)`, decrypts the AEAD ciphertext, checks the recovered diversifier against
  `cfg.diversifiers`, and validates `q.ctX` strictly against recorded entries of `D_FO`.
* **Local decompression hit and collision bounds**: proves reusable `stdDecomp` bounds for
  single-coordinate subset hits (`norm_sq_subsetProjAtDB_decompAllOnDB_le`,
  `norm_sq_subsetProjAtDB_decompExceptLift_le`) and distinct-pair output equality
  (`norm_sq_eq_coord_decompAllOnDB_le`) directly from `LocalValidation` and `CompressedOracle`.
-/

namespace Xiphos.QROM

open Finset Xiphos.Oracle Xiphos.Security
open scoped ENNReal InnerProductSpace

attribute [local instance] instFintypeDecapQueryLocal instFintypeU12OutcomeLocal

/-! ## Section 1: Exact `hSsOfQ` change of variables (unconditional injectivity) -/

section HSsOfQ

variable {T : XiphosTypes} {M m : ℕ}

/-- Re-encrypted ciphertext for published key `j` and message `msg` under `hPk` and `hFO`. -/
def pubCtAt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (j : Fin M) (msg : T.Msg) : T.Ct :=
  let pkJ := pubKeys j
  let rJ := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk pkJ)))
  cfg.alg.pkeEncrypt rJ pkJ msg

/-- First published key index `j` whose re-encryption of `msg` decrypts back to `msg` under
`smp.secretVec` and hashes to `cth` under `hCt`. -/
def firstGoodPublishedIdx (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (msg : T.Msg) (cth : T.CtHash) : Option (Fin M) :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.CtHash := T.decEqCtHash
  (List.finRange M).find? fun j =>
    let ctJ := pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg
    decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = msg ∧
      cfg.codec.toCtHashEquiv (hCt ctJ) = cth)

/-- When `firstGoodPublishedIdx` returns `some j`, its ciphertext `ct_j` decrypts to `msg` and
hashes to `cth`. -/
theorem firstGoodPublishedIdx_spec (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    {msg : T.Msg} {cth : T.CtHash} {j : Fin M}
    (h : firstGoodPublishedIdx cfg smp hCt hPk hFO msg cth = some j) :
    let ctJ := pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg
    cfg.alg.pkeDecrypt smp.secretVec ctJ = msg ∧
      cfg.codec.toCtHashEquiv (hCt ctJ) = cth := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  have hp := List.find?_some h
  simpa using hp

/-- If any published index `j` has `ct_j` decrypting to `msg` and hashing to `cth`, then
`firstGoodPublishedIdx` returns `some j'` for some valid index `j'`. -/
theorem firstGoodPublishedIdx_isSome_of_exists (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    {msg : T.Msg} {cth : T.CtHash} {j : Fin M}
    (hdec : cfg.alg.pkeDecrypt smp.secretVec
      (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg) = msg)
    (hcth : cfg.codec.toCtHashEquiv
      (hCt (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg)) = cth) :
    ∃ j' : Fin M, firstGoodPublishedIdx cfg smp hCt hPk hFO msg cth = some j' := by
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  cases hf : firstGoodPublishedIdx cfg smp hCt hPk hFO msg cth with
  | some j' => exact ⟨j', rfl⟩
  | none =>
    have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
    exact absurd (decide_eq_true ⟨hdec, hcth⟩) hnone

/-- Slot map routing `(msg, cth)` to `Sum.inl ct_j` when `firstGoodPublishedIdx` returns `some j`,
and to the fresh fallback slot `Sum.inr (msg, cth)` otherwise. -/
def hSsSlot (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (p : T.Msg × T.CtHash) : T.Ct ⊕ (T.Msg × T.CtHash) :=
  match firstGoodPublishedIdx cfg smp hCt hPk hFO p.1 p.2 with
  | some j => Sum.inl (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j p.1)
  | none => Sum.inr p

/-- **Unconditional injectivity of `hSsSlot`.** Even under multi-key cross-collisions (`j₁ ≠ j₂`),
`H_pk`/`H_ct` collisions, or partial decryption failures, the winning ciphertext `ct_j` determines
both `msg = pkeDecrypt s ct_j` and `cth = toCtHash (hCt ct_j)`. -/
theorem hSsSlot_injective (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) :
    Function.Injective (hSsSlot cfg smp hCt hPk hFO) := by
  intro p₁ p₂ heq
  unfold hSsSlot at heq
  cases h1 : firstGoodPublishedIdx cfg smp hCt hPk hFO p₁.1 p₁.2 with
  | none =>
    cases h2 : firstGoodPublishedIdx cfg smp hCt hPk hFO p₂.1 p₂.2 with
    | none => simpa [h1, h2] using heq
    | some j₂ => simp [h1, h2] at heq
  | some j₁ =>
    cases h2 : firstGoodPublishedIdx cfg smp hCt hPk hFO p₂.1 p₂.2 with
    | none => simp [h1, h2] at heq
    | some j₂ =>
      simp only [h1, h2, Sum.inl.injEq] at heq
      have hs1 := firstGoodPublishedIdx_spec cfg smp hCt hPk hFO h1
      have hs2 := firstGoodPublishedIdx_spec cfg smp hCt hPk hFO h2
      dsimp only at hs1 hs2
      exact Prod.ext (hs1.1.symm.trans ((congrArg (cfg.alg.pkeDecrypt smp.secretVec) heq).trans hs2.1))
        (hs1.2.symm.trans ((congrArg (fun ct => cfg.codec.toCtHashEquiv (hCt ct)) heq).trans hs2.2))

/-- Implicit-`H_q` shared-secret table: maps `(msg, cth)` to `hQ ct_j` when
`firstGoodPublishedIdx` returns `some j`, and to the fallback table `hSs (msg, cth)` otherwise. -/
def hSsOfQ (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) : LiveSsTbl T m :=
  fun p => Sum.elim hQ hSs (hSsSlot cfg smp hCt hPk hFO p)

/-- Evaluating `hSsOfQ` when `firstGoodPublishedIdx` returns `some j` yields `hQ ct_j`. -/
@[simp] theorem hSsOfQ_of_some (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) {p : T.Msg × T.CtHash} {j : Fin M}
    (h : firstGoodPublishedIdx cfg smp hCt hPk hFO p.1 p.2 = some j) :
    hSsOfQ cfg smp hCt hPk hFO hSs hQ p =
      hQ (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j p.1) := by
  simp [hSsOfQ, hSsSlot, h]

/-- Evaluating `hSsOfQ` when `firstGoodPublishedIdx` returns `none` yields `hSs p`. -/
@[simp] theorem hSsOfQ_of_none (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) {p : T.Msg × T.CtHash}
    (h : firstGoodPublishedIdx cfg smp hCt hPk hFO p.1 p.2 = none) :
    hSsOfQ cfg smp hCt hPk hFO hSs hQ p = hSs p := by
  simp [hSsOfQ, hSsSlot, h]

/-- First published index `j` (secret-free) whose re-encryption of `msg` hashes to `cth`. -/
def firstPublishedIdx (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (msg : T.Msg) (cth : T.CtHash) : Option (Fin M) :=
  letI : DecidableEq T.CtHash := T.decEqCtHash
  (List.finRange M).find? fun j =>
    decide (cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pubKeys hPk hFO j msg)) = cth)

/-- Secret-free implicit-`H_q` shared-secret table using `firstPublishedIdx`. -/
def hSsOfQNoDecrypt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) : LiveSsTbl T m :=
  fun p => match firstPublishedIdx cfg pubKeys hCt hPk hFO p.1 p.2 with
    | some j => hQ (pubCtAt cfg pubKeys hPk hFO j p.1)
    | none => hSs p

/-- Secret-free recorded implicit-`H_q` index searching only recorded `D_FO` and `D_ct` entries. -/
def firstPublishedIdxRec (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (dCt : DB T.Ct m) (hPk : T.Pk → BitVec m) (dFO : DB (T.Msg × T.PkHash) m)
    (msg : T.Msg) (cth : T.CtHash) : Option (Fin M) :=
  letI : DecidableEq T.CtHash := T.decEqCtHash
  (List.finRange M).find? fun j =>
    match dFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
    | none => false
    | some rBits =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) msg
      match dCt ctJ with
      | none => false
      | some cthBits => decide (cfg.codec.toCtHashEquiv cthBits = cth)

/-- Secret-free recorded implicit-`H_q` shared-secret table reading only `dFO` and `dCt`. -/
def hSsOfQRec (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (dCt : DB T.Ct m) (hPk : T.Pk → BitVec m) (dFO : DB (T.Msg × T.PkHash) m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) : LiveSsTbl T m :=
  fun p => match firstPublishedIdxRec cfg pubKeys dCt hPk dFO p.1 p.2 with
    | some j =>
      match dFO (p.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) with
      | some rBits =>
        hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) p.1)
      | none => hSs p
    | none => hSs p

/-- **Exact pushforward of `uniform (α → γ) × uniform (β → γ)` to `uniform (α ⊕ β → γ)`.** -/
private theorem uniform_prod_sum_elim_eq {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [Nonempty γ] :
    ((uniform (α → γ)).bind fun f => (uniform (β → γ)).map fun g => Sum.elim f g) =
      uniform (α ⊕ β → γ) := by
  let e : (α → γ) × (β → γ) ≃ (α ⊕ β → γ) :=
    { toFun := fun p => Sum.elim p.1 p.2
      invFun := fun h => (h ∘ Sum.inl, h ∘ Sum.inr)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
      right_inv := fun h => funext fun x => by cases x <;> rfl }
  ext h; rw [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single (h ∘ Sum.inl)]
  · rw [PMF.map_apply, tsum_eq_single (h ∘ Sum.inr)]
    · have heq : h = Sum.elim (h ∘ Sum.inl) (h ∘ Sum.inr) := (e.right_inv h).symm
      rw [ite_eq_left heq, uniform_apply, uniform_apply, uniform_apply,
        Fintype.card_congr e.symm, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    · intro g hg
      have hne : h ≠ Sum.elim (h ∘ Sum.inl) g := fun he =>
        hg (funext fun b => by simpa using congrFun he.symm (Sum.inr b))
      simp [hne]
  · intro f _ hf
    have h0 : ((uniform (β → γ)).map fun g => Sum.elim f g) h = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun g _ => ?_
      have hne : h ≠ Sum.elim f g := fun he =>
        hf (funext fun a => by simpa using congrFun he.symm (Sum.inl a))
      simp [hne]
    simp [h0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Pushing `uniform (α → γ)` along precomposition with an injective map `idx : ι → α` yields
`uniform (ι → γ)`. -/
private theorem uniform_map_precomp_injective {ι α γ : Type*}
    [Fintype ι] [Fintype α] [Fintype γ] [DecidableEq ι] [DecidableEq α] [DecidableEq γ]
    [Nonempty γ] {idx : ι → α} (hidx : Function.Injective idx) :
    (uniform (α → γ)).map (fun f => f ∘ idx) = uniform (ι → γ) := by
  have hreg := restrict_injective_isRegularMap (β := γ) hidx
  ext h; rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ f : α → γ, if f ∘ idx = h then uniform (α → γ) f else 0) =
      (Fintype.card ({a : α // a ∉ Set.range idx} → γ) : ℝ≥0∞) *
        (Fintype.card (α → γ) : ℝ≥0∞)⁻¹ := by
    simp_rw [uniform_apply]
    rw [← Finset.sum_filter, Finset.sum_const,
      show (Finset.univ.filter fun f : α → γ => f ∘ idx = h) =
        Finset.univ.filter fun f : α → γ => (fun j => f (idx j)) = h from rfl,
      hreg.2 h, nsmul_eq_mul]
  have hcard : (Fintype.card (α → γ) : ℝ≥0∞) =
      (Fintype.card ({a : α // a ∉ Set.range idx} → γ) : ℝ≥0∞) * (Fintype.card (ι → γ) : ℝ≥0∞) := by
    exact_mod_cast hreg.card_eq_mul
  have hne0 : (Fintype.card ({a : α // a ∉ Set.range idx} → γ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnetop : (Fintype.card ({a : α // a ∉ Set.range idx} → γ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  calc (∑ f : α → γ, @ite ℝ≥0∞ (h = f ∘ idx) (Classical.propDecidable _)
          (uniform (α → γ) f) 0)
      = ∑ f : α → γ, if f ∘ idx = h then uniform (α → γ) f else 0 :=
          Finset.sum_congr rfl fun f _ => by
            by_cases e : f ∘ idx = h
            · simp [e]
            · simp [e, Ne.symm e]
    _ = _ := hsum
    _ = (Fintype.card ({a : α // a ∉ Set.range idx} → γ) : ℝ≥0∞) *
          ((Fintype.card ({a : α // a ∉ Set.range idx} → γ) : ℝ≥0∞)⁻¹ *
            (Fintype.card (ι → γ) : ℝ≥0∞)⁻¹) := by
          rw [hcard, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop)]
    _ = uniform (ι → γ) h := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul, uniform_apply]

/-- **Exact `hSsOfQ` change-of-variables law (zero loss, zero DFR, zero `M = 1` assumption).**
For every fixed `(smp, hCt, hPk, hFO)`, pushing `uniform (T.Ct → BitVec m) × uniform (LiveSsTbl T m)`
along `hSsOfQ` produces `uniform (LiveSsTbl T m)` identically. -/
theorem hSsOfQ_uniform_eq [Fintype T.Ct]
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.CtHash := T.fintypeCtHash
    ((uniform (T.Ct → BitVec m)).bind fun hQ =>
      (uniform (LiveSsTbl T m)).map fun hSs => hSsOfQ cfg smp hCt hPk hFO hSs hQ) =
      uniform (LiveSsTbl T m) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.CtHash := T.decEqCtHash
  let _ : DecidableEq T.Ct := T.decEqCt
  have hcomp :
      ((uniform (T.Ct → BitVec m)).bind fun hQ =>
        (uniform (LiveSsTbl T m)).map fun hSs => hSsOfQ cfg smp hCt hPk hFO hSs hQ) =
      ((uniform (T.Ct → BitVec m)).bind fun hQ =>
        (uniform (LiveSsTbl T m)).map fun hSs => Sum.elim hQ hSs).map
          (fun f => f ∘ hSsSlot cfg smp hCt hPk hFO) := by
    rw [PMF.map_bind]
    refine congrArg ((uniform (T.Ct → BitVec m)).bind ·) (funext fun hQ => ?_)
    rw [PMF.map_comp]; rfl
  rw [hcomp, uniform_prod_sum_elim_eq,
    uniform_map_precomp_injective (hSsSlot_injective cfg smp hCt hPk hFO)]

/-- Averaging form of `hSsOfQ_uniform_eq`: for any real function `F : LiveSsTbl T m → ℝ`,
averaging `F ∘ hSsOfQ` over `(hQ, hSs)` equals averaging `F` over `hSs`. -/
theorem avg_hSsOfQ_eq [Fintype T.Ct]
    (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (F : LiveSsTbl T m → ℝ) :
    letI : Fintype T.Msg := T.fintypeMsg
    letI : Fintype T.CtHash := T.fintypeCtHash
    (∑ hQ : T.Ct → BitVec m,
      (∑ hSs : LiveSsTbl T m, F (hSsOfQ cfg smp hCt hPk hFO hSs hQ)) /
        (Fintype.card (LiveSsTbl T m) : ℝ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) =
      (∑ hSs : LiveSsTbl T m, F hSs) / (Fintype.card (LiveSsTbl T m) : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.CtHash := T.fintypeCtHash
  let _ : DecidableEq T.Msg := T.decEqMsg; let _ : DecidableEq T.CtHash := T.decEqCtHash
  let _ : DecidableEq T.Ct := T.decEqCt
  have hlaw := hSsOfQ_uniform_eq cfg smp hCt hPk hFO
  have hsum : ∀ (h : LiveSsTbl T m → ℝ),
      ∑' f : LiveSsTbl T m,
        (((uniform (T.Ct → BitVec m)).bind fun hQ =>
          (uniform (LiveSsTbl T m)).map fun hSs => hSsOfQ cfg smp hCt hPk hFO hSs hQ) f).toReal *
          h f =
      ∑' f : LiveSsTbl T m, (uniform (LiveSsTbl T m) f).toReal * h f := fun h =>
    tsum_congr fun f => by rw [hlaw]
  have hrhs : ∑' f : LiveSsTbl T m, (uniform (LiveSsTbl T m) f).toReal * F f =
      (∑ f : LiveSsTbl T m, F f) / (Fintype.card (LiveSsTbl T m) : ℝ) := by
    rw [tsum_fintype]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum,
      inv_mul_eq_div]
  have hlhs : ∑' f : LiveSsTbl T m,
        (((uniform (T.Ct → BitVec m)).bind fun hQ =>
          (uniform (LiveSsTbl T m)).map fun hSs => hSsOfQ cfg smp hCt hPk hFO hSs hQ) f).toReal *
          F f =
      (∑ hQ : T.Ct → BitVec m,
        (∑ hSs : LiveSsTbl T m, F (hSsOfQ cfg smp hCt hPk hFO hSs hQ)) /
          (Fintype.card (LiveSsTbl T m) : ℝ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) := by
    rw [tsum_fintype]
    have hpt : ∀ f : LiveSsTbl T m,
        (((uniform (T.Ct → BitVec m)).bind fun hQ =>
          (uniform (LiveSsTbl T m)).map fun hSs => hSsOfQ cfg smp hCt hPk hFO hSs hQ) f).toReal =
        (∑ hQ : T.Ct → BitVec m, ∑ hSs : LiveSsTbl T m,
          if f = hSsOfQ cfg smp hCt hPk hFO hSs hQ then (1 : ℝ) else 0) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (LiveSsTbl T m) : ℝ)) := fun f => by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ f)),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun hQ _ => ?_
      rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun hSs _ => by
          by_cases e : f = hSsOfQ cfg smp hCt hPk hFO hSs hQ <;>
            simp [e, ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)],
        Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun hSs _ => ?_
      by_cases e : f = hSsOfQ cfg smp hCt hPk hFO hSs hQ
      · simp only [e, ↓reduceIte, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div,
          mul_inv_rev, mul_comm]
      · simp [e]
    simp_rw [hpt, div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hswap : ∀ hQ : T.Ct → BitVec m,
        ∑ f : LiveSsTbl T m, ∑ hSs : LiveSsTbl T m,
          (if f = hSsOfQ cfg smp hCt hPk hFO hSs hQ then (1 : ℝ) else 0) * F f =
        ∑ hSs : LiveSsTbl T m, F (hSsOfQ cfg smp hCt hPk hFO hSs hQ) := fun hQ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun hSs _ => ?_
      rw [Finset.sum_eq_single (hSsOfQ cfg smp hCt hPk hFO hSs hQ)]
      · simp
      · intro f _ hf; simp [hf]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hswap, ← Finset.sum_div, div_div, mul_comm (Fintype.card (LiveSsTbl T m) : ℝ)]
  rw [← hlhs, hsum F, hrhs]

end HSsOfQ

/-! ## Section 2: Secret-free implicit-`H_q(ct)` U-12 oracle (`implicitHqRecordedOracle`) -/

section ImplicitHqOracle

variable {T : XiphosTypes} {M m : ℕ}

/-- Look up the unique index `j : Fin M` with `cfg.diversifiers j = d`, if `d` is published. -/
def findPublishedDivIdx (cfg : HonestQromConfig T M m) (d : T.Div) : Option (Fin M) :=
  letI : DecidableEq T.Div := T.decEqDiv
  (List.finRange M).find? fun j => decide (cfg.diversifiers j = d)

/-- `findPublishedDivIdx cfg d = some j` iff `cfg.diversifiers j = d`. -/
theorem findPublishedDivIdx_eq_some_iff (cfg : HonestQromConfig T M m) (d : T.Div) (j : Fin M) :
    findPublishedDivIdx cfg d = some j ↔ cfg.diversifiers j = d := by
  let _ : DecidableEq T.Div := T.decEqDiv
  constructor
  · intro h; simpa using List.find?_some h
  · intro hd
    cases hf : findPublishedDivIdx cfg d with
    | none =>
      exact absurd (decide_eq_true hd) (List.find?_eq_none.mp hf j (List.mem_finRange j))
    | some j' =>
      have hd' : cfg.diversifiers j' = d := by simpa using List.find?_some hf
      exact congrArg some (cfg.diversifiers_injective (hd'.trans hd.symm))

/-- `findPublishedDivIdx cfg d = none` iff `d ∉ Set.range cfg.diversifiers`. -/
theorem findPublishedDivIdx_eq_none_iff (cfg : HonestQromConfig T M m) (d : T.Div) :
    findPublishedDivIdx cfg d = none ↔ d ∉ Set.range cfg.diversifiers := by
  let _ : DecidableEq T.Div := T.decEqDiv
  constructor
  · rintro h ⟨j, hj⟩
    have := (findPublishedDivIdx_eq_some_iff cfg d j).mpr hj
    rw [h] at this; cases this
  · intro hnot
    cases hf : findPublishedDivIdx cfg d with
    | none => rfl
    | some j => exact absurd ⟨j, (findPublishedDivIdx_eq_some_iff cfg d j).mp hf⟩ hnot

/-- **Secret-free implicit-`H_q(ct)` U-12 decryption oracle (`implicitHqRecordedOracle`).**
Rejects `q.ctX = qStar.ctX`, derives `ssX := toSharedSecret (hQ q.ctX)` and `kEnc` via `hKdf`,
AEAD-decrypts `q.aeadCt`, checks that `extractDiv pt` is published at some index `j`, and accepts
iff there exists a recorded `D_FO (msg, toPkHash (hPk (pubKeys j))) = some rBits` re-encrypting
to `q.ctX`. Takes zero `secretVec`, zero `msgEnum`, and zero `liveSimOracleFull`. -/
noncomputable def implicitHqRecordedOracle (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (dFO : DB (T.Msg × T.PkHash) m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = qStar.ctX then .botStage1
  else
    let ssX := cfg.codec.toSharedSecretEquiv (hQ q.ctX)
    let kEnc := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => .botStage1
      | some j =>
        letI : Decidable (∃ (msg : T.Msg) (rBits : BitVec m),
            dFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = some rBits ∧
            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) msg = q.ctX) :=
          Classical.propDecidable _
        if ∃ (msg : T.Msg) (rBits : BitVec m),
            dFO (msg, cfg.codec.toPkHashEquiv (hPk (pubKeys j))) = some rBits ∧
            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) msg = q.ctX then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- `implicitHqRecordedOracle` always rejects the challenge query itself with `.botStage1`. -/
@[simp] theorem implicitHqRecordedOracle_challenge (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (dFO : DB (T.Msg × T.PkHash) m) :
    implicitHqRecordedOracle cfg pubKeys qStar hQ hPk hKdf dFO qStar = .botStage1 := by
  let _ : DecidableEq T.Ct := T.decEqCt; simp [implicitHqRecordedOracle]

/-- Published-only variant of `decapU12Oracle` rejecting any `d ∉ Set.range cfg.diversifiers`. -/
def decapU12PubOracle (cfg : HonestQromConfig T M m) (smp : HonestSample T m) (b : Bool)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q = smp.challengeQuery cfg b then .botStage1
  else
    let tbl := cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk hFO)
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let cth := tbl .H_ct q.ctX
    let ssX := tbl .H_ss (msg, cth)
    let kEnc := tbl .H_KDF (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX)
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => .botStage1
      | some j =>
        let pkD := (smp.pubKeys cfg j).2
        let rPrime := tbl .H_FO (msg, tbl .H_pk pkD)
        if q.ctX = cfg.alg.pkeEncrypt rPrime pkD msg then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- Implicit-`H_q` decryption oracle using an explicit `ssX` function `ssOfCt`, `hPk`, `hFO`,
and `hKdf`, keeping `pkeDecrypt smp.secretVec` for the FO re-encryption check. -/
def decapU12ValidHqOracle (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (ssOfCt : T.Ct → BitVec m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q = qStar then .botStage1
  else
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let ssX := cfg.codec.toSharedSecretEquiv (ssOfCt q.ctX)
    let kEnc := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => .botStage1
      | some j =>
        let pkD := (smp.pubKeys cfg j).2
        let rPrime := cfg.codec.toFoRandEquiv (hFO (msg, cfg.codec.toPkHashEquiv (hPk pkD)))
        if q.ctX = cfg.alg.pkeEncrypt rPrime pkD msg then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- Exact agreement between `decapU12ValidHqOracle` and `implicitHqRecordedOracle` for `q.ctX ≠ ct*`
whenever `dFO` agrees with `hFO` on every recorded published-key entry, records every matching
`(msg, pkh_j)` entry, and contains no failing `(j, msg', r')` encrypting to `q.ctX`. -/
theorem implicitHqRecordedOracle_eq_validHq_of_good (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (dFO : DB (T.Msg × T.PkHash) m) (q : DecapQuery T) (hne : q.ctX ≠ qStar.ctX)
    (hrec_sound : ∀ (j : Fin M) (msg' : T.Msg) (rBits : BitVec m),
      let pkhJ := cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)
      dFO (msg', pkhJ) = some rBits → rBits = hFO (msg', pkhJ))
    (hrec_match : ∀ j : Fin M,
      let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
      let pkJ := (smp.pubKeys cfg j).2
      let pkhJ := cfg.codec.toPkHashEquiv (hPk pkJ)
      (q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO (msg, pkhJ))) pkJ msg →
        dFO (msg, pkhJ) = some (hFO (msg, pkhJ))))
    (hno_fail : ∀ (j : Fin M) (msg' : T.Msg) (rBits : BitVec m),
      let pkJ := (smp.pubKeys cfg j).2
      dFO (msg', cfg.codec.toPkHashEquiv (hPk pkJ)) = some rBits →
      cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) pkJ msg' = q.ctX →
      cfg.alg.pkeDecrypt smp.secretVec q.ctX = msg') :
    implicitHqRecordedOracle cfg (fun j => (smp.pubKeys cfg j).2) qStar hQ hPk hKdf dFO q =
      decapU12ValidHqOracle cfg smp qStar (programAt qStar.ctX smp.ssStarBits hQ) hPk hFO hKdf q := by
  let _ : DecidableEq T.Ct := T.decEqCt
  have hqne : q ≠ qStar := fun h => hne (congrArg DecapQuery.ctX h)
  simp only [implicitHqRecordedOracle, decapU12ValidHqOracle, hne, hqne, ↓reduceIte,
    programAt_ne hne]
  cases cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
      (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, cfg.codec.toSharedSecretEquiv (hQ q.ctX))))
      q.aeadCt with
  | none => rfl
  | some pt =>
    dsimp only
    cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
    | none => rfl
    | some j =>
      dsimp only
      set msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
      set pkJ := (smp.pubKeys cfg j).2
      set pkhJ := cfg.codec.toPkHashEquiv (hPk pkJ)
      have hiff : (∃ (msg' : T.Msg) (rBits : BitVec m),
          dFO (msg', pkhJ) = some rBits ∧
          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) pkJ msg' = q.ctX) ↔
          q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO (msg, pkhJ))) pkJ msg := by
        constructor
        · rintro ⟨msg', rBits, hd, hct⟩
          have hm : msg = msg' := hno_fail j msg' rBits hd hct
          subst hm
          have hr : rBits = hFO (msg, pkhJ) := hrec_sound j msg rBits hd
          subst hr
          exact hct.symm
        · intro hct
          exact ⟨msg, hFO (msg, pkhJ), hrec_match j hct, hct.symm⟩
      by_cases hc : q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO (msg, pkhJ))) pkJ msg
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

end ImplicitHqOracle

/-! ## Section 3: Reusable `stdDecomp` hit and collision bounds -/

section StdDecompBounds

/-- Local unqueried subset-hit bound: on `|none⟩`, `stdDecompLocal` hits `T` with exact
probability `|T| / 2 ^ m`. -/
theorem norm_sq_subsetProj_stdDecompLocal_none {m : ℕ} (T : Finset (BitVec m))
    {φ : QState (Option (BitVec m))} (hnone : ∀ y : BitVec m, φ (some y) = 0) :
    ‖subsetProj T (stdDecompLocal m φ)‖ ^ 2 = ((T.card : ℝ) / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hns : ‖φ‖ ^ 2 = ‖φ none‖ ^ 2 := by
    rw [QState.norm_sq_eq, Fintype.sum_option]; simp [hnone]
  rw [QState.norm_sq_eq, Fintype.sum_option]
  simp only [subsetProj_apply_none, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    subsetProj_apply_some]
  have ht : ∀ y : BitVec m,
      ‖if y ∈ T then stdDecompLocal m φ (some y) else 0‖ ^ 2 =
        if y ∈ T then (1 / (2 ^ m : ℝ)) * ‖φ none‖ ^ 2 else 0 := fun y => by
    by_cases hy : y ∈ T
    · simp only [hy, ↓reduceIte, stdDecompLocal_apply_some, hnone, Finset.sum_const_zero,
        mul_zero, sub_zero, zero_add, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (sqrt_two_pow_pos m)), div_pow, one_pow,
        Real.sq_sqrt hpos.le]
    · simp [hy]
  simp_rw [ht, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hns]
  ring

/-- Tensor-product decompression on any finite coordinate type `ι` is unitary. -/
private theorem decompTensor_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) :
    let op : QState (ι → Option (BitVec m)) →ₗ[ℂ] QState (ι → Option (BitVec m)) :=
      { toFun := fun v => WithLp.toLp 2 fun r =>
          ∑ r' : ι → Option (BitVec m), (∏ u : ι, stdDecompMat m (r u) (r' u)) * v r'
        map_add' := fun _ _ => by ext _; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by ext _; simp [Finset.mul_sum, mul_left_comm] }
    IsUnitary op := by
  intro op u v
  have hsa : ∀ u v : QState (ι → Option (BitVec m)), ⟪op u, v⟫_ℂ = ⟪u, op v⟫_ℂ := fun u v => by
    simp only [QState.inner_eq_sum]
    change ∑ r, starRingEnd ℂ (∑ r', (∏ x, stdDecompMat m (r x) (r' x)) * u r') * v r =
      ∑ r', starRingEnd ℂ (u r') * ∑ r, (∏ x, stdDecompMat m (r' x) (r x)) * v r
    simp_rw [map_sum, map_mul, map_prod, star_stdDecompMat, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => ?_
    rw [show (∏ x, stdDecompMat m (r x) (r' x)) = ∏ x, stdDecompMat m (r' x) (r x) from
      Finset.prod_congr rfl fun x _ => stdDecompMat_symm m (r x) (r' x)]; ring
  have hinv : ∀ u : QState (ι → Option (BitVec m)), op (op u) = u := fun u => by
    ext r; change ∑ r' : ι → Option (BitVec m), (∏ x, stdDecompMat m (r x) (r' x)) *
        ∑ r'' : ι → Option (BitVec m), (∏ x, stdDecompMat m (r' x) (r'' x)) * u r'' = u r
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hmul : ∀ r'' : ι → Option (BitVec m),
        (∑ r' : ι → Option (BitVec m),
          (∏ x : ι, stdDecompMat m (r x) (r' x)) * (∏ x : ι, stdDecompMat m (r' x) (r'' x))) =
        if r = r'' then (1 : ℂ) else 0 := fun r'' => by
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun x d => stdDecompMat m (r x) d * stdDecompMat m d (r'' x))]
      simp_rw [stdDecompMat_mul_self]
      by_cases h : r = r''
      · subst h; simp
      · rw [ite_eq_right h]; obtain ⟨x, hx⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
    have hterm : ∀ r'' : ι → Option (BitVec m),
        ∑ r' : ι → Option (BitVec m),
          (∏ x : ι, stdDecompMat m (r x) (r' x)) * ((∏ x : ι, stdDecompMat m (r' x) (r'' x)) * u r'') =
        (if r = r'' then (1 : ℂ) else 0) * u r'' := fun r'' => by
      rw [← hmul r'', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single r (fun _ _ h => by simp [h.symm]) (by simp)]; simp
  rw [hsa, hinv]

/-- **Full-decompression dynamic-coordinate subset-hit bound.**
For any state `ψ` on `A × DB X m`, any coordinate selector `coord : A → X`, and any family of
target subsets `T : A → Finset (BitVec m)`,
`‖subsetProjAtDB coord T (decompAllOnDB m ψ)‖² ≤ 2 * ‖P_{isSome (D (coord a))} ψ‖² +
2 * ∑ q, ‖ψ q‖² * (|T q.1| / 2^m)`. -/
theorem norm_sq_subsetProjAtDB_decompAllOnDB_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord : A → X) (T : A → Finset (BitVec m))
    (ψ : QState (A × DB X m)) :
    ‖subsetProjAtDB coord T (decompAllOnDB m ψ)‖ ^ 2 ≤
      2 * ‖coordProj {q : A × DB X m | (q.2 (coord q.1)).isSome} ψ‖ ^ 2 +
        2 * ∑ q : A × DB X m, ‖ψ q‖ ^ 2 * (((T q.1).card : ℝ) / (2 ^ m : ℝ)) := by
  let P_some : QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) :=
    coordProj {q : A × DB X m | (q.2 (coord q.1)).isSome}
  let P_none : QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) :=
    coordProj {q : A × DB X m | q.2 (coord q.1) = none}
  set χ := decompRestDB m coord ψ
  have hχ_split : χ = P_some χ + P_none χ := by
    ext ⟨a, D⟩; change χ (a, D) = P_some χ (a, D) + P_none χ (a, D)
    cases hD : D (coord a) <;> simp [P_some, P_none, coordProj_apply, hD]
  have hdm : ∀ (a : A) (d : Option (BitVec m)) (φ : QState (A × DB X m))
      (D_rest : DBRest X m (coord a)),
      decompRestDB m coord φ (a, dbMerge (coord a) D_rest d) =
        ∑ D'_rest : DBRest X m (coord a),
          (∏ u' : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u') (D'_rest u')) *
            φ (a, dbMerge (coord a) D'_rest d) := fun a d φ D_rest => by
    change ∑ D' : DB X m,
      (if D' (coord a) = dbMerge (coord a) D_rest d (coord a) then
        ∏ u' : {x' : X // x' ≠ coord a}, stdDecompMat m (dbMerge (coord a) D_rest d u'.1) (D' u'.1)
       else 0) * φ (a, D') = _
    simp only [dbMerge_self]
    rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm
      (fun p : DBRest X m (coord a) × Option (BitVec m) =>
        (if p.2 = d then ∏ u' : {x' : X // x' ≠ coord a}, stdDecompMat m (D_rest u') (p.1 u') else 0) *
          φ (a, dbMerge (coord a) p.1 p.2)) _ (fun ⟨r', d'⟩ => by
            simp only [dbSplitEquiv, Equiv.coe_fn_symm_mk, dbMerge_self]
            by_cases hd' : d' = d
            · simp only [hd', ↓reduceIte]
              exact congrArg (· * _) (Finset.prod_congr rfl fun u' _ => by
                rw [dbMerge_ne u'.2, dbMerge_ne u'.2])
            · simp [hd']), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.sum_eq_single d (fun _ _ h => by simp [h]) (by simp)]; simp
  have hsome_norm : ‖P_some χ‖ ^ 2 = ‖P_some ψ‖ ^ 2 := by
    have hrest_u : IsUnitary (decompRestDB m coord) := fun u v => by
      have hsa : ∀ u v : QState (A × DB X m),
          ⟪decompRestDB m coord u, v⟫_ℂ = ⟪u, decompRestDB m coord v⟫_ℂ := fun u v => by
        simp only [QState.inner_eq_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hre : ∀ F : DB X m → ℂ, ∑ D, F D =
            ∑ d : Option (BitVec m), ∑ D_rest : DBRest X m (coord a),
              F (dbMerge (coord a) D_rest d) := fun F =>
          (Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm _ F fun _ => rfl).symm.trans
            (Fintype.sum_prod_type_right _)
        rw [hre, hre]; refine Finset.sum_congr rfl fun d _ => ?_
        simp_rw [hdm a d, map_sum, map_mul, map_prod, star_stdDecompMat, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
        rw [show (∏ u' : {x' : X // x' ≠ coord a}, stdDecompMat m (r₂ u') (r₁ u')) =
          ∏ u' : {x' : X // x' ≠ coord a}, stdDecompMat m (r₁ u') (r₂ u') from
          Finset.prod_congr rfl fun u' _ => stdDecompMat_symm m (r₂ u') (r₁ u')]; ring
      rw [hsa, decompRestDB_apply_self]
    have hcomm : decompRestDB m coord (P_some ψ) = P_some (decompRestDB m coord ψ) := by
      ext ⟨a, D⟩
      change ∑ D' : DB X m,
          (if D' (coord a) = D (coord a) then
            ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1) else 0) *
          (if (D' (coord a)).isSome then ψ (a, D') else 0) =
        if (D (coord a)).isSome then
          ∑ D' : DB X m,
            (if D' (coord a) = D (coord a) then
              ∏ u : {x' : X // x' ≠ coord a}, stdDecompMat m (D u.1) (D' u.1) else 0) * ψ (a, D')
        else 0
      by_cases hs : (D (coord a)).isSome
      · rw [ite_eq_left hs]; refine Finset.sum_congr rfl fun D' _ => ?_
        by_cases heq : D' (coord a) = D (coord a) <;> simp [heq, hs]
      · rw [ite_eq_right hs]; refine Finset.sum_eq_zero fun D' _ => ?_
        by_cases heq : D' (coord a) = D (coord a) <;> simp [heq, hs]
    rw [← hcomm, hrest_u.norm_sq_eq]
  have hnone_bound : ‖subsetProjAtDB coord T (decompAtDB m coord (P_none χ))‖ ^ 2 ≤
      ∑ q : A × DB X m, ‖ψ q‖ ^ 2 * (((T q.1).card : ℝ) / (2 ^ m : ℝ)) := by
    have hsplit : ∀ φ : QState (A × DB X m),
        ‖φ‖ ^ 2 = ∑ a : A, ∑ D_rest : DBRest X m (coord a),
          ‖(WithLp.toLp 2 fun d => φ (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2 := fun φ => by
      rw [QState.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm _ _ fun _ => rfl,
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun D_rest _ =>
        (QState.norm_sq_eq (WithLp.toLp 2 fun d => φ (a, dbMerge (coord a) D_rest d))).symm
    have hfib_eq : ∑ a : A, ∑ D_rest : DBRest X m (coord a),
          ‖(WithLp.toLp 2 fun d =>
            subsetProjAtDB coord T (decompAtDB m coord (P_none χ))
              (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2 =
        ∑ a : A, ((T a).card : ℝ) / (2 ^ m : ℝ) *
          ∑ D_rest : DBRest X m (coord a),
            ‖(WithLp.toLp 2 fun d => P_none χ (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D_rest _ => ?_
        set η : QState (Option (BitVec m)) :=
          WithLp.toLp 2 fun d => P_none χ (a, dbMerge (coord a) D_rest d)
        have hη_eq : (WithLp.toLp 2 fun d =>
            subsetProjAtDB coord T (decompAtDB m coord (P_none χ))
              (a, dbMerge (coord a) D_rest d)) = subsetProj (T a) (stdDecompLocal m η) := by
          ext d
          simp only [subsetProjAtDB, subsetProj, coordProj_apply, Set.mem_ofPred_eq, dbMerge_self,
            decompAtDB_apply, stdDecompLocal_apply, update_dbMerge]
          cases d <;> rfl
        rw [hη_eq]
        exact norm_sq_subsetProj_stdDecompLocal_none (T a) fun y => by
          simp [η, P_none, coordProj_apply, dbMerge_self]
    have hχ_norm_a : ∀ a : A,
        ∑ D_rest : DBRest X m (coord a),
          ‖(WithLp.toLp 2 fun d => P_none χ (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2 ≤
        ∑ D : DB X m, ‖ψ (a, D)‖ ^ 2 := fun a => by
      have h1 : ∑ D_rest : DBRest X m (coord a),
            ‖(WithLp.toLp 2 fun d => P_none χ (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2 ≤
          ∑ D : DB X m, ‖χ (a, D)‖ ^ 2 := by
        rw [← Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm _ _ fun _ => rfl,
          Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun D_rest _ => ?_
        rw [QState.norm_sq_eq]; refine Finset.sum_le_sum fun d _ => ?_
        change ‖if (dbMerge (coord a) D_rest d (coord a)) = none then
          χ (a, dbMerge (coord a) D_rest d) else 0‖ ^ 2 ≤ _
        split_ifs
        · exact le_rfl
        · rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _
      have h2 : ∑ D : DB X m, ‖χ (a, D)‖ ^ 2 = ∑ D : DB X m, ‖ψ (a, D)‖ ^ 2 := by
        have hre : ∀ φ : QState (A × DB X m),
            ∑ D : DB X m, ‖φ (a, D)‖ ^ 2 =
            ∑ d : Option (BitVec m), ∑ D_rest : DBRest X m (coord a),
              ‖φ (a, dbMerge (coord a) D_rest d)‖ ^ 2 := fun φ =>
          (Fintype.sum_equiv (dbSplitEquiv m (coord a)).symm _ _ fun _ => rfl).symm.trans
            (Fintype.sum_prod_type_right _)
        rw [hre χ, hre ψ]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hn := (decompTensor_isUnitary (ι := {x' : X // x' ≠ coord a}) m).norm_sq_eq
          (WithLp.toLp 2 fun D_rest => ψ (a, dbMerge (coord a) D_rest d))
        rw [QState.norm_sq_eq, QState.norm_sq_eq] at hn
        rw [← hn]; refine Finset.sum_congr rfl fun D_rest _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
        exact hdm a d ψ D_rest
      exact h1.trans_eq h2
    rw [hsplit, hfib_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => ?_
    calc ((T a).card : ℝ) / (2 ^ m : ℝ) * ∑ D_rest,
            ‖(WithLp.toLp 2 fun d => P_none χ (a, dbMerge (coord a) D_rest d) : QState _)‖ ^ 2
        ≤ ((T a).card : ℝ) / (2 ^ m : ℝ) * ∑ D : DB X m, ‖ψ (a, D)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hχ_norm_a a)
            (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m))
      _ = ∑ D : DB X m, ‖ψ (a, D)‖ ^ 2 * (((T a).card : ℝ) / (2 ^ m : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [decompAllOnDB_eq_comp m coord ψ, show decompRestDB m coord ψ = χ from rfl, hχ_split,
    map_add, map_add]
  have htri : ∀ u v : QState (A × DB X m), ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    nlinarith [norm_add_le u v, norm_nonneg (u + v), norm_nonneg u, norm_nonneg v,
      sq_nonneg (‖u‖ - ‖v‖)]
  have h1 := ((subsetProjAtDB_isProj coord T).isContraction.comp
    (decompAtDB_isUnitary m coord).isContraction).norm_sq_le (P_some χ)
  change ‖subsetProjAtDB coord T (decompAtDB m coord (P_some χ))‖ ^ 2 ≤ ‖P_some χ‖ ^ 2 at h1
  linarith [htri (subsetProjAtDB coord T (decompAtDB m coord (P_some χ)))
      (subsetProjAtDB coord T (decompAtDB m coord (P_none χ))), hsome_norm, hnone_bound]

private lemma norm_sq_eq_pair_decompLocal2_offdiag_le {m : ℕ}
    (ψ0 : QState (Option (BitVec m) × Option (BitVec m)))
    (hdiag0 : ∀ v : BitVec m, ψ0 (some v, some v) = 0) :
    ∑ v : BitVec m,
      ‖∑ q : Option (BitVec m) × Option (BitVec m),
        stdDecompMat m (some v) q.1 * stdDecompMat m (some v) q.2 * ψ0 q‖ ^ 2 ≤
      (36 / (2 ^ m : ℝ)) * ‖ψ0‖ ^ 2 := by
  set N : ℝ := (2 ^ m : ℝ)
  have hN_pos : 0 < N := by positivity
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  have hstd_ss : ∀ v v' : BitVec m,
      stdDecompMat m (some v) (some v') = (if v = v' then (1 : ℂ) else 0) - ((1 / N : ℝ) : ℂ) :=
    fun v v' => by by_cases h : v = v' <;> simp [stdDecompMat, h, N]
  have hstd_sn : ∀ v : BitVec m,
      stdDecompMat m (some v) none = ((1 / Real.sqrt N : ℝ) : ℂ) :=
    fun _ => by simp [stdDecompMat, N]
  set Bss := ∑ v₁ : BitVec m, ∑ v₂ : BitVec m, ‖ψ0 (some v₁, some v₂)‖ ^ 2
  set Bns := ∑ v₂ : BitVec m, ‖ψ0 (none, some v₂)‖ ^ 2
  set Bsn := ∑ v₁ : BitVec m, ‖ψ0 (some v₁, none)‖ ^ 2
  set Bnn := ‖ψ0 (none, none)‖ ^ 2
  have hnorm_split : ‖ψ0‖ ^ 2 = Bnn + Bns + Bsn + Bss := by
    rw [QState.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option]
    simp_rw [Fintype.sum_option]; rw [Finset.sum_add_distrib]; ring
  have hcs_1 : ∀ f : BitVec m → ℂ, ‖∑ x : BitVec m, f x‖ ^ 2 ≤ N * ∑ x : BitVec m, ‖f x‖ ^ 2 :=
    fun f => by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitVec m))) (f := fun x => ‖f x‖)
      simp only [Finset.card_univ, card_bitVec, Nat.cast_pow, Nat.cast_ofNat] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h
  let Tss : BitVec m → ℂ := fun v =>
    -((1 / N : ℝ) : ℂ) * (∑ v₂ : BitVec m, ψ0 (some v, some v₂)) -
    ((1 / N : ℝ) : ℂ) * (∑ v₁ : BitVec m, ψ0 (some v₁, some v)) +
    ((1 / N : ℝ) : ℂ) ^ 2 * (∑ v₁ : BitVec m, ∑ v₂ : BitVec m, ψ0 (some v₁, some v₂))
  let Tns : BitVec m → ℂ := fun v =>
    ((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (none, some v) -
    ((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) * (∑ v₂ : BitVec m, ψ0 (none, some v₂))
  let Tsn : BitVec m → ℂ := fun v =>
    ((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (some v, none) -
    ((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) * (∑ v₁ : BitVec m, ψ0 (some v₁, none))
  set Tnn : ℂ := ((1 / N : ℝ) : ℂ) * ψ0 (none, none)
  have hexpand : ∀ v : BitVec m,
      ∑ q : Option (BitVec m) × Option (BitVec m),
        stdDecompMat m (some v) q.1 * stdDecompMat m (some v) q.2 * ψ0 q =
      Tss v + Tns v + Tsn v + Tnn := by
    intro v
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    have hnn_term : stdDecompMat m (some v) none * stdDecompMat m (some v) none * ψ0 (none, none) =
        Tnn := by
      rw [hstd_sn v]; simp only [Tnn, ← Complex.ofReal_mul]; congr 2
      rw [one_div_mul_one_div, ← sq, hsqN]
    have hns_exact : ∑ v₂ : BitVec m,
        stdDecompMat m (some v) none * stdDecompMat m (some v) (some v₂) * ψ0 (none, some v₂) =
        Tns v := by
      rw [hstd_sn v]; simp_rw [hstd_ss v, mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single v (fun _ _ h => by simp [Ne.symm h]) (by simp)]; simp
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hsn_exact : ∑ v₁ : BitVec m,
        stdDecompMat m (some v) (some v₁) * stdDecompMat m (some v) none * ψ0 (some v₁, none) =
        Tsn v := by
      simp_rw [hstd_sn v, hstd_ss v, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single v (fun _ _ h => by simp [Ne.symm h]) (by simp)]; simp
      · rw [Finset.mul_sum]
    have hss_exact : ∑ v₁ : BitVec m, ∑ v₂ : BitVec m,
        stdDecompMat m (some v) (some v₁) * stdDecompMat m (some v) (some v₂) *
          ψ0 (some v₁, some v₂) = Tss v := by
      have hstep : ∀ v₁ v₂ : BitVec m,
          stdDecompMat m (some v) (some v₁) * stdDecompMat m (some v) (some v₂) *
            ψ0 (some v₁, some v₂) =
          (if v = v₁ then (1 : ℂ) else 0) * (if v = v₂ then (1 : ℂ) else 0) *
            ψ0 (some v₁, some v₂) -
          ((1 / N : ℝ) : ℂ) * ((if v = v₁ then (1 : ℂ) else 0) * ψ0 (some v₁, some v₂)) -
          ((1 / N : ℝ) : ℂ) * ((if v = v₂ then (1 : ℂ) else 0) * ψ0 (some v₁, some v₂)) +
          ((1 / N : ℝ) : ℂ) ^ 2 * ψ0 (some v₁, some v₂) := fun v₁ v₂ => by
        rw [hstd_ss v v₁, hstd_ss v v₂]; ring
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hd : ∑ v₁ : BitVec m, ∑ v₂ : BitVec m,
          (if v = v₁ then (1 : ℂ) else 0) * (if v = v₂ then (1 : ℂ) else 0) *
            ψ0 (some v₁, some v₂) = 0 := by
        rw [Finset.sum_eq_single v (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]) (by simp)]
        rw [Finset.sum_eq_single v (fun _ _ h => by simp [Ne.symm h]) (by simp)]
        simp [hdiag0 v]
      have hs1 : ∑ v₁ : BitVec m, ∑ v₂ : BitVec m,
          ((1 / N : ℝ) : ℂ) * ((if v = v₁ then (1 : ℂ) else 0) * ψ0 (some v₁, some v₂)) =
          ((1 / N : ℝ) : ℂ) * ∑ v₂ : BitVec m, ψ0 (some v, some v₂) := by
        rw [Finset.sum_eq_single v (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]) (by simp)]
        simp [← Finset.mul_sum]
      have hs2 : ∑ v₁ : BitVec m, ∑ v₂ : BitVec m,
          ((1 / N : ℝ) : ℂ) * ((if v = v₂ then (1 : ℂ) else 0) * ψ0 (some v₁, some v₂)) =
          ((1 / N : ℝ) : ℂ) * ∑ v₁ : BitVec m, ψ0 (some v₁, some v) := by
        simp_rw [← Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_eq_single v (fun _ _ h => by simp [Ne.symm h]) (by simp)]; simp
      have hst : ∑ v₁ : BitVec m, ∑ v₂ : BitVec m, ((1 / N : ℝ) : ℂ) ^ 2 * ψ0 (some v₁, some v₂) =
          ((1 / N : ℝ) : ℂ) ^ 2 * ∑ v₁ : BitVec m, ∑ v₂ : BitVec m, ψ0 (some v₁, some v₂) := by
        simp_rw [← Finset.mul_sum]
      rw [hd, hs1, hs2, hst]; simp only [Tss]; ring
    rw [Fintype.sum_option, hnn_term, hns_exact]
    simp_rw [Fintype.sum_option]
    rw [Finset.sum_add_distrib, hsn_exact, hss_exact]; ring
  have hinvN_norm : ‖((1 / N : ℝ) : ℂ)‖ = 1 / N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos)]
  have hinvSqrtN_norm : ‖((1 / Real.sqrt N : ℝ) : ℂ)‖ = 1 / Real.sqrt N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hN_pos))]
  have hTss_le : ∑ v : BitVec m, ‖Tss v‖ ^ 2 ≤ (9 / N) * Bss := by
    have h3 : ∀ a b c : ℂ, ‖a - b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := fun a b c => by
      have ht1 : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      nlinarith [norm_nonneg (a - b + c), norm_nonneg a, norm_nonneg b, norm_nonneg c,
        sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
    have h1 : ∑ v : BitVec m, ‖-((1 / N : ℝ) : ℂ) * ∑ v₂, ψ0 (some v, some v₂)‖ ^ 2 ≤ (1 / N) * Bss := by
      calc _ = (1 / N) ^ 2 * ∑ v : BitVec m, ‖∑ v₂, ψ0 (some v, some v₂)‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [norm_mul, norm_neg, hinvN_norm, mul_pow]
        _ ≤ (1 / N) ^ 2 * ∑ v : BitVec m, N * ∑ v₂, ‖ψ0 (some v, some v₂)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hcs_1 _) (by positivity)
        _ = (1 / N) * Bss := by rw [← Finset.mul_sum]; field_simp [hN_pos.ne']; rfl
    have h2 : ∑ v : BitVec m, ‖((1 / N : ℝ) : ℂ) * ∑ v₁, ψ0 (some v₁, some v)‖ ^ 2 ≤ (1 / N) * Bss := by
      calc _ = (1 / N) ^ 2 * ∑ v : BitVec m, ‖∑ v₁, ψ0 (some v₁, some v)‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              rw [norm_mul, hinvN_norm, mul_pow]
        _ ≤ (1 / N) ^ 2 * ∑ v : BitVec m, N * ∑ v₁, ‖ψ0 (some v₁, some v)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hcs_1 _) (by positivity)
        _ = (1 / N) * Bss := by
              rw [← Finset.mul_sum, Finset.sum_comm]; field_simp [hN_pos.ne']; rfl
    have h3t : ∑ _v : BitVec m, ‖((1 / N : ℝ) : ℂ) ^ 2 * ∑ v₁, ∑ v₂, ψ0 (some v₁, some v₂)‖ ^ 2 ≤
        (1 / N) * Bss := by
      have htot : ‖∑ v₁ : BitVec m, ∑ v₂ : BitVec m, ψ0 (some v₁, some v₂)‖ ^ 2 ≤ N ^ 2 * Bss := by
        calc _ ≤ N * ∑ v₁ : BitVec m, ‖∑ v₂, ψ0 (some v₁, some v₂)‖ ^ 2 := hcs_1 _
          _ ≤ N * ∑ v₁ : BitVec m, N * ∑ v₂, ‖ψ0 (some v₁, some v₂)‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hcs_1 _) hN_pos.le
          _ = N ^ 2 * Bss := by rw [← Finset.mul_sum]; ring
      simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        norm_mul, norm_pow, hinvN_norm, mul_pow]
      have hcard : ((2 ^ m : ℕ) : ℝ) = N := by simp [N]
      rw [hcard]
      calc N * (((1 / N) ^ 2) ^ 2 * ‖∑ v₁, ∑ v₂, ψ0 (some v₁, some v₂)‖ ^ 2)
          ≤ N * (((1 / N) ^ 2) ^ 2 * (N ^ 2 * Bss)) := by gcongr
        _ = (1 / N) * Bss := by field_simp [hN_pos.ne']
    calc _ ≤ ∑ v : BitVec m, 3 * (‖-((1 / N : ℝ) : ℂ) * ∑ v₂, ψ0 (some v, some v₂)‖ ^ 2 +
            ‖((1 / N : ℝ) : ℂ) * ∑ v₁, ψ0 (some v₁, some v)‖ ^ 2 +
            ‖((1 / N : ℝ) : ℂ) ^ 2 * ∑ v₁, ∑ v₂, ψ0 (some v₁, some v₂)‖ ^ 2) :=
            Finset.sum_le_sum fun v _ => h3 _ _ _
      _ = 3 * (∑ v, ‖-((1 / N : ℝ) : ℂ) * ∑ v₂, ψ0 (some v, some v₂)‖ ^ 2 +
            ∑ v, ‖((1 / N : ℝ) : ℂ) * ∑ v₁, ψ0 (some v₁, some v)‖ ^ 2 +
            ∑ _v : BitVec m, ‖((1 / N : ℝ) : ℂ) ^ 2 * ∑ v₁, ∑ v₂, ψ0 (some v₁, some v₂)‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (9 / N) * Bss := by
            linarith [show 3 * ((1 / N) * Bss + (1 / N) * Bss + (1 / N) * Bss) = (9 / N) * Bss by ring]
  have h2sq : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
    nlinarith [norm_sub_le a b, norm_nonneg (a - b), norm_nonneg a, norm_nonneg b,
      sq_nonneg (‖a‖ - ‖b‖)]
  have hTns_le : ∑ v : BitVec m, ‖Tns v‖ ^ 2 ≤ (4 / N) * Bns := by
    have h1 : ∑ v : BitVec m, ‖((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (none, some v)‖ ^ 2 = (1 / N) * Bns := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [norm_mul, hinvSqrtN_norm, mul_pow, div_pow, one_pow, hsqN]
    have h2 : ∑ _v : BitVec m, ‖((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) *
        ∑ v₂, ψ0 (none, some v₂)‖ ^ 2 ≤ (1 / N) * Bns := by
      simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        norm_mul, hinvN_norm, hinvSqrtN_norm, mul_pow, div_pow, one_pow, hsqN]
      have hcard : ((2 ^ m : ℕ) : ℝ) = N := by simp [N]
      rw [hcard]
      calc N * ((1 / N ^ 2) * (1 / N) * ‖∑ v₂, ψ0 (none, some v₂)‖ ^ 2)
          ≤ N * ((1 / N ^ 2) * (1 / N) * (N * Bns)) := by
            have := hcs_1 (fun v₂ => ψ0 (none, some v₂)); gcongr
        _ = (1 / N) * Bns := by field_simp [hN_pos.ne']
    calc _ ≤ ∑ v : BitVec m, 2 * (‖((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (none, some v)‖ ^ 2 +
            ‖((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ v₂, ψ0 (none, some v₂)‖ ^ 2) :=
            Finset.sum_le_sum fun v _ => h2sq _ _
      _ = 2 * (∑ v, ‖((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (none, some v)‖ ^ 2 +
            ∑ _v, ‖((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ v₂, ψ0 (none, some v₂)‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (4 / N) * Bns := by linarith [show 2 * ((1 / N) * Bns + (1 / N) * Bns) = (4 / N) * Bns by ring]
  have hTsn_le : ∑ v : BitVec m, ‖Tsn v‖ ^ 2 ≤ (4 / N) * Bsn := by
    have h1 : ∑ v : BitVec m, ‖((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (some v, none)‖ ^ 2 = (1 / N) * Bsn := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [norm_mul, hinvSqrtN_norm, mul_pow, div_pow, one_pow, hsqN]
    have h2 : ∑ _v : BitVec m, ‖((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) *
        ∑ v₁, ψ0 (some v₁, none)‖ ^ 2 ≤ (1 / N) * Bsn := by
      simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        norm_mul, hinvN_norm, hinvSqrtN_norm, mul_pow, div_pow, one_pow, hsqN]
      have hcard : ((2 ^ m : ℕ) : ℝ) = N := by simp [N]
      rw [hcard]
      calc N * ((1 / N ^ 2) * (1 / N) * ‖∑ v₁, ψ0 (some v₁, none)‖ ^ 2)
          ≤ N * ((1 / N ^ 2) * (1 / N) * (N * Bsn)) := by
            have := hcs_1 (fun v₁ => ψ0 (some v₁, none)); gcongr
        _ = (1 / N) * Bsn := by field_simp [hN_pos.ne']
    calc _ ≤ ∑ v : BitVec m, 2 * (‖((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (some v, none)‖ ^ 2 +
            ‖((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ v₁, ψ0 (some v₁, none)‖ ^ 2) :=
            Finset.sum_le_sum fun v _ => h2sq _ _
      _ = 2 * (∑ v, ‖((1 / Real.sqrt N : ℝ) : ℂ) * ψ0 (some v, none)‖ ^ 2 +
            ∑ _v, ‖((1 / N : ℝ) : ℂ) * ((1 / Real.sqrt N : ℝ) : ℂ) * ∑ v₁, ψ0 (some v₁, none)‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (4 / N) * Bsn := by linarith [show 2 * ((1 / N) * Bsn + (1 / N) * Bsn) = (4 / N) * Bsn by ring]
  have hTnn_le : ∑ _v : BitVec m, ‖Tnn‖ ^ 2 = (1 / N) * Bnn := by
    simp only [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
      Tnn, norm_mul, hinvN_norm, mul_pow]
    have hcard : ((2 ^ m : ℕ) : ℝ) = N := by simp [N]
    rw [hcard]; field_simp [hN_pos.ne']; rfl
  have h4sq : ∀ a b c d : ℂ, ‖a + b + c + d‖ ^ 2 ≤
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := fun a b c d => by
    have ht : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    nlinarith [norm_nonneg (a + b + c + d), norm_nonneg a, norm_nonneg b,
      norm_nonneg c, norm_nonneg d, sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
      sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖),
      sq_nonneg (‖c‖ - ‖d‖)]
  calc ∑ v : BitVec m,
        ‖∑ q : Option (BitVec m) × Option (BitVec m),
          stdDecompMat m (some v) q.1 * stdDecompMat m (some v) q.2 * ψ0 q‖ ^ 2
      ≤ ∑ v : BitVec m, 4 * (‖Tss v‖ ^ 2 + ‖Tns v‖ ^ 2 + ‖Tsn v‖ ^ 2 + ‖Tnn‖ ^ 2) :=
        Finset.sum_le_sum fun v _ => by rw [hexpand v]; exact h4sq _ _ _ _
    _ = 4 * (∑ v, ‖Tss v‖ ^ 2 + ∑ v, ‖Tns v‖ ^ 2 + ∑ v, ‖Tsn v‖ ^ 2 + ∑ _v, ‖Tnn‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
    _ ≤ 4 * ((9 / N) * Bss + (4 / N) * Bns + (4 / N) * Bsn + (1 / N) * Bnn) := by linarith
    _ ≤ 4 * ((9 / N) * (Bnn + Bns + Bsn + Bss)) := by
        have hnn1 : 0 ≤ Bnn := sq_nonneg _
        have hnn2 : 0 ≤ Bns := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn3 : 0 ≤ Bsn := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn4 : 0 ≤ Bss := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : 1 / N ≤ 9 / N := by gcongr; norm_num
        have h2 : 4 / N ≤ 9 / N := by gcongr; norm_num
        nlinarith
    _ = (36 / N) * ‖ψ0‖ ^ 2 := by rw [hnorm_split]; ring

/-- **Two-coordinate distinct-pair equality bound after local decompression.**
For any `φ` on `Option (BitVec m) × Option (BitVec m)`, applying `stdDecompLocal` to both slots
and projecting onto `{(some v, some v)}` yields norm squared at most
`2 * ‖Peq φ‖² + (72 / 2^m) * ‖φ‖²`. -/
theorem norm_sq_eq_pair_decompLocal2_le {m : ℕ}
    (φ : QState (Option (BitVec m) × Option (BitVec m))) :
    let L2 (χ : QState (Option (BitVec m) × Option (BitVec m))) :
        QState (Option (BitVec m) × Option (BitVec m)) :=
      WithLp.toLp 2 fun p => ∑ q : Option (BitVec m) × Option (BitVec m),
        stdDecompMat m p.1 q.1 * stdDecompMat m p.2 q.2 * χ q
    let Peq (χ : QState (Option (BitVec m) × Option (BitVec m))) :
        QState (Option (BitVec m) × Option (BitVec m)) :=
      WithLp.toLp 2 fun p =>
        match p.1, p.2 with
        | some v₁, some v₂ => if v₁ = v₂ then χ p else 0
        | _, _ => 0
    ‖Peq (L2 φ)‖ ^ 2 ≤ 2 * ‖Peq φ‖ ^ 2 + (72 / (2 ^ m : ℝ)) * ‖φ‖ ^ 2 := by
  intro L2 Peq
  set N : ℝ := (2 ^ m : ℝ)
  have hN_pos : 0 < N := by positivity
  set ψ0 := φ - Peq φ
  have hL2_add : L2 φ = L2 (Peq φ) + L2 ψ0 := by
    ext p; change ∑ q, _ * φ q = ∑ q, _ * Peq φ q + ∑ q, _ * (φ q - Peq φ q)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hL2_u : ‖L2 (Peq φ)‖ ^ 2 ≤ ‖Peq φ‖ ^ 2 := by
    let S1 : QState (Option (BitVec m) × Option (BitVec m)) →ₗ[ℂ]
        QState (Option (BitVec m) × Option (BitVec m)) :=
      { toFun := fun χ => WithLp.toLp 2 fun p =>
          stdDecompLocal m (WithLp.toLp 2 fun d => χ (d, p.2)) p.1
        map_add' := fun u v => by
          ext ⟨d₁, d₂⟩; exact congrArg (· d₁) (map_add (stdDecompLocal m)
            (WithLp.toLp 2 fun d => u (d, d₂)) (WithLp.toLp 2 fun d => v (d, d₂)))
        map_smul' := fun c u => by
          ext ⟨d₁, d₂⟩; exact congrArg (· d₁) (map_smul (stdDecompLocal m) c
            (WithLp.toLp 2 fun d => u (d, d₂))) }
    let S2 : QState (Option (BitVec m) × Option (BitVec m)) →ₗ[ℂ]
        QState (Option (BitVec m) × Option (BitVec m)) :=
      { toFun := fun χ => WithLp.toLp 2 fun p =>
          stdDecompLocal m (WithLp.toLp 2 fun d => χ (p.1, d)) p.2
        map_add' := fun u v => by
          ext ⟨d₁, d₂⟩; exact congrArg (· d₂) (map_add (stdDecompLocal m)
            (WithLp.toLp 2 fun d => u (d₁, d)) (WithLp.toLp 2 fun d => v (d₁, d)))
        map_smul' := fun c u => by
          ext ⟨d₁, d₂⟩; exact congrArg (· d₂) (map_smul (stdDecompLocal m) c
            (WithLp.toLp 2 fun d => u (d₁, d))) }
    have h1 : IsUnitary S1 := fun u v => by
      simp only [QState.inner_eq_sum, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun d₂ _ => by
        simpa [QState.inner_eq_sum, S1] using stdDecompLocal_isUnitary m
          (WithLp.toLp 2 fun d => u (d, d₂)) (WithLp.toLp 2 fun d => v (d, d₂))
    have h2 : IsUnitary S2 := fun u v => by
      simp only [QState.inner_eq_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun d₁ _ => by
        simpa [QState.inner_eq_sum, S2] using stdDecompLocal_isUnitary m
          (WithLp.toLp 2 fun d => u (d₁, d)) (WithLp.toLp 2 fun d => v (d₁, d))
    have hfac : ∀ χ, L2 χ = S1 (S2 χ) := fun χ => by
      ext ⟨d₁, d₂⟩
      change ∑ q, stdDecompMat m d₁ q.1 * stdDecompMat m d₂ q.2 * χ q =
        ∑ q₁, stdDecompMat m d₁ q₁ * ∑ q₂, stdDecompMat m d₂ q₂ * χ (q₁, q₂)
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac, show S1 (S2 (Peq φ)) = (S1.comp S2) (Peq φ) from rfl, (h1.comp h2).norm_sq_eq]
  have hPeq_contr : ∀ χ, ‖Peq χ‖ ^ 2 ≤ ‖χ‖ ^ 2 := fun χ => by
    rw [QState.norm_sq_eq, QState.norm_sq_eq]
    refine Finset.sum_le_sum fun ⟨d₁, d₂⟩ _ => ?_
    cases d₁ <;> cases d₂ <;> simp only [Peq]
    · simp
    · simp
    · simp
    · split_ifs <;> [exact le_rfl; exact by simp]
  have h0_bound : ‖Peq (L2 ψ0)‖ ^ 2 ≤ (36 / N) * ‖ψ0‖ ^ 2 := by
    have hsum_peq : ‖Peq (L2 ψ0)‖ ^ 2 = ∑ v : BitVec m, ‖L2 ψ0 (some v, some v)‖ ^ 2 := by
      rw [QState.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_option]
      simp only [Peq, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_option]
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      rw [Finset.sum_eq_single v (fun v' _ hne => by simp [Ne.symm hne]) (by simp)]
      simp
    rw [hsum_peq]
    exact norm_sq_eq_pair_decompLocal2_offdiag_le ψ0 fun v => by simp [ψ0, Peq]
  have hψ0_le : ‖ψ0‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have hpy : ‖φ‖ ^ 2 = ‖Peq φ‖ ^ 2 + ‖ψ0‖ ^ 2 := by
      let PeqLM : QState (Option (BitVec m) × Option (BitVec m)) →ₗ[ℂ]
          QState (Option (BitVec m) × Option (BitVec m)) :=
        coordProj {p | ∃ v : BitVec m, p = (some v, some v)}
      have hLM : Peq φ = PeqLM φ := by
        ext ⟨d₁, d₂⟩; cases d₁ with
        | none => simp [Peq, PeqLM, coordProj_apply]
        | some v₁ =>
          cases d₂ with
          | none => simp [Peq, PeqLM, coordProj_apply]
          | some v₂ => by_cases h : v₁ = v₂ <;> simp [Peq, PeqLM, coordProj_apply, h, eq_comm]
      have hpy' := (coordProj_isProj
        {p : Option (BitVec m) × Option (BitVec m) | ∃ v : BitVec m, p = (some v, some v)}).pythagoras φ
      change ‖φ‖ ^ 2 = ‖PeqLM φ‖ ^ 2 + ‖φ - PeqLM φ‖ ^ 2 at hpy'
      rw [← hLM] at hpy'; exact hpy'
    linarith [sq_nonneg ‖Peq φ‖]
  have hPeq_add : Peq (L2 φ) = Peq (L2 (Peq φ)) + Peq (L2 ψ0) := by
    rw [hL2_add]; ext ⟨d₁, d₂⟩
    cases d₁ with
    | none => change (0 : ℂ) = 0 + 0; ring
    | some v₁ =>
      cases d₂ with
      | none => change (0 : ℂ) = 0 + 0; ring
      | some v₂ =>
        change (if v₁ = v₂ then (L2 (Peq φ) + L2 ψ0) (some v₁, some v₂) else 0) =
          (if v₁ = v₂ then L2 (Peq φ) (some v₁, some v₂) else 0) +
          (if v₁ = v₂ then L2 ψ0 (some v₁, some v₂) else 0)
        by_cases h : v₁ = v₂ <;> simp [h]
  have htri_sq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 :=
    fun x y _ _ => by nlinarith [sq_nonneg (x - y)]
  have htri2 : ‖Peq (L2 φ)‖ ^ 2 ≤ 2 * ‖Peq (L2 (Peq φ))‖ ^ 2 + 2 * ‖Peq (L2 ψ0)‖ ^ 2 := by
    rw [hPeq_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (htri_sq _ _ (norm_nonneg _) (norm_nonneg _))
  have h0_le' : ‖Peq (L2 ψ0)‖ ^ 2 ≤ (36 / N) * ‖φ‖ ^ 2 :=
    h0_bound.trans (mul_le_mul_of_nonneg_left hψ0_le (div_nonneg (by norm_num) hN_pos.le))
  have hp1 : ‖Peq (L2 (Peq φ))‖ ^ 2 ≤ ‖Peq φ‖ ^ 2 := (hPeq_contr (L2 (Peq φ))).trans hL2_u
  calc ‖Peq (L2 φ)‖ ^ 2
      ≤ 2 * ‖Peq (L2 (Peq φ))‖ ^ 2 + 2 * ‖Peq (L2 ψ0)‖ ^ 2 := htri2
    _ ≤ 2 * ‖Peq φ‖ ^ 2 + 2 * ((36 / N) * ‖φ‖ ^ 2) := by linarith
    _ = 2 * ‖Peq φ‖ ^ 2 + 72 / N * ‖φ‖ ^ 2 := by ring

/-- **Standard-basis collision bound for a single distinct pair `(c₁ a, c₂ a)` on `A × DB X m`.** -/
theorem norm_sq_eq_pair_decompAllOnDB_le {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    {m : ℕ} (c₁ c₂ : A → X) (hne : ∀ a : A, c₁ a ≠ c₂ a)
    (ψ : QState (A × DB X m)) :
    let PeqDB := coordProj {q : A × DB X m |
      ∃ v : BitVec m, q.2 (c₁ q.1) = some v ∧ q.2 (c₂ q.1) = some v}
    ‖PeqDB (decompAllOnDB m ψ)‖ ^ 2 ≤ 2 * ‖PeqDB ψ‖ ^ 2 + (72 / (2 ^ m : ℝ)) * ‖ψ‖ ^ 2 := by
  intro PeqDB
  have hfac_a : ∀ (a : A),
      let e := (fun p : (Option (BitVec m) × Option (BitVec m)) ×
          ({x : X // x ≠ c₁ a ∧ x ≠ c₂ a} → Option (BitVec m)) =>
        fun x : X => if h1 : x = c₁ a then p.1.1 else if h2 : x = c₂ a then p.1.2 else p.2 ⟨x, h1, h2⟩)
      ∀ (D : DB X m),
        decompAllOnDB m ψ (a, D) =
          ∑ r : {x : X // x ≠ c₁ a ∧ x ≠ c₂ a} → Option (BitVec m),
            (∏ u, stdDecompMat m (D u.1) (r u)) *
              ∑ q : Option (BitVec m) × Option (BitVec m),
                stdDecompMat m (D (c₁ a)) q.1 * stdDecompMat m (D (c₂ a)) q.2 *
                  ψ (a, e (q, r)) := fun a D => by
    let e : (Option (BitVec m) × Option (BitVec m)) ×
        ({x : X // x ≠ c₁ a ∧ x ≠ c₂ a} → Option (BitVec m)) ≃ DB X m :=
      { toFun := fun p x =>
          if h1 : x = c₁ a then p.1.1 else if h2 : x = c₂ a then p.1.2 else p.2 ⟨x, h1, h2⟩
        invFun := fun D' => ((D' (c₁ a), D' (c₂ a)), fun u => D' u.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext (by simp) (by simp [(hne a).symm]))
          (funext fun u => by simp [u.2.1, u.2.2])
        right_inv := fun D' => funext fun x => by
          by_cases h1 : x = c₁ a
          · subst h1; simp
          · by_cases h2 : x = c₂ a
            · subst h2; simp [h1]
            · simp [h1, h2] }
    rw [decompAllOnDB_apply, ← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    have hprod : (∏ x : X, stdDecompMat m (D x) (e (q, r) x)) =
        (∏ u : {x : X // x ≠ c₁ a ∧ x ≠ c₂ a}, stdDecompMat m (D u.1) (r u)) *
          (stdDecompMat m (D (c₁ a)) q.1 * stdDecompMat m (D (c₂ a)) q.2) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (c₁ a))]
      have hm2 : c₂ a ∈ Finset.univ.erase (c₁ a) := Finset.mem_erase.mpr ⟨(hne a).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hm2]
      have h1 : e (q, r) (c₁ a) = q.1 := by simp [e]
      have h2 : e (q, r) (c₂ a) = q.2 := by simp [e, (hne a).symm]
      rw [h1, h2]
      have hrest : ∏ x ∈ (Finset.univ.erase (c₁ a)).erase (c₂ a), stdDecompMat m (D x) (e (q, r) x) =
          ∏ u : {x : X // x ≠ c₁ a ∧ x ≠ c₂ a}, stdDecompMat m (D u.1) (r u) :=
        Finset.prod_bij
          (fun x hx => ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
            (Finset.mem_erase.mp hx).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2,
            Finset.mem_erase.mpr ⟨u.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
          (fun x hx => by
            have hx2 := (Finset.mem_erase.mp hx).1
            have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [e, hx1, hx2])
      rw [hrest]; ring
    exact (congrArg (· * ψ (a, e (q, r))) hprod).trans (by
      change _ = (∏ u : {x : X // x ≠ c₁ a ∧ x ≠ c₂ a}, stdDecompMat m (D u.1) (r u)) *
        (stdDecompMat m (D (c₁ a)) q.1 * stdDecompMat m (D (c₂ a)) q.2 * ψ (a, e (q, r))); ring)
  rw [QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let R := {x : X // x ≠ c₁ a ∧ x ≠ c₂ a} → Option (BitVec m)
  let e : (Option (BitVec m) × Option (BitVec m)) × R ≃ DB X m :=
    { toFun := fun p x =>
        if h1 : x = c₁ a then p.1.1 else if h2 : x = c₂ a then p.1.2 else p.2 ⟨x, h1, h2⟩
      invFun := fun D' => ((D' (c₁ a), D' (c₂ a)), fun u => D' u.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext (Prod.ext (by simp) (by simp [(hne a).symm]))
        (funext fun u => by simp [u.2.1, u.2.2])
      right_inv := fun D' => funext fun x => by
        by_cases h1 : x = c₁ a
        · subst h1; simp
        · by_cases h2 : x = c₂ a
          · subst h2; simp [h1]
          · simp [h1, h2] }
  let L_R : QState R →ₗ[ℂ] QState R :=
    { toFun := fun v => WithLp.toLp 2 fun r =>
        ∑ r' : R, (∏ u, stdDecompMat m (r u) (r' u)) * v r'
      map_add' := fun _ _ => by ext _; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext _; simp [Finset.mul_sum, mul_left_comm] }
  have hLR_u : IsUnitary L_R := decompTensor_isUnitary (ι := {x : X // x ≠ c₁ a ∧ x ≠ c₂ a}) m
  -- Define the `L_R`-transformed state `χ` on `(Option × Option) × R`
  let χ (q : Option (BitVec m) × Option (BitVec m)) (r : R) : ℂ :=
    L_R (WithLp.toLp 2 fun r' => ψ (a, e (q, r'))) r
  have hχ_eq : ∀ q r,
      decompAllOnDB m ψ (a, e (q, r)) =
        ∑ q' : Option (BitVec m) × Option (BitVec m),
          stdDecompMat m q.1 q'.1 * stdDecompMat m q.2 q'.2 * χ q' r := fun q r => by
    rw [hfac_a a (e (q, r))]
    simp only [show e (q, r) (c₁ a) = q.1 by simp [e], show e (q, r) (c₂ a) = q.2 by simp [e, (hne a).symm],
      show ∀ u : {x : X // x ≠ c₁ a ∧ x ≠ c₂ a}, e (q, r) u.1 = r u from fun u => by simp [e, u.2.1, u.2.2]]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    change _ = stdDecompMat m q.1 q'.1 * stdDecompMat m q.2 q'.2 *
      ∑ r' : R, (∏ u, stdDecompMat m (r u) (r' u)) * ψ (a, e (q', r'))
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r' _ => by
      change (∏ u, stdDecompMat m (r u) (r' u)) * (stdDecompMat m q.1 q'.1 * stdDecompMat m q.2 q'.2 *
        ψ (a, e (q', r'))) = _; ring
  have hunit_q : ∀ (P : Option (BitVec m) × Option (BitVec m) → Prop) [DecidablePred P],
      ∑ q : Option (BitVec m) × Option (BitVec m), ∑ r : R,
        (if P q then ‖χ q r‖ ^ 2 else 0) =
      ∑ q : Option (BitVec m) × Option (BitVec m), ∑ r : R,
        (if P q then ‖ψ (a, e (q, r))‖ ^ 2 else 0) := fun P _ =>
    Finset.sum_congr rfl fun q _ => by
      by_cases hP : P q
      · simp only [hP, ↓reduceIte]
        simpa [QState.norm_sq_eq, χ] using hLR_u.norm_sq_eq (WithLp.toLp 2 fun r' => ψ (a, e (q, r')))
      · simp [hP]
  have hrew_peq : ∀ (f : DB X m → ℂ),
      ∑ D : DB X m, ‖if ∃ v : BitVec m, D (c₁ a) = some v ∧ D (c₂ a) = some v then f D else 0‖ ^ 2 =
      ∑ r : R, ∑ q : Option (BitVec m) × Option (BitVec m),
        ‖match q.1, q.2 with
          | some v₁, some v₂ => if v₁ = v₂ then f (e (q, r)) else 0
          | _, _ => 0‖ ^ 2 := fun f => by
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ⟨d₁, d₂⟩ _ => ?_
    simp only [show e ((d₁, d₂), r) (c₁ a) = d₁ by simp [e],
      show e ((d₁, d₂), r) (c₂ a) = d₂ by simp [e, (hne a).symm]]
    cases d₁ with
    | none => simp
    | some v₁ =>
      cases d₂ with
      | none => simp
      | some v₂ =>
        by_cases hv : v₁ = v₂
        · subst hv; simp
        · simp [hv, Ne.symm hv]
  have hlhs_eq : ∑ D : DB X m, ‖PeqDB (decompAllOnDB m ψ) (a, D)‖ ^ 2 =
      ∑ r : R, ‖(WithLp.toLp 2 fun q : Option (BitVec m) × Option (BitVec m) =>
        match q.1, q.2 with
        | some v₁, some v₂ => if v₁ = v₂ then
            ∑ q', stdDecompMat m q.1 q'.1 * stdDecompMat m q.2 q'.2 * χ q' r else 0
        | _, _ => 0 : QState _)‖ ^ 2 := by
    rw [show (∑ D, ‖PeqDB (decompAllOnDB m ψ) (a, D)‖ ^ 2) =
      ∑ D, ‖if ∃ v : BitVec m, D (c₁ a) = some v ∧ D (c₂ a) = some v
        then decompAllOnDB m ψ (a, D) else 0‖ ^ 2 from rfl, hrew_peq]
    exact Finset.sum_congr rfl fun r _ => by
      rw [QState.norm_sq_eq]; exact Finset.sum_congr rfl fun ⟨d₁, d₂⟩ _ => by
        cases d₁ <;> cases d₂ <;> simp [hχ_eq]
  have hrhs1_eq : ∑ D : DB X m, ‖PeqDB ψ (a, D)‖ ^ 2 =
      ∑ r : R, ‖(WithLp.toLp 2 fun q : Option (BitVec m) × Option (BitVec m) =>
        match q.1, q.2 with
        | some v₁, some v₂ => if v₁ = v₂ then χ q r else 0
        | _, _ => 0 : QState _)‖ ^ 2 := by
    rw [show (∑ D, ‖PeqDB ψ (a, D)‖ ^ 2) =
      ∑ D, ‖if ∃ v : BitVec m, D (c₁ a) = some v ∧ D (c₂ a) = some v
        then ψ (a, D) else 0‖ ^ 2 from rfl, hrew_peq]
    have hmatch_iff : ∀ (d₁ d₂ : Option (BitVec m)) (z : ℂ),
        ‖match d₁, d₂ with
          | some v₁, some v₂ => if v₁ = v₂ then z else 0
          | _, _ => 0‖ ^ 2 =
        if ∃ v : BitVec m, (d₁, d₂) = (some v, some v) then ‖z‖ ^ 2 else 0 := fun d₁ d₂ z => by
      cases d₁ with
      | none => simp
      | some v₁ =>
        cases d₂ with
        | none => simp
        | some v₂ =>
          by_cases hv : v₁ = v₂
          · subst hv; simp
          · simp [hv, Ne.symm hv]
    have h1 := hunit_q (fun q => ∃ v : BitVec m, q = (some v, some v))
    have hsq_eq : ∀ (g : Option (BitVec m) × Option (BitVec m) → R → ℂ),
        ∑ r : R, ∑ q : Option (BitVec m) × Option (BitVec m),
          ‖match q.1, q.2 with
            | some v₁, some v₂ => if v₁ = v₂ then g q r else 0
            | _, _ => 0‖ ^ 2 =
        ∑ q : Option (BitVec m) × Option (BitVec m), ∑ r : R,
          if ∃ v : BitVec m, q = (some v, some v) then ‖g q r‖ ^ 2 else 0 := fun g => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ⟨d₁, d₂⟩ _ =>
        Finset.sum_congr rfl fun r _ => hmatch_iff d₁ d₂ (g (d₁, d₂) r)
    rw [hsq_eq (fun q r => ψ (a, e (q, r)))]
    refine h1.symm.trans ?_
    rw [← hsq_eq χ]
    exact Finset.sum_congr rfl fun r _ => (QState.norm_sq_eq (WithLp.toLp 2 fun q :
      Option (BitVec m) × Option (BitVec m) =>
        match q.1, q.2 with
        | some v₁, some v₂ => if v₁ = v₂ then χ q r else 0
        | _, _ => 0)).symm
  have hrhs2_eq : ∑ D : DB X m, ‖ψ (a, D)‖ ^ 2 =
      ∑ r : R, ‖(WithLp.toLp 2 fun q : Option (BitVec m) × Option (BitVec m) => χ q r : QState _)‖ ^ 2 := by
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
    have h1 := hunit_q (fun _ => True)
    simp only [↓reduceIte] at h1
    rw [← h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => (QState.norm_sq_eq (WithLp.toLp 2 fun q :
      Option (BitVec m) × Option (BitVec m) => χ q r)).symm
  rw [hlhs_eq, hrhs1_eq, hrhs2_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun r _ =>
    norm_sq_eq_pair_decompLocal2_le (WithLp.toLp 2 fun q => χ q r)

/-- **Uniform unqueried hit probability over an injective coordinate family.**
If `ψ` is supported on `dbSize D ≤ K` and `w ↦ coord w a` is injective for every `a`, then
averaging `‖coordProj {isSome (D (coord w a))} ψ‖²` over `w : W` yields at most `K / |W| * ‖ψ‖²`. -/
theorem avg_norm_sq_isSome_coord_le {A X W : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    [Fintype W] [Nonempty W] {m K : ℕ}
    (coord : W → A → X) (hinj : ∀ a : A, Function.Injective (fun w => coord w a))
    {ψ : QState (A × DB X m)} (hsupp : ∀ a D, K < dbSize D → ψ (a, D) = 0) :
    (∑ w : W, ‖coordProj {q : A × DB X m | (q.2 (coord w q.1)).isSome} ψ‖ ^ 2) /
      (Fintype.card W : ℝ) ≤ ((K : ℝ) / (Fintype.card W : ℝ)) * ‖ψ‖ ^ 2 := by
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrew : ∑ w : W, ‖coordProj {q : A × DB X m | (q.2 (coord w q.1)).isSome} ψ‖ ^ 2 =
      ∑ q : A × DB X m, ‖ψ q‖ ^ 2 *
        ((Finset.univ.filter fun w : W => (q.2 (coord w q.1)).isSome).card : ℝ) := by
    simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change ‖if (q.2 (coord w q.1)).isSome then ψ q else 0‖ ^ 2 = _
    split_ifs <;> simp
  rw [hrew, div_le_iff₀ hW_pos, show (K : ℝ) / (Fintype.card W : ℝ) * ‖ψ‖ ^ 2 * (Fintype.card W : ℝ) =
      (K : ℝ) * ‖ψ‖ ^ 2 by field_simp [hW_pos.ne'], QState.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨a, D⟩ _ => ?_
  by_cases hgt : K < dbSize D
  · rw [hsupp a D hgt]; simp
  · have hcard : (Finset.univ.filter fun w : W => (D (coord w a)).isSome).card ≤ dbSize D := by
      unfold dbSize
      rw [← Finset.card_image_of_injective _ (hinj a)]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    have hle : ((Finset.univ.filter fun w : W => (D (coord w a)).isSome).card : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (hcard.trans (Nat.le_of_not_lt hgt))
    nlinarith [sq_nonneg ‖ψ (a, D)‖]

/-- Uniform unqueried hit probability when `dbSize` outside a fixed finset `S_fixed` is `≤ K`. -/
theorem avg_norm_sq_isSome_coord_except_le {A X W : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    [Fintype W] [Nonempty W] {m K : ℕ} (S_fixed : Finset X)
    (coord : W → A → X) (hinj : ∀ a : A, Function.Injective (fun w => coord w a))
    {ψ : QState (A × DB X m)}
    (hsupp : ∀ a D, K < (Finset.univ.filter fun x : X => x ∉ S_fixed ∧ (D x).isSome).card →
      ψ (a, D) = 0) :
    (∑ w : W, ‖coordProj {q : A × DB X m | (q.2 (coord w q.1)).isSome} ψ‖ ^ 2) /
      (Fintype.card W : ℝ) ≤ (((S_fixed.card + K : ℕ) : ℝ) / (Fintype.card W : ℝ)) * ‖ψ‖ ^ 2 := by
  refine avg_norm_sq_isSome_coord_le coord hinj (K := S_fixed.card + K) fun a D hgt => hsupp a D ?_
  have hsub : (Finset.univ.filter fun x : X => (D x).isSome) ⊆
      S_fixed ∪ (Finset.univ.filter fun x : X => x ∉ S_fixed ∧ (D x).isSome) := fun x hx => by
    by_cases hS : x ∈ S_fixed
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hS, (Finset.mem_filter.mp hx).2⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold dbSize at hgt; omega

end StdDecompBounds

/-! ## Section 4: Milestone 2 — Games `G0 → G1 → G1a → G1b → G1c` -/

section Milestone2

/-- Local finite-average `[0, 1]` closure helper. -/
private theorem avg_mem_Icc_ihq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a : α, f a) / (Fintype.card α : ℝ) ∧ (∑ a : α, f a) / (Fintype.card α : ℝ) ≤ 1 :=
  ⟨div_nonneg (Finset.sum_nonneg fun a _ => (hf a).1) (Nat.cast_nonneg _),
   avg_le_of_forall_le f 1 fun a => (hf a).2⟩

/-- Local `avgCtPkFo` `[0, 1]` closure helper. -/
private theorem avgCtPkFo_mem_Icc_ihq {T : XiphosTypes} {m : ℕ} [Fintype T.Ct] [Fintype T.Pk]
    (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Msg × T.PkHash → BitVec m) → ℝ)
    (hf : ∀ hCt hPk hFO, 0 ≤ f hCt hPk hFO ∧ f hCt hPk hFO ≤ 1) :
    0 ≤ avgCtPkFo f ∧ avgCtPkFo f ≤ 1 := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  refine ⟨by unfold avgCtPkFo; exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hf _ _ _).1) (by positivity), ?_⟩
  exact (le_abs_self _).trans (abs_avgCtPkFo_le f 1 fun hCt hPk hFO => by
    rw [abs_of_nonneg (hf hCt hPk hFO).1]; exact (hf hCt hPk hFO).2)

/-- Local `PMF` expectation difference bound. -/
private theorem abs_pmf_tsum_sub_le_ihq {α : Type*} (μ : PMF α) (F G : α → ℝ) (B : ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1) (hdiff : ∀ a, |F a - G a| ≤ B) :
    |(∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a)| ≤ B := by
  have hsum : ∀ H : α → ℝ, (∀ a, 0 ≤ H a ∧ H a ≤ 1) → Summable fun a => (μ a).toReal * H a :=
    fun H hH => (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun a => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH a).2) (μ a)).trans_eq
        μ.tsum_coe)).congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH a).1]
  have hP1 : ∑' a, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun a => ne_top_of_le_ne_top ENNReal.one_ne_top (μ.coe_le_one a),
      μ.tsum_coe, ENNReal.toReal_one]
  have hone : ∀ H₁ H₂ : α → ℝ, (∀ a, 0 ≤ H₁ a ∧ H₁ a ≤ 1) → (∀ a, 0 ≤ H₂ a ∧ H₂ a ≤ 1) →
      (∀ a, H₁ a - H₂ a ≤ B) → (∑' a, (μ a).toReal * H₁ a) - (∑' a, (μ a).toReal * H₂ a) ≤ B :=
    fun H₁ H₂ h1 h2 hd => by
      rw [← (hsum H₁ h1).tsum_sub (hsum H₂ h2)]
      exact (((hsum H₁ h1).sub (hsum H₂ h2)).tsum_le_tsum (fun a => by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd a) ENNReal.toReal_nonneg)
        ((ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)).mul_right B)).trans_eq
        (by rw [tsum_mul_right, hP1, one_mul])
  exact abs_sub_le_iff.mpr ⟨hone F G hF hG fun a => (le_abs_self _).trans (hdiff a),
    hone G F hG hF fun a => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff a)⟩

/-- Local triangle inequality for the absolute value of a finite uniform average. -/
private theorem abs_avg_le_avg_abs_ihq {α : Type*} [Fintype α] (f : α → ℝ) :
    |(∑ a : α, f a) / (Fintype.card α : ℝ)| ≤ (∑ a : α, |f a|) / (Fintype.card α : ℝ) := by
  have hc : (0 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc

/-- Two `InteractiveQAlg`s sharing everything except `outProj` produce identical
`branchStateAux` states. -/
private theorem branchStateAux_withQueryEventOutProj_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (outP : Transcript Q Resp qD →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (houtP : ∀ τ, IsProj (outP τ))
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    ∀ (r : ℕ) (hr : r ≤ qD) (qs : Fin r → Q),
      branchStateAux { A with outProj := outP, outProj_isProj := houtP } H O_dec r hr qs =
        branchStateAux A H O_dec r hr qs := by
  intro r; induction r with
  | zero => intro _ _; rfl
  | succ r ih => intro hr qs; dsimp only [branchStateAux]; rw [ih (Nat.le_of_succ_le hr)]

/-- Two `InteractiveQAlg`s sharing everything except `outProj` produce identical
`purifiedFinalState` states. -/
private theorem purifiedFinalState_withQueryEventOutProj_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (outP : Transcript Q Resp qD →
      (QState (MultiReg dom outBits W) →ₗ[ℂ] QState (MultiReg dom outBits W)))
    (houtP : ∀ τ, IsProj (outP τ))
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp) :
    purifiedFinalState { A with outProj := outP, outProj_isProj := houtP } H O_dec =
      purifiedFinalState A H O_dec := by
  have hblk : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length) (φ),
      purifiedBlockOpAux { A with outProj := outP, outProj_isProj := houtP } H O_dec r n hn φ =
        purifiedBlockOpAux A H O_dec r n hn φ := by
    intro r n; induction n with
    | zero => intro _ _; rfl
    | succ n ihn =>
      intro hn φ
      change ctrlBlockUnitary _ O_dec r ⟨n + 1, _⟩
        (liftLeft (multiXorOracle (A.sched r)[n] (H (A.sched r)[n]))
          (purifiedBlockOpAux { A with outProj := outP, outProj_isProj := houtP } H O_dec r n
            (Nat.le_of_succ_le hn) φ)) =
        ctrlBlockUnitary A O_dec r ⟨n + 1, _⟩
        (liftLeft (multiXorOracle (A.sched r)[n] (H (A.sched r)[n]))
          (purifiedBlockOpAux A H O_dec r n (Nat.le_of_succ_le hn) φ))
      rw [ihn (Nat.le_of_succ_le hn) φ]; rfl
  have hst : ∀ (r : ℕ) (hr : r ≤ qD),
      purifiedStateAt { A with outProj := outP, outProj_isProj := houtP } H O_dec r hr =
        purifiedStateAt A H O_dec r hr := by
    intro r; induction r with
    | zero => intro _; exact hblk ⟨0, Nat.zero_lt_succ qD⟩ _ _ _
    | succ r ih =>
      intro hr; dsimp only [purifiedStateAt, purifiedBlockOp]
      rw [ih (Nat.le_of_succ_le hr)]; exact hblk ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ _ _
  exact hst qD (le_refl qD)

/-- Replace `A.outProj` by a classical indicator over the final query sequence `qs`. -/
private def withQueryEventOutProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (E : (Fin qD → Q) → Prop) [DecidablePred E] :
    InteractiveQAlg ι dom outBits W Q Resp qD where
  initState := A.initState
  initState_norm := A.initState_norm
  sched := A.sched
  blockUnitaries := A.blockUnitaries
  blockUnitaries_unitary := A.blockUnitaries_unitary
  queryExtract := A.queryExtract
  outProj τ := if E (fun r => (τ r).1) then LinearMap.id else 0
  outProj_isProj τ := by
    by_cases h : E (fun r => (τ r).1)
    · simp only [h, ↓reduceIte]; exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [h, ↓reduceIte]; exact ⟨by ext _ _; simp, fun _ _ => by simp⟩

private theorem interactiveProb_withQueryEventOutProj {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (H : MultiTables ι dom outBits) (O_dec : Fin qD → Q → Resp)
    (E : (Fin qD → Q) → Prop) [DecidablePred E] :
    interactiveProb (withQueryEventOutProj A E) H O_dec =
      ∑ qs : Fin qD → Q, if E qs then ‖branchStateAux A H O_dec qD (le_refl qD) qs‖ ^ 2 else 0 := by
  unfold interactiveProb
  refine Finset.sum_congr rfl fun qs _ => ?_
  have hbs : runInteractiveQAlg (withQueryEventOutProj A E) H O_dec qs =
      branchStateAux A H O_dec qD (le_refl qD) qs :=
    branchStateAux_withQueryEventOutProj_eq A _ _ H O_dec qD (le_refl qD) qs
  have hf : (fun r : Fin qD => (realizeTranscript (le_refl qD) O_dec qs r).1) = qs := rfl
  have hout : (withQueryEventOutProj A E).outProj (realizeTranscript (le_refl qD) O_dec qs) =
      if E qs then LinearMap.id else 0 := rfl
  rw [hbs, hout]
  by_cases h : E qs
  · simp [h, measProb]
  · simp [h, measProb]

/-- Replace oracle fiber `{x | extract x = a}` of `H` by the corresponding values of `V`. -/
def programFiber {X Y α : Type*} [DecidableEq α] (extract : X → α) (a : α)
    (V H : X → Y) : X → Y :=
  fun x => if extract x = a then V x else H x

private theorem programFiber_ne {X Y α : Type*} [DecidableEq α] (extract : X → α)
    {a : α} {x : X} (hx : extract x ≠ a) (V H : X → Y) :
    programFiber extract a V H x = H x := by
  simp [programFiber, hx]

/-- Exact fiber-resampling identity via the coordinate-swapping involution on `(X → Y) × (X → Y)`. -/
theorem avg_programFiber_eq {X Y α : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq α] (extract : X → α) (a : α) (F : (X → Y) → (X → Y) → ℝ) :
    (∑ H : X → Y, ∑ V : X → Y, F (programFiber extract a V H) V) /
        ((Fintype.card (X → Y) : ℝ) * (Fintype.card (X → Y) : ℝ)) =
      (∑ H : X → Y, ∑ V : X → Y, F H (programFiber extract a H V)) /
        ((Fintype.card (X → Y) : ℝ) * (Fintype.card (X → Y) : ℝ)) := by
  let sw : (X → Y) × (X → Y) ≃ (X → Y) × (X → Y) :=
    { toFun := fun p => (programFiber extract a p.2 p.1, programFiber extract a p.1 p.2)
      invFun := fun p => (programFiber extract a p.2 p.1, programFiber extract a p.1 p.2)
      left_inv := fun ⟨H, V⟩ => Prod.ext
        (funext fun x => by by_cases h : extract x = a <;> simp [programFiber, h])
        (funext fun x => by by_cases h : extract x = a <;> simp [programFiber, h])
      right_inv := fun ⟨H, V⟩ => Prod.ext
        (funext fun x => by by_cases h : extract x = a <;> simp [programFiber, h])
        (funext fun x => by by_cases h : extract x = a <;> simp [programFiber, h]) }
  refine congrArg (· / _) ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv sw _ _ fun ⟨H, V⟩ => ?_
  exact congrArg₂ F rfl (funext fun x => by by_cases h : extract x = a <;> simp [sw, programFiber, h])

/-- Family-projector hidden-fiber bound directly on a multi-oracle `InteractiveQAlg` event. -/
theorem multi_hidden_fiber_event_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {dom : ι → Type} [∀ j, Fintype (dom j)] [∀ j, DecidableEq (dom j)]
    {outBits : ι → ℕ} {W Q Resp α : Type}
    [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q] [Fintype Resp] [DecidableEq Resp]
    [Fintype α] [DecidableEq α] [Nonempty α]
    {qD : ℕ} (A : InteractiveQAlg ι dom outBits W Q Resp qD)
    (i : ι) (extract : dom i → α)
    (H_rest : OtherTables ι dom outBits i)
    (G_i : α → dom i → BitVec (outBits i)) (H_i : dom i → BitVec (outBits i))
    (O_dec : Fin qD → Q → Resp)
    (E : α → (Fin qD → Q) → Prop) [∀ a, DecidablePred (E a)]
    (hagree : ∀ a x, extract x ≠ a → G_i a x = H_i x) :
    |(∑ a : α, ∑ qs : Fin qD → Q,
        if E a qs then ‖branchStateAux A (mergeTables i H_rest (G_i a)) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) / (Fintype.card α : ℝ) -
      (∑ a : α, ∑ qs : Fin qD → Q,
        if E a qs then ‖branchStateAux A (mergeTables i H_rest H_i) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) / (Fintype.card α : ℝ)| ≤
      2 * (totalQueryCount A.sched i : ℝ) / Real.sqrt (Fintype.card α : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpur_eq : ∀ (E₀ : (Fin qD → Q) → Prop) [DecidablePred E₀]
      (H_t : dom i → BitVec (outBits i)),
      runQAlgBitVec (projectToSingleOracle (withQueryEventOutProj A E₀) i H_rest O_dec) H_t =
        runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) H_t := fun E₀ _ H_t => by
    rw [runQAlgBitVec_projectToSingleOracle, runQAlgBitVec_projectToSingleOracle]
    exact congrArg (equivUnitary (splitPurifiedEquiv dom outBits W Q qD i))
      (purifiedFinalState_withQueryEventOutProj_eq A _ _ _ _)
  have heq_G : ∀ a,
      (∑ qs : Fin qD → Q,
        if E a qs then ‖branchStateAux A (mergeTables i H_rest (G_i a)) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) =
      measProb (projectOutProj (withQueryEventOutProj A (E a)) i O_dec)
        (runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) (G_i a)) := fun a => by
    rw [← interactiveProb_withQueryEventOutProj A _ O_dec (E a),
      ← measProb_projectToSingleOracle_eq_interactiveProb (withQueryEventOutProj A (E a)) i H_rest O_dec (G_i a),
      hpur_eq (E a) (G_i a)]
  have heq_H : ∀ a,
      (∑ qs : Fin qD → Q,
        if E a qs then ‖branchStateAux A (mergeTables i H_rest H_i) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) =
      measProb (projectOutProj (withQueryEventOutProj A (E a)) i O_dec)
        (runQAlgBitVec (projectToSingleOracle A i H_rest O_dec) H_i) := fun a => by
    rw [← interactiveProb_withQueryEventOutProj A _ O_dec (E a),
      ← measProb_projectToSingleOracle_eq_interactiveProb (withQueryEventOutProj A (E a)) i H_rest O_dec H_i,
      hpur_eq (E a) H_i]
  simp_rw [heq_G, heq_H]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine (abs_div _ _).trans_le ?_
  rw [abs_of_pos hcard]
  exact ((div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard.le)).trans
    (quantum_hidden_fiber_with_prob_family_le (projectToSingleOracle A i H_rest O_dec) extract
      (fun a => bitVecXorOracle (G_i a)) (bitVecXorOracle H_i)
      (fun a => projectOutProj (withQueryEventOutProj A (E a)) i O_dec)
      (fun _ => bitVecXorOracle_isUnitary _) (bitVecXorOracle_isUnitary _)
      (fun a => projectOutProj_isProj (withQueryEventOutProj A (E a)) i O_dec)
      (fun a => bitVecXorOracle_agrees_outside fun x hx => hagree a x hx))

/-- Overwrite `smp.rhoOf` on all unpublished diversifiers `d ∉ Set.range cfg.diversifiers`. -/
noncomputable def updateRhoUnpub {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed) : HonestSample T m :=
  { smp with
    rhoOf := fun d =>
      letI : Decidable (d ∈ Set.range cfg.diversifiers) := Classical.propDecidable _
      if hd : d ∈ Set.range cfg.diversifiers then smp.rhoOf d else rhoU ⟨d, hd⟩ }

private theorem pmf_bind_bernoulli_avg {α U : Type*} [Fintype U] [Nonempty U]
    (μ : PMF α) (g : α → U → ℝ) (hg : ∀ a u, 0 ≤ g a u ∧ g a u ≤ 1) :
    μ.bind (fun a => bernoulliPMF ((∑ u : U, g a u) / (Fintype.card U : ℝ))
        (avg_mem_Icc_ihq (g a) (hg a)).1 (avg_mem_Icc_ihq (g a) (hg a)).2) =
      (uniform U).bind fun u => μ.bind fun a => bernoulliPMF (g a u) (hg a u).1 (hg a u).2 := by
  have hsplit : ∀ a : α,
      bernoulliPMF ((∑ u : U, g a u) / (Fintype.card U : ℝ))
        (avg_mem_Icc_ihq (g a) (hg a)).1 (avg_mem_Icc_ihq (g a) (hg a)).2 =
      (uniform U).bind fun u => bernoulliPMF (g a u) (hg a u).1 (hg a u).2 := fun a => by
    have ht : ((uniform U).bind fun u => bernoulliPMF (g a u) (hg a u).1 (hg a u).2) true =
        ENNReal.ofReal ((∑ u : U, g a u) / (Fintype.card U : ℝ)) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)),
        pmfBind_bernoulli_true_toReal _ _ (hg a)]
      simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
    ext b; cases b
    · have htot := PMF.tsum_coe ((uniform U).bind fun u => bernoulliPMF (g a u) (hg a u).1 (hg a u).2)
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at htot
      rw [ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) htot,
        ht, bernoulliPMF_apply, ite_eq_right Bool.false_ne_true, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (avg_mem_Icc_ihq (g a) (hg a)).1]
    · rw [bernoulliPMF_apply, ite_eq_left rfl]; exact ht.symm
  simp_rw [hsplit]
  exact PMF.bind_comm μ (uniform U) _

private theorem pmf_avg_split_uniform {α β γ : Type*} [Fintype α] [Nonempty α]
    (μ : PMF β) (mk : α → β → γ) (G : γ → ℝ) (hG : ∀ c, 0 ≤ G c ∧ G c ≤ 1) :
    ∑' c : γ, (((uniform α).bind fun a => μ.map (mk a)) c).toReal * G c =
      (∑ a : α, ∑' b : β, (μ b).toReal * G (mk a b)) / (Fintype.card α : ℝ) := by
  have hber : ∀ (p : PMF γ),
      ∑' c, (p c).toReal * G c =
        ((p.bind fun c => bernoulliPMF (G c) (hG c).1 (hG c).2) true).toReal := fun p => by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun c => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
    exact tsum_congr fun c => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  have hmap : ∀ a : α,
      (((μ.map (mk a)).bind fun c => bernoulliPMF (G c) (hG c).1 (hG c).2) true).toReal =
      ∑' b : β, (μ b).toReal * G (mk a b) := fun a => by
    rw [PMF.bind_map, PMF.bind_apply, ENNReal.tsum_toReal_eq fun b => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
    exact tsum_congr fun b => by rw [Function.comp_apply, ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  rw [hber, PMF.bind_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
  simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum, inv_mul_eq_div, hmap]

private theorem avg_upd_unpub_rho_eq {T : XiphosTypes} {M m : ℕ} [Fintype T.Div]
    (cfg : HonestQromConfig T M m) :
    letI : Fintype T.Seed := T.fintypeSeed
    ∀ (G : (T.Div → T.Seed) → ℝ),
      (∑ rho : T.Div → T.Seed,
        (∑ rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed,
          G (fun d => if hd : d ∈ Set.range cfg.diversifiers then rho d else rhoU ⟨d, hd⟩)) /
          (Fintype.card ({d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed) : ℝ)) /
        (Fintype.card (T.Div → T.Seed) : ℝ) =
      (∑ rho : T.Div → T.Seed, G rho) / (Fintype.card (T.Div → T.Seed) : ℝ) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let U := {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed
  let P := {d : T.Div // d ∈ Set.range cfg.diversifiers} → T.Seed
  let e : (T.Div → T.Seed) ≃ P × U :=
    { toFun := fun rho => (fun d => rho d.1, fun d => rho d.1)
      invFun := fun p d => if hd : d ∈ Set.range cfg.diversifiers then p.1 ⟨d, hd⟩ else p.2 ⟨d, hd⟩
      left_inv := fun rho => funext fun d => by by_cases hd : d ∈ Set.range cfg.diversifiers <;> simp [hd]
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun d => by simp [d.2]) (funext fun d => by simp [d.2]) }
  intro G
  have hUpos : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.sum_div, div_div, mul_comm (Fintype.card U : ℝ)]
  have h1 : (∑ rho : T.Div → T.Seed, ∑ rhoU : U,
      G (fun d => if hd : d ∈ Set.range cfg.diversifiers then rho d else rhoU ⟨d, hd⟩)) =
      ∑ p : P × U, ∑ rhoU : U, G (e.symm (p.1, rhoU)) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hnum : (∑ rho : T.Div → T.Seed, ∑ rhoU : U,
      G (fun d => if hd : d ∈ Set.range cfg.diversifiers then rho d else rhoU ⟨d, hd⟩)) =
      (Fintype.card U : ℝ) * ∑ rho : T.Div → T.Seed, G rho := by
    rw [h1, Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    exact congrArg ((Fintype.card U : ℝ) * ·)
      ((Fintype.sum_prod_type fun p : P × U => G (e.symm p)).symm.trans
        (Fintype.sum_equiv e.symm _ G fun _ => rfl))
  rw [hnum]; field_simp [hUpos]

private theorem avg_updateRhoUnpub_eq {T : XiphosTypes} {M m : ℕ}
    [Fintype T.Div] [Fintype T.Epk] [Fintype T.ClassicalSS]
    (cfg : HonestQromConfig T M m) (F : HonestSample T m → ℝ)
    (hF : ∀ smp, 0 ≤ F smp ∧ F smp ≤ 1) :
    letI : Fintype T.Seed := T.fintypeSeed
    honestSampleAvg cfg (fun smp =>
      (∑ rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed,
        F (updateRhoUnpub cfg smp rhoU)) /
      (Fintype.card ({d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed) : ℝ)) =
    honestSampleAvg cfg F := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let U := {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed
  let upd (rho : T.Div → T.Seed) (rhoU : U) : T.Div → T.Seed :=
    fun d => if hd : d ∈ Set.range cfg.diversifiers then rho d else rhoU ⟨d, hd⟩
  let μRest :=
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
    (uniform (BitVec m)).bind fun ssBits => (uniform (BitVec m)).bind fun kBits =>
    (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
    (uniform (T.Msg × T.CtHash → BitVec m)).bind fun hSs =>
    (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
    (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).map fun hKdf =>
    (mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf)
  let mk (s : T.SecretVec) (rho : T.Div → T.Seed)
      (r : T.Msg × BitVec m × BitVec m × BitVec m × (T.Seed × T.Div → BitVec m) ×
        (T.Msg × T.CtHash → BitVec m) × (T.Seed × T.CtHash → BitVec m) × LiveKdfTbl T m) :
      HonestSample T m :=
    ⟨s, rho, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2⟩
  have hs : honestSampleDist cfg =
      cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rho => μRest.map (mk s rho) := by
    unfold honestSampleDist
    refine congrArg (cfg.secretDist.bind ·) (funext fun s =>
      congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rho => ?_))
    simp only [μRest, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, mk]
  have hinv : ∀ s rho rhoU r, updateRhoUnpub cfg (mk s rho r) rhoU = mk s (upd rho rhoU) r :=
    fun s rho rhoU r => by
      dsimp only [updateRhoUnpub, upd, mk]
      congr 1; funext d; by_cases hd : d ∈ Set.range cfg.diversifiers <;> simp only [hd, ↓reduceDIte]
  have hsplit : ∀ (G : HonestSample T m → ℝ) (hG : ∀ smp, 0 ≤ G smp ∧ G smp ≤ 1),
      honestSampleAvg cfg G =
        ∑' s : T.SecretVec, (cfg.secretDist s).toReal *
          ((∑ rho : T.Div → T.Seed, ∑' r, (μRest r).toReal * G (mk s rho r)) /
            (Fintype.card (T.Div → T.Seed) : ℝ)) := fun G hG => by
    unfold honestSampleAvg
    have hber : ∀ (p : PMF (HonestSample T m)),
        ∑' smp, (p smp).toReal * G smp =
          ((p.bind fun smp => bernoulliPMF (G smp) (hG smp).1 (hG smp).2) true).toReal := fun p => by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
      exact tsum_congr fun smp => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
    rw [hs, hber, PMF.bind_bind, PMF.bind_apply, ENNReal.tsum_toReal_eq fun s =>
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
    refine tsum_congr fun s => ?_
    rw [ENNReal.toReal_mul]; congr 1
    rw [← hber ((uniform (T.Div → T.Seed)).bind fun rho => μRest.map (mk s rho))]
    exact pmf_avg_split_uniform μRest (mk s) G hG
  rw [hsplit (fun smp => (∑ rhoU : U, F (updateRhoUnpub cfg smp rhoU)) / (Fintype.card U : ℝ))
      (fun _ => avg_mem_Icc_ihq _ fun _ => hF _), hsplit F hF]
  refine tsum_congr fun s => congrArg ((cfg.secretDist s).toReal * ·) ?_
  have hswap : ∀ rho : T.Div → T.Seed,
      (∑' r, (μRest r).toReal *
        ((∑ rhoU : U, F (updateRhoUnpub cfg (mk s rho r) rhoU)) / (Fintype.card U : ℝ))) =
      (∑ rhoU : U, ∑' r, (μRest r).toReal * F (mk s (upd rho rhoU) r)) /
        (Fintype.card U : ℝ) := fun rho => by
    simp_rw [hinv s rho, mul_div_assoc', Finset.mul_sum]
    have hsum : ∀ rhoU : U, Summable fun r => (μRest r).toReal * F (mk s (upd rho rhoU) r) :=
      fun rhoU => Summable.of_nonneg_of_le
        (fun r => mul_nonneg ENNReal.toReal_nonneg (hF _).1)
        (fun r => (mul_le_mul_of_nonneg_left (hF _).2 ENNReal.toReal_nonneg).trans_eq (mul_one _))
        (ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top))
    rw [tsum_div_const, ← Summable.tsum_finsetSum fun rhoU _ => hsum rhoU]
  simp_rw [hswap]
  exact avg_upd_unpub_rho_eq cfg (fun rho => ∑' r, (μRest r).toReal * F (mk s rho r))

/-- **Seed-and-randomness-averaged encryption spreadness.**
For every fixed secret `s`, message `msg`, and ciphertext `ct` (worst-case over `s`, `msg`, `ct`),
choosing a uniform seed `rho` and uniform FO randomness `r` produces
`pkeEncrypt r (derivePk s rho) msg = ct` with probability at most `ε`. -/
def SeedAvgUnpubSpreadBound {T : XiphosTypes} {M m : ℕ} (cfg : HonestQromConfig T M m)
    (ε : ℝ) : Prop :=
  letI : Fintype T.Seed := T.fintypeSeed
  letI : Fintype T.FoRand := T.fintypeFoRand
  letI : DecidableEq T.Ct := T.decEqCt
  ∀ (s : T.SecretVec) (msg : T.Msg) (ct : T.Ct),
    (∑ rho : T.Seed, ∑ r : T.FoRand,
      if cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct then (1 : ℝ) else 0) /
      ((Fintype.card T.Seed : ℝ) * (Fintype.card T.FoRand : ℝ)) ≤ ε

section GamesM2

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)

/-- Implicit-`H_q` Game 0 (identical to `probHonestGame0`). -/
noncomputable def probImplG0 : ℝ := probHonestGame0 cfg A b

/-- Implicit-`H_q` Game 1 (identical to `probHonestGame1`). -/
noncomputable def probImplG1 : ℝ := probHonestGame1 cfg A b

/-- Implicit-`H_q` Game 1a (`pkHashNoColl`, identical to `probHonestGame1NoColl`). -/
noncomputable def probImplG1a : ℝ := probHonestGame1NoColl cfg A b

/-- Implicit-`H_q` Game 1b: rejects any unpublished diversifier `d ∉ Set.range cfg.diversifiers`. -/
noncomputable def probImplG1b : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO)
    else 0

/-- 7-oracle table family for Game 1c, replacing `smp.hSs` with `hSsOfQ`. -/
def implG1cTables (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (hQ : T.Ct → BitVec m) :
    MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
  | .H_div => smp.hDiv
  | .H_ct => hCt
  | .H_ss => programAt (smp.challengeSsKey cfg hCt) smp.ssStarBits
      (hSsOfQ cfg smp hCt hPk (smp.programHFO cfg hPk hFO) smp.hSs hQ)
  | .H_fb => smp.hFb
  | .H_pk => hPk
  | .H_FO => smp.programHFO cfg hPk hFO
  | .H_KDF => smp.programHKdf cfg

/-- Published-only decryption oracle for Game 1c, reading `ssX` from `implG1cTables .H_ss`. -/
def decapU12PubG1cOracle (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (hQ : T.Ct → BitVec m) (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q = smp.challengeQuery cfg b then .botStage1
  else
    let tbl := cfg.codec.toTables (implG1cTables cfg smp hCt hPk hFO hQ)
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let cth := tbl .H_ct q.ctX
    let ssX := tbl .H_ss (msg, cth)
    let kEnc := tbl .H_KDF (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX)
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => .botStage1
      | some j =>
        let pkD := (smp.pubKeys cfg j).2
        let rPrime := tbl .H_FO (msg, tbl .H_pk pkD)
        if q.ctX = cfg.alg.pkeEncrypt rPrime pkD msg then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- Implicit-`H_q` Game 1c: exact `hSsOfQ` change of variables on `.H_ss`. -/
noncomputable def probImplG1c : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0

/-- Implicit-`H_q` Game 1d: decryption derives `ssX` from `programAt ct* ss* hQ q.ctX`. -/
noncomputable def probImplG1d : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
            (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
            hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0

/-- **Hops G0 → G1 → G1a.** Reuses `honest_game01_hop_prob_le` and
`honest_game1_to_noColl_prob_le`. -/
theorem impl_game0_to_game1a_prob_le :
    |probImplG0 cfg A b - probImplG1a cfg A b| ≤
      2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
        ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := by
  unfold probImplG0 probImplG1a
  have h1 := honest_game01_hop_prob_le cfg A b
  have h2 := honest_game1_to_noColl_prob_le cfg A b
  linarith [abs_sub_le (probHonestGame0 cfg A b) (probHonestGame1 cfg A b)
    (probHonestGame1NoColl cfg A b)]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- Helper: `updateRhoUnpub` does not change `pubKeys`, `honestView`, `honestGame1Tables`,
or `decapU12PubOracle`. -/
private theorem updateRhoUnpub_pubKeys (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed) (j : Fin M) :
    ((updateRhoUnpub cfg smp rhoU).pubKeys cfg j).2 = (smp.pubKeys cfg j).2 := by
  simp [updateRhoUnpub, HonestSample.pubKeys]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
private theorem updateRhoUnpub_honestView (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed) :
    honestView cfg (updateRhoUnpub cfg smp rhoU) b = honestView cfg smp b :=
  honestView_eq_of_public_eq cfg b (updateRhoUnpub_pubKeys cfg smp rhoU)
    (by
      dsimp only [HonestSample.challengeCt, HonestSample.challengePk]
      rw [updateRhoUnpub_pubKeys cfg smp rhoU]; rfl)
    rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
private theorem updateRhoUnpub_tables (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) :
    (updateRhoUnpub cfg smp rhoU).honestGame1Tables cfg hCt hPk hFO =
      smp.honestGame1Tables cfg hCt hPk hFO := by
  have hpk : (updateRhoUnpub cfg smp rhoU).challengePk cfg = smp.challengePk cfg :=
    updateRhoUnpub_pubKeys cfg smp rhoU cfg.challengeIdx
  have hct : (updateRhoUnpub cfg smp rhoU).challengeCt cfg = smp.challengeCt cfg := by
    dsimp only [HonestSample.challengeCt]; rw [hpk]; rfl
  funext i; cases i with
  | H_div => rfl
  | H_ct => rfl
  | H_ss =>
    change programAt (smp.mStar, cfg.codec.toCtHashEquiv (hCt ((updateRhoUnpub cfg smp rhoU).challengeCt cfg)))
      smp.ssStarBits smp.hSs = programAt (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg)))
      smp.ssStarBits smp.hSs
    rw [hct]
  | H_fb => rfl
  | H_pk => rfl
  | H_FO =>
    change programAt (smp.mStar, cfg.codec.toPkHashEquiv (hPk ((updateRhoUnpub cfg smp rhoU).challengePk cfg)))
      smp.rStarBits hFO = programAt (smp.mStar, cfg.codec.toPkHashEquiv (hPk (smp.challengePk cfg)))
      smp.rStarBits hFO
    rw [hpk]
  | H_KDF => rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
private theorem updateRhoUnpub_decapPub (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) :
    decapU12PubOracle cfg (updateRhoUnpub cfg smp rhoU) b hCt hPk hFO =
      decapU12PubOracle cfg smp b hCt hPk hFO := by
  funext q
  have htbl := updateRhoUnpub_tables cfg smp rhoU hCt hPk hFO
  have hpk : (updateRhoUnpub cfg smp rhoU).challengePk cfg = smp.challengePk cfg :=
    updateRhoUnpub_pubKeys cfg smp rhoU cfg.challengeIdx
  have hq : (updateRhoUnpub cfg smp rhoU).challengeQuery cfg b = smp.challengeQuery cfg b := by
    dsimp only [HonestSample.challengeQuery, HonestSample.challengeCt]; rw [hpk]; rfl
  have hpks := updateRhoUnpub_pubKeys cfg smp rhoU
  simp only [decapU12PubOracle, htbl, hq, hpks]; rfl

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
private theorem updateRhoUnpub_pkHashNoColl (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed) (hPk : T.Pk → BitVec m) :
    pkHashNoColl cfg (updateRhoUnpub cfg smp rhoU) hPk ↔ pkHashNoColl cfg smp hPk := by
  simp only [pkHashNoColl, updateRhoUnpub_pubKeys cfg smp rhoU]

/-- Abstract evaluation helper avoiding `whnf` unfolding of `branchStateAux` weights. -/
private theorem avg_eval_option_le {U S : Type*} [Fintype U] [Fintype S] [Nonempty S] [DecidableEq S]
    {α : Type*} [Fintype α] [DecidableEq α]
    (opt : Option α) (P : α → Prop) [DecidablePred P] (idx : ∀ a, ¬ P a → U → S)
    (hreg : ∀ a (ha : ¬ P a), ∃ k, IsRegularMap (idx a ha) k)
    (Q : S → Prop) [DecidablePred Q] (w : ℝ) (hw : 0 ≤ w) :
    (∑ u : U, match opt with
      | none => (0 : ℝ)
      | some a => if ha : P a then 0 else if Q (idx a ha u) then w else 0) /
      (Fintype.card U : ℝ) ≤
    (∑ s : S, if Q s then w else 0) / (Fintype.card S : ℝ) := by
  have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  cases opt with
  | none =>
    simp only [Finset.sum_const_zero, zero_div]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) hSpos.le
  | some a =>
    by_cases ha : P a
    · simp only [ha, ↓reduceDIte, Finset.sum_const_zero, zero_div]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith) hSpos.le
    · simp only [ha, ↓reduceDIte]
      obtain ⟨k, hk⟩ := hreg a ha
      exact (avg_comp_regular_eq hk (fun s : S => if Q s then w else 0)).le

/-- Predicate checking whether query `q` recovers an unpublished diversifier `d` after AEAD
decryption using `smp`'s `H_ss` and `H_KDF` tables. -/
private def recoversUnpubDiv (smp : HonestSample T m) (hCt : T.Ct → BitVec m)
    (q : DecapQuery T) : Option T.Div :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q = smp.challengeQuery cfg b then none
  else
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let cth := cfg.codec.toCtHashEquiv (hCt q.ctX)
    let ssX := cfg.codec.toSharedSecretEquiv (smp.programHSs cfg hCt (msg, cth))
    let kEnc := cfg.codec.toAeadKeyEquiv
      (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => none
    | some pt =>
      let d := cfg.alg.extractDiv pt
      match findPublishedDivIdx cfg d with
      | some _ => none
      | none => some d

/-- Auxiliary predicate for the single-seed unpublished-diversifier bad event in round `r`. -/
private def unpubBadSingle (smp : HonestSample T m) (hCt : T.Ct → BitVec m)
    (rho₀ : T.Seed) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (r : Fin qD) (qs : Fin qD → DecapQuery T) : Prop :=
  (recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
    let pkD := cfg.alg.derivePk smp.secretVec rho₀
    let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
    (qs r).ctX = cfg.alg.pkeEncrypt
      (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO (msg, cfg.codec.toPkHashEquiv (hPk pkD))))
      pkD msg

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- Pointwise difference witness: `O_real ≠ O_pub` only on an unpublished diversifier passing FO. -/
private theorem impl_g1a_to_g1b_bad_impl (smp : HonestSample T m)
    (rhoU : {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (q : DecapQuery T)
    (hne : honestDecapOracle cfg (updateRhoUnpub cfg smp rhoU) b hCt hPk hFO q ≠
      decapU12PubOracle cfg smp b hCt hPk hFO q) :
    match recoversUnpubDiv cfg b smp hCt q with
    | none => False
    | some d => ∃ hd : d ∉ Set.range cfg.diversifiers,
        let pkD := cfg.alg.derivePk smp.secretVec (rhoU ⟨d, hd⟩)
        let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
        q.ctX = cfg.alg.pkeEncrypt
          (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO
            (msg, cfg.codec.toPkHashEquiv (hPk pkD)))) pkD msg := by
  let _ : DecidableEq T.Ct := T.decEqCt
  rw [← updateRhoUnpub_decapPub cfg b smp rhoU hCt hPk hFO] at hne
  have hqeq : (updateRhoUnpub cfg smp rhoU).challengeQuery cfg b = smp.challengeQuery cfg b := by
    dsimp only [HonestSample.challengeQuery, HonestSample.challengeCt, HonestSample.challengePk]
    rw [updateRhoUnpub_pubKeys cfg smp rhoU cfg.challengeIdx]; rfl
  have htbl := updateRhoUnpub_tables cfg smp rhoU hCt hPk hFO
  by_cases hq : q = smp.challengeQuery cfg b
  · exfalso; apply hne
    simp only [honestDecapOracle, decapU12Oracle, decapU12PubOracle, hqeq, hq, ↓reduceIte]
  · simp only [honestDecapOracle, decapU12Oracle, decapU12With, decapU12PubOracle,
      hqeq, htbl, hq, ↓reduceIte] at hne
    set kEnc := cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
      (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
        cfg.codec.toSharedSecretEquiv (smp.programHSs cfg hCt
          (cfg.alg.pkeDecrypt smp.secretVec q.ctX, cfg.codec.toCtHashEquiv (hCt q.ctX)))))
    have hkeq1 : (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk hFO)) .H_KDF
        (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
          (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk hFO)) .H_ss
            (cfg.alg.pkeDecrypt (updateRhoUnpub cfg smp rhoU).secretVec q.ctX,
              (cfg.codec.toTables (smp.honestGame1Tables cfg hCt hPk hFO)) .H_ct q.ctX)) = kEnc := rfl
    cases hpt : cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none =>
      exfalso; apply hne
      simp only [hkeq1, hpt]
    | some pt =>
      cases hidx : findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | some j =>
        exfalso; apply hne
        have hd := (findPublishedDivIdx_eq_some_iff cfg _ j).mp hidx
        have hpk1 : cfg.alg.derivePk (updateRhoUnpub cfg smp rhoU).secretVec
            ((updateRhoUnpub cfg smp rhoU).rhoOf (cfg.alg.extractDiv pt)) = (smp.pubKeys cfg j).2 := by
          rw [← hd]; simp [updateRhoUnpub, HonestSample.pubKeys]
        have hpk2 : (smp.pubKeys cfg j).2 = ((updateRhoUnpub cfg smp rhoU).pubKeys cfg j).2 :=
          (updateRhoUnpub_pubKeys cfg smp rhoU j).symm
        simp only [hkeq1, hpt, hidx, hpk1, ← hpk2]; rfl
      | none =>
        have hnot : cfg.alg.extractDiv pt ∉ Set.range cfg.diversifiers :=
          (findPublishedDivIdx_eq_none_iff cfg _).mp hidx
        change match (if q = smp.challengeQuery cfg b then none
          else match cfg.alg.aeadDecrypt kEnc q.aeadCt with
          | none => none
          | some pt' => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt') with
            | some _ => none | none => some (cfg.alg.extractDiv pt')) with
          | none => False | some d => _
        simp only [hq, ↓reduceIte, hpt, hidx]
        refine ⟨hnot, ?_⟩
        by_contra hno
        apply hne
        have hpk1 : cfg.alg.derivePk (updateRhoUnpub cfg smp rhoU).secretVec
            ((updateRhoUnpub cfg smp rhoU).rhoOf (cfg.alg.extractDiv pt)) =
            cfg.alg.derivePk smp.secretVec (rhoU ⟨cfg.alg.extractDiv pt, hnot⟩) := by
          dsimp only [updateRhoUnpub]; rw [dite_eq_right hnot]
        simp only [hkeq1, hpt, hidx, hpk1]
        have hsec : (updateRhoUnpub cfg smp rhoU).secretVec = smp.secretVec := rfl
        simp only [hsec]
        change (if q.ctX = cfg.alg.pkeEncrypt
            (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO
              (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                cfg.codec.toPkHashEquiv (hPk (cfg.alg.derivePk smp.secretVec
                  (rhoU ⟨cfg.alg.extractDiv pt, hnot⟩))))))
            (cfg.alg.derivePk smp.secretVec (rhoU ⟨cfg.alg.extractDiv pt, hnot⟩))
            (cfg.alg.pkeDecrypt smp.secretVec q.ctX) then _ else U12Outcome.botStage1) =
          U12Outcome.botStage1
        exact ite_eq_right hno

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] in
/-- Programming `H_FO` on a fiber `pkh₀` outside the published public-key hashes leaves
`decapU12PubOracle` unchanged and replaces only the `.H_FO` slot of `honestGame1Tables`. -/
private theorem impl_g1a_to_g1b_fo_pub_eq
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (pkh₀ : T.PkHash)
    (hnot : letI : DecidableEq T.PkHash := T.decEqPkHash
      pkh₀ ∉ Finset.univ.image fun j : Fin M => cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))
    (rFn hFO : LiveFoTbl T m) :
    smp.honestGame1Tables cfg hCt hPk (programFiber Prod.snd pkh₀ rFn hFO) =
      mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO)
        (smp.programHFO cfg hPk (programFiber Prod.snd pkh₀ rFn hFO)) ∧
    decapU12PubOracle cfg smp b hCt hPk (programFiber Prod.snd pkh₀ rFn hFO) =
      decapU12PubOracle cfg smp b hCt hPk hFO := by
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  have hpkh_ne : ∀ j : Fin M, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2) ≠ pkh₀ :=
    fun j heq => hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq⟩)
  refine ⟨funext fun i => by cases i <;> simp [mergeTables, dropOracle,
    HonestSample.honestGame1Tables], funext fun q => ?_⟩
  simp only [decapU12PubOracle, HonestSample.honestGame1Tables, HonestOracleCodec.toTables,
    XiphosOracleCodec.toTables, HonestOracleCodec.toCodec]
  by_cases hq : q = smp.challengeQuery cfg b
  · rw [ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    set kEnc := cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
      (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
        cfg.codec.toSharedSecretEquiv (smp.programHSs cfg hCt
          (cfg.alg.pkeDecrypt smp.secretVec q.ctX, cfg.codec.toCtHashEquiv (hCt q.ctX)))))
    cases hpt : cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => simp only
    | some pt =>
      simp only
      cases hidx : findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => simp only
      | some j =>
        simp only
        have hval : smp.programHFO cfg hPk (programFiber Prod.snd pkh₀ rFn hFO)
            (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
            smp.programHFO cfg hPk hFO
            (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) := by
          by_cases hx : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = smp.challengeFoKey cfg hPk
          · rw [hx, smp.programHFO_self, smp.programHFO_self]
          · rw [smp.programHFO_ne cfg hPk _ hx, smp.programHFO_ne cfg hPk _ hx]
            exact programFiber_ne Prod.snd (hpkh_ne j) _ _
        exact congrArg (fun rBits =>
          if q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits)
              (smp.pubKeys cfg j).2 (cfg.alg.pkeDecrypt smp.secretVec q.ctX) then
            match cfg.alg.checkNote cfg.ivkC q.epk pt with
            | none => U12Outcome.botStage2
            | some n => U12Outcome.note n
          else U12Outcome.botStage1) hval

/-- First half of `impl_g1a_to_g1b_o2h_fo_le`: for fixed `(rho₀, hPk)`, collapse `vFn` to `pkh₀`,
split `pubPkhSet`, and decouple `H_FO` via `multi_hidden_fiber_event_prob_le`. -/
private theorem impl_g1a_to_g1b_o2h_fo_per_pk
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (r : Fin qD)
    (rho₀ : T.Seed) (hPk : T.Pk → BitVec m)
    (wt : (T.Pk → BitVec m) → LiveFoTbl T m → (Fin qD → DecapQuery T) → ℝ)
    (hwt_def : ∀ hPk' hFO qs, wt hPk' hFO qs =
      ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk' hFO)
        (fun _ => decapU12PubOracle cfg smp b hCt hPk' hFO) qD (le_refl qD) qs‖ ^ 2)
    (pubPkhSet : (T.Pk → BitVec m) → Finset T.PkHash)
    (hpub_def : letI : DecidableEq T.PkHash := T.decEqPkHash
      ∀ hPk', pubPkhSet hPk' =
        Finset.univ.image fun j : Fin M => cfg.codec.toPkHashEquiv (hPk' (smp.pubKeys cfg j).2))
    (B_pkFn : T.Seed → (T.Pk → BitVec m) → (T.Pk → BitVec m) → LiveFoTbl T m →
      (Fin qD → DecapQuery T) → Prop)
    [∀ rho' vFn hPk' hFO, DecidablePred (B_pkFn rho' vFn hPk' hFO)]
    (hBpk_def : letI : DecidablePred (fun s : T.Seed =>
        s ∈ Finset.univ.image fun j : Fin M => smp.rhoOf (cfg.diversifiers j)) := Classical.decPred _
      ∀ rho' vFn hPk' hFO qs, B_pkFn rho' vFn hPk' hFO qs ↔
        (rho' ∉ (Finset.univ.image fun j : Fin M => smp.rhoOf (cfg.diversifiers j)) ∧
        (recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
        let pkD := cfg.alg.derivePk smp.secretVec rho'
        let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
        (qs r).ctX = cfg.alg.pkeEncrypt
          (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk' hFO
            (msg, cfg.codec.toPkHashEquiv (vFn pkD)))) pkD msg))
    (B_pkh : T.Seed → T.PkHash → LiveFoTbl T m → (Fin qD → DecapQuery T) → Prop)
    [∀ rho' pkh₀ rFn, DecidablePred (B_pkh rho' pkh₀ rFn)]
    (hBpkh_def : ∀ rho' pkh₀ rFn qs, B_pkh rho' pkh₀ rFn qs ↔
      ((recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
        let pkD := cfg.alg.derivePk smp.secretVec rho'
        let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
        (qs r).ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (rFn (msg, pkh₀))) pkD msg)) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
      if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
      ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
    (M : ℝ) / (2 ^ m : ℝ) + 2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
    (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
      if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
      ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
       (Fintype.card T.PkHash : ℝ)) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : DecidableEq T.Pk := T.decEqPk
  have hPkpos : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFOpos : (0 : ℝ) < (Fintype.card (LiveFoTbl T m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkhpos : (0 : ℝ) < (Fintype.card T.PkHash : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hcardPkh : (Fintype.card T.PkHash : ℝ) = (2 ^ m : ℝ) := by
    exact_mod_cast HonestOracleCodec.card_pkHash_eq cfg.codec
  have hwt_nn : ∀ hPk' hFO qs, 0 ≤ wt hPk' hFO qs := fun _ _ _ => by rw [hwt_def]; exact sq_nonneg _
  have hwt_sum : ∀ hPk' hFO, ∑ qs, wt hPk' hFO qs = 1 := fun hPk' hFO => by
    simp_rw [hwt_def]; exact sum_norm_sq_branchStateAux _ _ _ _ _
  have hpubPkh_card : ∀ hPk', (pubPkhSet hPk').card ≤ M := fun hPk' => by
    rw [hpub_def]; exact Finset.card_image_le.trans_eq (Finset.card_fin M)
  have hfo_pub_eq : ∀ (hPk' : T.Pk → BitVec m) (pkh₀ : T.PkHash)
      (hnot : pkh₀ ∉ pubPkhSet hPk') (rFn hFO : LiveFoTbl T m),
      smp.honestGame1Tables cfg hCt hPk' (programFiber Prod.snd pkh₀ rFn hFO) =
        mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk' hFO) .H_FO)
          (smp.programHFO cfg hPk' (programFiber Prod.snd pkh₀ rFn hFO)) ∧
      decapU12PubOracle cfg smp b hCt hPk' (programFiber Prod.snd pkh₀ rFn hFO) =
        decapU12PubOracle cfg smp b hCt hPk' hFO :=
    fun hPk' pkh₀ hnot rFn hFO => impl_g1a_to_g1b_fo_pub_eq cfg b smp hCt hPk' pkh₀
      (by rwa [← hpub_def]) rFn hFO
  let pkD := cfg.alg.derivePk smp.secretVec rho₀
  let B_prog (pkh₀ : T.PkHash) (hFO : LiveFoTbl T m) (qs : Fin qD → DecapQuery T) : Prop :=
    (recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
      (qs r).ctX = cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO
          (cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX, pkh₀))) pkD
        (cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX)
  let _ : ∀ pkh₀ hFO, DecidablePred (B_prog pkh₀ hFO) := fun _ _ _ => Classical.propDecidable _
  have h1 : (∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
          if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
          ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
        (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
          if B_prog pkh₀ hFO qs then wt hPk hFO qs else 0) /
          ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) := by
      have hrew := avg_comp_regular_eq
        ((eval_at_isRegularMap (β := BitVec m) pkD).comp (isRegularMap_one cfg.codec.toPkHashEquiv))
        (fun pkh₀ : T.PkHash => ∑ hFO : LiveFoTbl T m, ∑ qs,
          if B_prog pkh₀ hFO qs then wt hPk hFO qs else 0)
      calc _ = ((∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
              if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
              (Fintype.card (T.Pk → BitVec m) : ℝ)) / (Fintype.card (LiveFoTbl T m) : ℝ) := by
            rw [div_div]
        _ ≤ ((∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
              if B_prog (cfg.codec.toPkHashEquiv (vFn pkD)) hFO qs then wt hPk hFO qs else 0) /
              (Fintype.card (T.Pk → BitVec m) : ℝ)) / (Fintype.card (LiveFoTbl T m) : ℝ) :=
            div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun vFn _ => Finset.sum_le_sum fun hFO _ =>
                Finset.sum_le_sum fun qs _ => by
                  by_cases hb : B_pkFn rho₀ vFn hPk hFO qs
                  · rw [ite_eq_left hb, ite_eq_left ((hBpk_def rho₀ vFn hPk hFO qs).mp hb).2]
                  · rw [ite_eq_right hb]; split_ifs <;> [exact hwt_nn _ _ _; exact le_rfl])
              hPkpos.le) hFOpos.le
        _ = _ := by rw [show (∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
              if B_prog (cfg.codec.toPkHashEquiv (vFn pkD)) hFO qs then wt hPk hFO qs else 0) /
              (Fintype.card (T.Pk → BitVec m) : ℝ) =
            (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
              if B_prog pkh₀ hFO qs then wt hPk hFO qs else 0) / (Fintype.card T.PkHash : ℝ) from
            hrew, div_div]
  have hsplit : (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
        if B_prog pkh₀ hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
      (M : ℝ) / (2 ^ m : ℝ) +
      (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) := by
    have hA : (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
          if pkh₀ ∈ pubPkhSet hPk then wt hPk hFO qs else 0) /
          ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
        (M : ℝ) / (2 ^ m : ℝ) := by
      have hs : ∀ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
          (if pkh₀ ∈ pubPkhSet hPk then wt hPk hFO qs else 0) =
          if pkh₀ ∈ pubPkhSet hPk then (Fintype.card (LiveFoTbl T m) : ℝ) else 0 := fun pkh₀ => by
        by_cases hm : pkh₀ ∈ pubPkhSet hPk
        · simp only [hm, ↓reduceIte, hwt_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
        · simp only [hm, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hcardPkh]
      calc _ = ((pubPkhSet hPk).card : ℝ) / (2 ^ m : ℝ) := by field_simp [h2pos.ne', hFOpos.ne']
        _ ≤ (M : ℝ) / (2 ^ m : ℝ) := div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (hpubPkh_card hPk)) h2pos.le
    have hpt : ∀ pkh₀ hFO qs,
        (if B_prog pkh₀ hFO qs then wt hPk hFO qs else 0) ≤
        (if pkh₀ ∈ pubPkhSet hPk then wt hPk hFO qs else 0) +
        (if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs then wt hPk hFO qs else 0) :=
      fun pkh₀ hFO qs => by
        by_cases hm : pkh₀ ∈ pubPkhSet hPk
        · rw [ite_eq_left hm]; split_ifs <;> linarith [hwt_nn hPk hFO qs]
        · rw [ite_eq_right hm, zero_add]
          have hne_x : (cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX, pkh₀) ≠
              smp.challengeFoKey cfg hPk := fun hx =>
            hm (by
              rw [hpub_def]
              exact Finset.mem_image.mpr ⟨cfg.challengeIdx, Finset.mem_univ _,
                (congrArg Prod.snd hx).symm⟩)
          have heq : B_prog pkh₀ hFO qs ↔ (pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs) := by
            rw [hBpkh_def]; dsimp only [B_prog, pkD]; rw [smp.programHFO_ne cfg hPk hFO hne_x]
            exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩
          by_cases hb : B_prog pkh₀ hFO qs
          · rw [ite_eq_left hb, ite_eq_left (heq.mp hb)]
          · rw [ite_eq_right hb, ite_eq_right (mt heq.mpr hb)]
    have hsum :
        (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
          if B_prog pkh₀ hFO qs then wt hPk hFO qs else 0) /
          ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
        (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
          ((if pkh₀ ∈ pubPkhSet hPk then wt hPk hFO qs else 0) +
           (if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs then wt hPk hFO qs else 0))) /
          ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun pkh₀ _ => Finset.sum_le_sum fun hFO _ =>
          Finset.sum_le_sum fun qs _ => hpt pkh₀ hFO qs)
        (by positivity)
    simp_rw [Finset.sum_add_distrib] at hsum; rw [add_div] at hsum; linarith [hA, hsum]
  have hresample :
      (∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) =
      (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
          wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
         (Fintype.card T.PkHash : ℝ)) := by
    have hfb : ∀ pkh₀ : T.PkHash,
        (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
          ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) =
        (∑ hFO : LiveFoTbl T m, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs then wt hPk hFO qs else 0) /
          (Fintype.card (LiveFoTbl T m) : ℝ) := fun pkh₀ => by
      rw [avg_programFiber_eq Prod.snd pkh₀ (fun hFO rFn =>
        ∑ qs, if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0)]
      have hpf : ∀ hFO rFn : LiveFoTbl T m,
          (∑ qs, if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ (programFiber Prod.snd pkh₀ hFO rFn) qs
            then wt hPk hFO qs else 0) =
          ∑ qs, if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ hFO qs then wt hPk hFO qs else 0 :=
        fun hFO rFn => Finset.sum_congr rfl fun qs _ => by
          have heq : B_pkh rho₀ pkh₀ (programFiber Prod.snd pkh₀ hFO rFn) qs ↔
              B_pkh rho₀ pkh₀ hFO qs := by
            rw [hBpkh_def, hBpkh_def]; dsimp only [programFiber]; rw [ite_eq_left rfl]
          simp only [heq]
      simp_rw [hpf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]; field_simp [hFOpos.ne']
    have hsw : (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) =
        ∑ pkh₀ : T.PkHash, ∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0 := by
      calc _ = ∑ hFO, ∑ pkh₀, ∑ rFn, ∑ qs,
            if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
              wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hsw,
      show (Fintype.card T.PkHash : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) =
        (Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card T.PkHash : ℝ) by ring,
      show (Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
        (Fintype.card T.PkHash : ℝ) = ((Fintype.card (LiveFoTbl T m) : ℝ) *
        (Fintype.card (LiveFoTbl T m) : ℝ)) * (Fintype.card T.PkHash : ℝ) by ring,
      ← div_div, ← div_div]
    refine congrArg (· / (Fintype.card T.PkHash : ℝ)) ?_
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun pkh₀ _ => (hfb pkh₀).symm
  have ho2h : ∀ (hFO rFn : LiveFoTbl T m),
      (∑ pkh₀ : T.PkHash, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
          wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
        (Fintype.card T.PkHash : ℝ) ≤
      2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      (∑ pkh₀ : T.PkHash, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
        (Fintype.card T.PkHash : ℝ) := fun hFO rFn => by
    let G_fo (pkh₀ : T.PkHash) : LiveFoTbl T m :=
      if pkh₀ ∈ pubPkhSet hPk then smp.programHFO cfg hPk hFO
      else smp.programHFO cfg hPk (programFiber Prod.snd pkh₀ rFn hFO)
    let E_fo (pkh₀ : T.PkHash) (qs : Fin qD → DecapQuery T) : Prop :=
      pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs
    let _ : ∀ pkh₀, DecidablePred (E_fo pkh₀) := fun pkh₀ qs =>
      @instDecidableAnd (pkh₀ ∉ pubPkhSet hPk) (B_pkh rho₀ pkh₀ rFn qs) _ _
    have hrewL : ∀ (pkh₀ : T.PkHash) (qs : Fin qD → DecapQuery T),
        (if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
          wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) =
        if E_fo pkh₀ qs then
          ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
            (mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO) (G_fo pkh₀))
            (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0 :=
      fun pkh₀ qs => by
        by_cases hm : pkh₀ ∈ pubPkhSet hPk
        · have h1 : ¬ (pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs) := fun h => h.1 hm
          rw [ite_eq_right h1, ite_eq_right (show ¬ E_fo pkh₀ qs from h1)]
        · obtain ⟨ht, hd⟩ := hfo_pub_eq hPk pkh₀ hm rFn hFO
          by_cases hb : pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs
          · rw [ite_eq_left hb, ite_eq_left (show E_fo pkh₀ qs from hb)]
            simp only [G_fo, hm, ↓reduceIte, hwt_def, ht, hd]
          · rw [ite_eq_right hb, ite_eq_right (show ¬ E_fo pkh₀ qs from hb)]
    have hrewR : ∀ (pkh₀ : T.PkHash) (qs : Fin qD → DecapQuery T),
        (if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) =
        if E_fo pkh₀ qs then
          ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
            (mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO)
              (smp.programHFO cfg hPk hFO))
            (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0 :=
      fun pkh₀ qs => by
        have hm : mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO)
            (smp.programHFO cfg hPk hFO) = smp.honestGame1Tables cfg hCt hPk hFO :=
          funext fun i => by cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGame1Tables]
        by_cases hb : pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs
        · rw [ite_eq_left hb, ite_eq_left (show E_fo pkh₀ qs from hb), hwt_def, hm]
        · rw [ite_eq_right hb, ite_eq_right (show ¬ E_fo pkh₀ qs from hb)]
    have hb := multi_hidden_fiber_event_prob_le
      (A.toInteractiveQAlg (honestView cfg smp b)) .H_FO Prod.snd
      (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO) G_fo
      (smp.programHFO cfg hPk hFO)
      (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) E_fo
      (fun pkh₀ x hne => by
        dsimp only [G_fo]; split_ifs
        · rfl
        · by_cases hx : x = smp.challengeFoKey cfg hPk
          · rw [hx, smp.programHFO_self, smp.programHFO_self]
          · rw [smp.programHFO_ne cfg hPk _ hx, smp.programHFO_ne cfg hPk _ hx]
            exact programFiber_ne Prod.snd hne _ _)
    rw [hcardPkh] at hb
    have hq : (totalQueryCount (A.toInteractiveQAlg (honestView cfg smp b)).sched .H_FO : ℝ) =
        (A.qRO .H_FO : ℝ) := rfl
    rw [hq] at hb
    have hb' : (∑ pkh₀ : T.PkHash, ∑ qs : Fin qD → DecapQuery T,
          if E_fo pkh₀ qs then
            ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
              (mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO) (G_fo pkh₀))
              (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0) /
          (Fintype.card T.PkHash : ℝ) ≤
        2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
        (∑ pkh₀ : T.PkHash, ∑ qs : Fin qD → DecapQuery T,
          if E_fo pkh₀ qs then
            ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
              (mergeTables .H_FO (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_FO)
                (smp.programHFO cfg hPk hFO))
              (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0) /
          (Fintype.card T.PkHash : ℝ) := by
      rw [hcardPkh]; linarith [(abs_sub_le_iff.mp hb).1]
    have hrewL_sum : (∑ pkh₀ : T.PkHash, ∑ qs : Fin qD → DecapQuery T,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
          (Fintype.card T.PkHash : ℝ) = _ :=
      congrArg (fun x : ℝ => x / (Fintype.card T.PkHash : ℝ))
        (Finset.sum_congr rfl fun pkh₀ _ => Finset.sum_congr rfl fun qs _ => hrewL pkh₀ qs)
    have hrewR_sum : (∑ pkh₀ : T.PkHash, ∑ qs : Fin qD → DecapQuery T,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
          (Fintype.card T.PkHash : ℝ) = _ :=
      congrArg (fun x : ℝ => x / (Fintype.card T.PkHash : ℝ))
        (Finset.sum_congr rfl fun pkh₀ _ => Finset.sum_congr rfl fun qs _ => hrewR pkh₀ qs)
    exact le_trans (le_of_eq hrewL_sum)
      (hb'.trans_eq (congrArg (2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) + ·) hrewR_sum.symm))
  have havg_fo :
      (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
          wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
         (Fintype.card T.PkHash : ℝ)) ≤
      2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
         (Fintype.card T.PkHash : ℝ)) := by
    have hLHS_rew : (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
          ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
           (Fintype.card T.PkHash : ℝ)) =
        (∑ hFO : LiveFoTbl T m, (∑ rFn : LiveFoTbl T m, (∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
          (Fintype.card T.PkHash : ℝ)) / (Fintype.card (LiveFoTbl T m) : ℝ)) /
          (Fintype.card (LiveFoTbl T m) : ℝ) := by
      simp_rw [← Finset.sum_div, div_div]; congr 1; ring
    have hRHS_rew : (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
          ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
           (Fintype.card T.PkHash : ℝ)) =
        (∑ hFO : LiveFoTbl T m, (∑ rFn : LiveFoTbl T m, (∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
          (Fintype.card T.PkHash : ℝ)) / (Fintype.card (LiveFoTbl T m) : ℝ)) /
          (Fintype.card (LiveFoTbl T m) : ℝ) := by
      simp_rw [← Finset.sum_div, div_div]; congr 1; ring
    rw [hLHS_rew, hRHS_rew]
    have hle_step :
        (∑ hFO : LiveFoTbl T m, (∑ rFn : LiveFoTbl T m, (∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then
            wt hPk (programFiber Prod.snd pkh₀ rFn hFO) qs else 0) /
          (Fintype.card T.PkHash : ℝ)) / (Fintype.card (LiveFoTbl T m) : ℝ)) /
          (Fintype.card (LiveFoTbl T m) : ℝ) ≤
        (∑ hFO : LiveFoTbl T m, (∑ rFn : LiveFoTbl T m,
          (2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
            (∑ pkh₀ : T.PkHash, ∑ qs,
              if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
              (Fintype.card T.PkHash : ℝ))) / (Fintype.card (LiveFoTbl T m) : ℝ)) /
          (Fintype.card (LiveFoTbl T m) : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun hFO _ =>
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun rFn _ => ho2h hFO rFn)
          hFOpos.le) hFOpos.le
    refine hle_step.trans_eq ?_
    have hinner : ∀ hFO : LiveFoTbl T m,
        (∑ rFn : LiveFoTbl T m,
          (2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
            (∑ pkh₀ : T.PkHash, ∑ qs,
              if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
              (Fintype.card T.PkHash : ℝ))) / (Fintype.card (LiveFoTbl T m) : ℝ) =
        2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
          (∑ rFn : LiveFoTbl T m,
            (∑ pkh₀ : T.PkHash, ∑ qs,
              if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
              (Fintype.card T.PkHash : ℝ)) / (Fintype.card (LiveFoTbl T m) : ℝ) := fun hFO => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        add_div, mul_div_cancel_left₀ _ hFOpos.ne']
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hFOpos.ne']
  have hfin : (∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
      if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
      ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
    (M : ℝ) / (2 ^ m : ℝ) + 2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) +
    (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
      if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
      ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
       (Fintype.card T.PkHash : ℝ)) := by
    linarith [h1, hsplit, hresample, havg_fo]
  exact hfin

omit [Fintype T.Div] [Fintype T.ClassicalSS] [Fintype T.Note] in
/-- Second half of `impl_g1a_to_g1b_o2h_fo_le`: swap sums and close the residual term via
`SeedAvgUnpubSpreadBound`. -/
private theorem impl_g1a_to_g1b_o2h_fo_res_le {εSpreadUnpub : ℝ}
    (hspread : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (r : Fin qD)
    (wt : (T.Pk → BitVec m) → LiveFoTbl T m → (Fin qD → DecapQuery T) → ℝ)
    (hwt_nn : ∀ hPk hFO qs, 0 ≤ wt hPk hFO qs)
    (hwt_sum : ∀ hPk hFO, ∑ qs, wt hPk hFO qs = 1)
    (pubPkhSet : (T.Pk → BitVec m) → Finset T.PkHash)
    (B_pkh : T.Seed → T.PkHash → LiveFoTbl T m → (Fin qD → DecapQuery T) → Prop)
    [∀ rho₀ pkh₀ rFn, DecidablePred (B_pkh rho₀ pkh₀ rFn)]
    (hBpkh_def : ∀ rho₀ pkh₀ rFn qs, B_pkh rho₀ pkh₀ rFn qs ↔
      ((recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
        let pkD := cfg.alg.derivePk smp.secretVec rho₀
        let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
        (qs r).ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (rFn (msg, pkh₀))) pkD msg)) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.PkHash := T.decEqPkHash
    (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m,
      (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
         (Fintype.card T.PkHash : ℝ))) /
      ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤ εSpreadUnpub := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : DecidableEq T.Pk := T.decEqPk
  have hSpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkpos : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFOpos : (0 : ℝ) < (Fintype.card (LiveFoTbl T m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkhpos : (0 : ℝ) < (Fintype.card T.PkHash : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hspread_pt : ∀ (hPk : T.Pk → BitVec m) (pkh₀ : T.PkHash) (qs : Fin qD → DecapQuery T),
      (∑ rho₀ : T.Seed, ∑ rFn : LiveFoTbl T m,
        if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then (1 : ℝ) else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤ εSpreadUnpub :=
    fun hPk pkh₀ qs => by
      set msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
      set ct := (qs r).ctX
      have hrew_r : ∀ rho₀ : T.Seed,
          (∑ rFn : LiveFoTbl T m,
            if ct = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (rFn (msg, pkh₀)))
                (cfg.alg.derivePk smp.secretVec rho₀) msg then (1 : ℝ) else 0) /
            (Fintype.card (LiveFoTbl T m) : ℝ) =
          (∑ rf : T.FoRand,
            if cfg.alg.pkeEncrypt rf (cfg.alg.derivePk smp.secretVec rho₀) msg = ct
            then (1 : ℝ) else 0) / (Fintype.card T.FoRand : ℝ) := fun rho₀ => by
        have h := avg_comp_regular_eq
          ((eval_at_isRegularMap (β := BitVec m) (msg, pkh₀)).comp
            (isRegularMap_one cfg.codec.toFoRandEquiv))
          (fun rf : T.FoRand => if cfg.alg.pkeEncrypt rf (cfg.alg.derivePk smp.secretVec rho₀) msg = ct
            then (1 : ℝ) else 0)
        refine Eq.trans (congrArg (· / (Fintype.card (LiveFoTbl T m) : ℝ))
          (Finset.sum_congr rfl fun rFn _ => ?_)) h
        dsimp only [Function.comp_apply]
        by_cases he : cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (rFn (msg, pkh₀)))
            (cfg.alg.derivePk smp.secretVec rho₀) msg = ct
        · rw [ite_eq_left he.symm, ite_eq_left he]
        · rw [ite_eq_right (fun h' => he h'.symm), ite_eq_right he]
      calc _ ≤ (∑ rho₀ : T.Seed, ∑ rFn : LiveFoTbl T m,
              if ct = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (rFn (msg, pkh₀)))
                  (cfg.alg.derivePk smp.secretVec rho₀) msg then (1 : ℝ) else 0) /
              ((Fintype.card T.Seed : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun rho₀ _ =>
              Finset.sum_le_sum fun rFn _ => by
                by_cases hb : pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs
                · rw [ite_eq_left hb, ite_eq_left ((hBpkh_def rho₀ pkh₀ rFn qs).mp hb.2).2]
                · rw [ite_eq_right hb]; split_ifs <;> norm_num) (by positivity)
        _ = (∑ rho₀ : T.Seed, ∑ rf : T.FoRand,
              if cfg.alg.pkeEncrypt rf (cfg.alg.derivePk smp.secretVec rho₀) msg = ct
              then (1 : ℝ) else 0) /
              ((Fintype.card T.Seed : ℝ) * (Fintype.card T.FoRand : ℝ)) := by
            rw [mul_comm (Fintype.card T.Seed : ℝ), ← div_div, Finset.sum_div]
            rw [Finset.sum_congr rfl fun rho₀ _ => hrew_r rho₀]
            rw [← Finset.sum_div, div_div, mul_comm (Fintype.card T.FoRand : ℝ)]
        _ ≤ εSpreadUnpub := hspread smp.secretVec msg ct
  have hsw :
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m,
        ∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) =
      ∑ hPk : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
        wt hPk hFO qs * ∑ rho₀ : T.Seed, ∑ rFn : LiveFoTbl T m,
          if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then (1 : ℝ) else 0 := by
    let g (rho₀ : T.Seed) (hPk : T.Pk → BitVec m) (hFO rFn : LiveFoTbl T m)
        (pkh₀ : T.PkHash) (qs : Fin qD → DecapQuery T) : ℝ :=
      if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0
    change (∑ rho₀, ∑ hPk, ∑ hFO, ∑ rFn, ∑ pkh₀, ∑ qs, g rho₀ hPk hFO rFn pkh₀ qs) = _
    calc _ = ∑ hPk, ∑ rho₀, ∑ hFO, ∑ rFn, ∑ pkh₀, ∑ qs, g rho₀ hPk hFO rFn pkh₀ qs :=
          Finset.sum_comm
      _ = ∑ hPk, ∑ hFO, ∑ rho₀, ∑ rFn, ∑ pkh₀, ∑ qs, g rho₀ hPk hFO rFn pkh₀ qs :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ hPk, ∑ hFO, ∑ rho₀, ∑ pkh₀, ∑ rFn, ∑ qs, g rho₀ hPk hFO rFn pkh₀ qs :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ hPk, ∑ hFO, ∑ pkh₀, ∑ rho₀, ∑ rFn, ∑ qs, g rho₀ hPk hFO rFn pkh₀ qs :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ hPk, ∑ hFO, ∑ pkh₀, ∑ rho₀, ∑ qs, ∑ rFn, g rho₀ hPk hFO rFn pkh₀ qs :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ hPk, ∑ hFO, ∑ pkh₀, ∑ qs, ∑ rho₀, ∑ rFn, g rho₀ hPk hFO rFn pkh₀ qs :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ :=
          Finset.sum_congr rfl fun hPk _ => Finset.sum_congr rfl fun hFO _ =>
            Finset.sum_congr rfl fun pkh₀ _ => Finset.sum_congr rfl fun qs _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rho₀ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rFn _ => ?_
              dsimp only [g]; split_ifs <;> ring
  simp_rw [← Finset.sum_div, div_div]
  rw [hsw, show (Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
      (Fintype.card T.PkHash : ℝ) * ((Fintype.card T.Seed : ℝ) *
      (Fintype.card (T.Pk → BitVec m) : ℝ)) =
    (Fintype.card T.Seed : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
      ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
       (Fintype.card T.PkHash : ℝ)) by ring, ← div_div]
  calc _ ≤ (∑ hPk : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ _pkh₀ : T.PkHash, ∑ qs,
          wt hPk hFO qs * εSpreadUnpub) /
          ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
           (Fintype.card T.PkHash : ℝ)) := by
        simp_rw [Finset.sum_div]
        refine Finset.sum_le_sum fun hPk _ => Finset.sum_le_sum fun hFO _ =>
          Finset.sum_le_sum fun pkh₀ _ => Finset.sum_le_sum fun qs _ => ?_
        rw [← div_div, mul_div_assoc, div_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hspread_pt hPk pkh₀ qs) (hwt_nn hPk hFO qs)) (by positivity)
    _ = εSpreadUnpub := by
        have hinner : ∀ (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m),
            ∑ _pkh₀ : T.PkHash, ∑ qs, wt hPk hFO qs * εSpreadUnpub =
              (Fintype.card T.PkHash : ℝ) * εSpreadUnpub := fun hPk hFO => by
          have hs : ∑ qs, wt hPk hFO qs * εSpreadUnpub = εSpreadUnpub := by
            rw [← Finset.sum_mul, hwt_sum hPk hFO, one_mul]
          simp_rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hPkpos.ne', hFOpos.ne', hPkhpos.ne']

/-- Bound the `H_FO`-decoupling + seed-and-randomness-averaged spreadness tail of Hop G1a → G1b. -/
private theorem impl_g1a_to_g1b_o2h_fo_le {εSpreadUnpub : ℝ}
    (hspread : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (r : Fin qD) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : Fintype T.PkHash := T.fintypePkHash
    letI : DecidableEq T.PkHash := T.decEqPkHash
    letI : DecidablePred (fun rho₀ : T.Seed => rho₀ ∈ Finset.univ.image fun j : Fin M => smp.rhoOf (cfg.diversifiers j)) :=
      Classical.decPred _
    let wt (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (qs : Fin qD → DecapQuery T) : ℝ :=
      ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
    let B_pkFn (rho₀ : T.Seed) (vFn : T.Pk → BitVec m) (hPk : T.Pk → BitVec m)
        (hFO : LiveFoTbl T m) (qs : Fin qD → DecapQuery T) : Prop :=
      rho₀ ∉ (Finset.univ.image fun j : Fin M => smp.rhoOf (cfg.diversifiers j)) ∧
      (recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
      let pkD := cfg.alg.derivePk smp.secretVec rho₀
      let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
      (qs r).ctX = cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO
          (msg, cfg.codec.toPkHashEquiv (vFn pkD)))) pkD msg
    letI : ∀ rho₀ vFn hPk hFO, DecidablePred (B_pkFn rho₀ vFn hPk hFO) :=
      fun _ _ _ _ _ => Classical.propDecidable _
    (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m,
      ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
      ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
       (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
    (M : ℝ) / (2 ^ m : ℝ) + 2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : DecidableEq T.Pk := T.decEqPk
  intro wt B_pkFn
  have hSpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkpos : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hwt_sum : ∀ hPk hFO, ∑ qs, wt hPk hFO qs = 1 :=
    fun hPk hFO => sum_norm_sq_branchStateAux _ _ _ _ _
  let pubPkhSet (hPk : T.Pk → BitVec m) : Finset T.PkHash :=
    Finset.univ.image fun j : Fin M => cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)
  let B_pkh (rho₀ : T.Seed) (pkh₀ : T.PkHash) (rFn : LiveFoTbl T m)
      (qs : Fin qD → DecapQuery T) : Prop :=
    (recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
      let pkD := cfg.alg.derivePk smp.secretVec rho₀
      let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
      (qs r).ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (rFn (msg, pkh₀))) pkD msg
  let _ : ∀ rho₀ pkh₀ rFn, DecidablePred (B_pkh rho₀ pkh₀ rFn) :=
    fun _ _ _ _ => Classical.propDecidable _
  let c0 : ℝ := (M : ℝ) / (2 ^ m : ℝ) + 2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ)
  let f0 (rho₀ : T.Seed) (hPk : T.Pk → BitVec m) : ℝ :=
    (∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
      if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
      ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ))
  let g0 (rho₀ : T.Seed) (hPk : T.Pk → BitVec m) : ℝ :=
    (∑ hFO : LiveFoTbl T m, ∑ rFn : LiveFoTbl T m, ∑ pkh₀ : T.PkHash, ∑ qs,
      if pkh₀ ∉ pubPkhSet hPk ∧ B_pkh rho₀ pkh₀ rFn qs then wt hPk hFO qs else 0) /
      ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) *
       (Fintype.card T.PkHash : ℝ))
  have hper_pk : ∀ (rho₀ : T.Seed) (hPk : T.Pk → BitVec m), f0 rho₀ hPk ≤ c0 + g0 rho₀ hPk :=
    fun rho₀ hPk =>
      impl_g1a_to_g1b_o2h_fo_per_pk cfg A b smp hCt r rho₀ hPk
        wt (fun _ _ _ => rfl) pubPkhSet (fun _ => rfl)
        B_pkFn (fun _ _ _ _ _ => Iff.rfl) B_pkh (fun _ _ _ _ => Iff.rfl)
  have hres_le :
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, g0 rho₀ hPk) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤ εSpreadUnpub :=
    impl_g1a_to_g1b_o2h_fo_res_le cfg b hspread smp hCt r
      wt (fun _ _ _ => sq_nonneg _) hwt_sum pubPkhSet
      B_pkh (fun _ _ _ _ => Iff.rfl)
  have hsum_top :
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m,
        ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) =
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, f0 rho₀ hPk) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
    simp_rw [f0, ← Finset.sum_div, div_div]; congr 1; ring
  have havg2 : ∀ (f g : T.Seed → (T.Pk → BitVec m) → ℝ) (c B : ℝ),
      (∀ rho₀ hPk, f rho₀ hPk ≤ c + g rho₀ hPk) →
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, g rho₀ hPk) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤ B →
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, f rho₀ hPk) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤ c + B :=
    fun f g c B hfg hg => by
      have h1 :
          (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, f rho₀ hPk) /
            ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤
          (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, (c + g rho₀ hPk)) /
            ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun rho₀ _ => Finset.sum_le_sum fun hPk _ => hfg rho₀ hPk)
          (by positivity)
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        add_div] at h1
      rw [show (Fintype.card T.Seed : ℝ) * ((Fintype.card (T.Pk → BitVec m) : ℝ) * c) /
          ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) = c by
        field_simp [hSpos.ne', hPkpos.ne']] at h1
      exact h1.trans (add_le_add le_rfl hg)
  have htest :
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, f0 rho₀ hPk) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤ c0 + εSpreadUnpub :=
    havg2 f0 g0 c0 εSpreadUnpub hper_pk hres_le
  refine le_trans (le_of_eq ?_) htest
  rw [← hsum_top]
  refine congrArg (fun x : ℝ => x / ((Fintype.card T.Seed : ℝ) *
    (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
    (Fintype.card (LiveFoTbl T m) : ℝ))) ?_
  refine Finset.sum_congr rfl fun rho₀ _ => Finset.sum_congr rfl fun hPk _ =>
    Finset.sum_congr rfl fun vFn _ => Finset.sum_congr rfl fun hFO _ =>
    Finset.sum_congr rfl fun qs _ => ?_
  by_cases h : B_pkFn rho₀ vFn hPk hFO qs
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Bound a single fixed `(hCt, r)` contribution to Hop G1a → G1b. -/
private theorem impl_g1a_to_g1b_per_round_le {εSpreadUnpub : ℝ}
    (hspread : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (r : Fin qD) :
    letI : Fintype T.Seed := T.fintypeSeed
    letI : ∀ rho₀ hPk hFO, DecidablePred (unpubBadSingle cfg b smp hCt rho₀ hPk hFO r) :=
      fun _ _ _ _ => Classical.propDecidable _
    (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m,
      ∑ qs : Fin qD → DecapQuery T,
        if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then
          ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGame1Tables cfg hCt hPk hFO)
            (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
        else 0) /
      ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
       (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
    2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Seed := T.decEqSeed; let _ : DecidableEq T.Pk := T.decEqPk
  let _ : ∀ rho₀ hPk hFO, DecidablePred (@unpubBadSingle T M m qD cfg b smp hCt rho₀ hPk hFO r) :=
    fun _ _ _ _ => Classical.propDecidable _
  have hSpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkpos : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFOpos : (0 : ℝ) < (Fintype.card (LiveFoTbl T m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hcardS : (Fintype.card T.Seed : ℝ) = (2 ^ m : ℝ) := by
    exact_mod_cast HonestOracleCodec.card_seed_eq cfg.codec
  let pubSeedSet : Finset T.Seed := Finset.univ.image fun j : Fin M => smp.rhoOf (cfg.diversifiers j)
  have hpubSeed_card : pubSeedSet.card ≤ M := Finset.card_image_le.trans_eq (Finset.card_fin M)
  let wt (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (qs : Fin qD → DecapQuery T) : ℝ :=
    ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
  have hwt_sum : ∀ hPk hFO, ∑ qs, wt hPk hFO qs = 1 :=
    fun hPk hFO => sum_norm_sq_branchStateAux _ _ _ _ _
  let B_pkFn (rho₀ : T.Seed) (vFn : T.Pk → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) (qs : Fin qD → DecapQuery T) : Prop :=
    rho₀ ∉ pubSeedSet ∧ (recoversUnpubDiv cfg b smp hCt (qs r)).isSome ∧
      let pkD := cfg.alg.derivePk smp.secretVec rho₀
      let msg := cfg.alg.pkeDecrypt smp.secretVec (qs r).ctX
      (qs r).ctX = cfg.alg.pkeEncrypt
        (cfg.codec.toFoRandEquiv (smp.programHFO cfg hPk hFO
          (msg, cfg.codec.toPkHashEquiv (vFn pkD)))) pkD msg
  let _ : ∀ rho₀ vFn hPk hFO, DecidablePred (B_pkFn rho₀ vFn hPk hFO) :=
    fun _ _ _ _ _ => Classical.propDecidable _
  have hprog_pk_eq : ∀ (rho₀ : T.Seed) (hnot : rho₀ ∉ pubSeedSet) (vFn hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m),
      smp.programHFO cfg (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO =
        smp.programHFO cfg hPk hFO ∧
      smp.honestGame1Tables cfg hCt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO =
        mergeTables .H_pk (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk)
          (programFiber cfg.alg.pkSeed rho₀ vFn hPk) ∧
      decapU12PubOracle cfg smp b hCt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO =
        decapU12PubOracle cfg smp b hCt hPk hFO := by
    intro rho₀ hnot vFn hPk hFO
    have hpub_ne : ∀ j : Fin M, cfg.alg.pkSeed (smp.pubKeys cfg j).2 ≠ rho₀ := fun j heq =>
      hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
        simpa [HonestSample.pubKeys, cfg.alg.pkSeed_derivePk] using heq⟩)
    have hpk_pub : ∀ j : Fin M, programFiber cfg.alg.pkSeed rho₀ vFn hPk (smp.pubKeys cfg j).2 =
        hPk (smp.pubKeys cfg j).2 := fun j => programFiber_ne _ (hpub_ne j) _ _
    have hfo_eq : smp.programHFO cfg (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO =
        smp.programHFO cfg hPk hFO := by
      simp [HonestSample.programHFO, HonestSample.challengeFoKey, HonestSample.challengePkh,
        HonestSample.challengePk, hpk_pub cfg.challengeIdx]
    refine ⟨hfo_eq, funext fun i => by cases i <;> simp [mergeTables, dropOracle,
      HonestSample.honestGame1Tables, hfo_eq], funext fun q => ?_⟩
    simp only [decapU12PubOracle, HonestSample.honestGame1Tables, HonestOracleCodec.toTables,
      XiphosOracleCodec.toTables, HonestOracleCodec.toCodec, hfo_eq]
    by_cases hq : q = smp.challengeQuery cfg b
    · rw [ite_eq_left hq, ite_eq_left hq]
    · rw [ite_eq_right hq, ite_eq_right hq]
      set kEnc := cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
        (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
          cfg.codec.toSharedSecretEquiv (smp.programHSs cfg hCt
            (cfg.alg.pkeDecrypt smp.secretVec q.ctX, cfg.codec.toCtHashEquiv (hCt q.ctX)))))
      cases hpt : cfg.alg.aeadDecrypt kEnc q.aeadCt with
      | none => simp only
      | some pt =>
        simp only
        cases hidx : findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
        | none => simp only
        | some j =>
          exact congrArg (fun bv =>
            if q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv
                (smp.programHFO cfg hPk hFO (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                  cfg.codec.toPkHashEquiv bv)))
                (smp.pubKeys cfg j).2 (cfg.alg.pkeDecrypt smp.secretVec q.ctX) then
              match cfg.alg.checkNote cfg.ivkC q.epk pt with
              | none => U12Outcome.botStage2
              | some n => U12Outcome.note n
            else U12Outcome.botStage1) (hpk_pub j)
  have hsplit_rho :
      (∑ rho₀ : T.Seed, ∑ hPk, ∑ hFO, ∑ qs,
        if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
      (M : ℝ) / (2 ^ m : ℝ) +
      (∑ hFO : LiveFoTbl T m, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m,
        (∑ rho₀ : T.Seed, ∑ qs,
          if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
            wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
          (Fintype.card T.Seed : ℝ)) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
    have hA : (∑ rho₀ : T.Seed, ∑ hPk, ∑ hFO, ∑ qs,
          if rho₀ ∈ pubSeedSet then wt hPk hFO qs else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (LiveFoTbl T m) : ℝ)) ≤ (M : ℝ) / (2 ^ m : ℝ) := by
      have hs : ∀ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
          (if rho₀ ∈ pubSeedSet then wt hPk hFO qs else 0) =
          if rho₀ ∈ pubSeedSet then
            (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) else 0 :=
        fun rho₀ => by
          by_cases hm : rho₀ ∈ pubSeedSet
          · simp only [hm, ↓reduceIte, hwt_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one]
          · simp only [hm, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hs, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hcardS]
      calc _ = (pubSeedSet.card : ℝ) / (2 ^ m : ℝ) := by field_simp [h2pos.ne', hPkpos.ne', hFOpos.ne']
        _ ≤ (M : ℝ) / (2 ^ m : ℝ) := div_le_div_of_nonneg_right
            (Nat.cast_le.mpr hpubSeed_card) h2pos.le
    have hpart : ∀ rho₀ hPk hFO qs,
        (if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then wt hPk hFO qs else 0) ≤
        (if rho₀ ∈ pubSeedSet then wt hPk hFO qs else 0) +
        (if B_pkFn rho₀ hPk hPk hFO qs then wt hPk hFO qs else 0) := fun rho₀ hPk hFO qs => by
      let _ := Classical.propDecidable (unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs)
      by_cases hm : rho₀ ∈ pubSeedSet
      · rw [ite_eq_left hm]
        refine le_add_of_le_of_nonneg ?_ ?_
        · by_cases hb : unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs
          · rw [ite_eq_left hb]
          · rw [ite_eq_right hb]; exact sq_nonneg _
        · by_cases hf : B_pkFn rho₀ hPk hPk hFO qs
          · rw [ite_eq_left hf]; exact sq_nonneg _
          · rw [ite_eq_right hf]
      · rw [ite_eq_right hm, zero_add]
        by_cases hb : unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs
        · rw [ite_eq_left hb, ite_eq_left (show B_pkFn rho₀ hPk hPk hFO qs from ⟨hm, hb.1, hb.2⟩)]
        · rw [ite_eq_right hb]; split_ifs <;> positivity
    have hB_eq : (∑ rho₀ : T.Seed, ∑ hPk, ∑ hFO, ∑ qs,
          if B_pkFn rho₀ hPk hPk hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (LiveFoTbl T m) : ℝ)) =
      (∑ hFO : LiveFoTbl T m, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m,
        (∑ rho₀ : T.Seed, ∑ qs,
          if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
            wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
          (Fintype.card T.Seed : ℝ)) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
      have hfb : ∀ rho₀ hFO,
          (∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m, ∑ qs,
            if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
              wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
            ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) =
          (∑ hPk : T.Pk → BitVec m, ∑ qs,
            if B_pkFn rho₀ hPk hPk hFO qs then wt hPk hFO qs else 0) /
            (Fintype.card (T.Pk → BitVec m) : ℝ) := fun rho₀ hFO => by
        rw [avg_programFiber_eq cfg.alg.pkSeed rho₀
          (fun hPk vFn => ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0)]
        have hpf : ∀ hPk vFn : T.Pk → BitVec m,
            (∑ qs, if B_pkFn rho₀ (programFiber cfg.alg.pkSeed rho₀ hPk vFn) hPk hFO qs then
              wt hPk hFO qs else 0) =
            ∑ qs, if B_pkFn rho₀ hPk hPk hFO qs then wt hPk hFO qs else 0 := fun hPk vFn =>
          Finset.sum_congr rfl fun qs _ => by
            have heq : B_pkFn rho₀ (programFiber cfg.alg.pkSeed rho₀ hPk vFn) hPk hFO qs ↔
                B_pkFn rho₀ hPk hPk hFO qs := by
              dsimp only [B_pkFn, programFiber]; rw [cfg.alg.pkSeed_derivePk, ite_eq_left rfl]
            simp only [heq]
        simp_rw [hpf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum]; field_simp [hPkpos.ne']
      symm
      simp_rw [← Finset.sum_div, div_div]
      have hsw : (∑ hFO : LiveFoTbl T m, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m,
            ∑ rho₀ : T.Seed, ∑ qs,
              if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
                wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) =
          ∑ hFO, ∑ rho₀, ∑ hPk, ∑ vFn, ∑ qs,
            if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
              wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0 :=
        Finset.sum_congr rfl fun _ _ =>
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      rw [hsw, show (Fintype.card T.Seed : ℝ) * ((Fintype.card (LiveFoTbl T m) : ℝ) *
          (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) =
        ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) *
          ((Fintype.card T.Seed : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) by ring, ← div_div]
      calc (∑ hFO : LiveFoTbl T m, ∑ rho₀ : T.Seed,
              ∑ hPk, ∑ vFn, ∑ qs,
                if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
                  wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
              ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) /
              ((Fintype.card T.Seed : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ))
          = (∑ hFO : LiveFoTbl T m, ∑ rho₀ : T.Seed,
              (∑ hPk, ∑ qs, if B_pkFn rho₀ hPk hPk hFO qs then wt hPk hFO qs else 0) /
                (Fintype.card (T.Pk → BitVec m) : ℝ)) /
              ((Fintype.card T.Seed : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) := by
            refine congrArg (· / _) ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun hFO _ => ?_
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun rho₀ _ => hfb rho₀ hFO
        _ = _ := by
            simp_rw [← Finset.sum_div, div_div]
            rw [show (Fintype.card (T.Pk → BitVec m) : ℝ) * ((Fintype.card T.Seed : ℝ) *
                (Fintype.card (LiveFoTbl T m) : ℝ)) =
              (Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
                (Fintype.card (LiveFoTbl T m) : ℝ) by ring]
            exact congrArg (· / _)
              (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))
    have hsum :
        (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
          if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then wt hPk hFO qs else 0) /
          ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
           (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
        (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m, ∑ qs,
          ((if rho₀ ∈ pubSeedSet then wt hPk hFO qs else 0) +
           (if B_pkFn rho₀ hPk hPk hFO qs then wt hPk hFO qs else 0))) /
          ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
           (Fintype.card (LiveFoTbl T m) : ℝ)) :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun rho₀ _ => Finset.sum_le_sum fun hPk _ =>
          Finset.sum_le_sum fun hFO _ => Finset.sum_le_sum fun qs _ => hpart rho₀ hPk hFO qs)
        (by positivity)
    simp_rw [Finset.sum_add_distrib] at hsum; rw [add_div] at hsum; linarith [hA, hB_eq, hsum]
  have hO2H_pk :
      (∑ hFO : LiveFoTbl T m, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m,
        (∑ rho₀ : T.Seed, ∑ qs,
          if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
            wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
          (Fintype.card T.Seed : ℝ)) /
        ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤
      2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m,
        ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) := by
    have hpt : ∀ (hFO : LiveFoTbl T m) (hPk : T.Pk → BitVec m) (vFn : T.Pk → BitVec m),
        (∑ rho₀ : T.Seed, ∑ qs,
          if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
            wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
          (Fintype.card T.Seed : ℝ) ≤
        2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ) +
        (∑ rho₀ : T.Seed, ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
          (Fintype.card T.Seed : ℝ) := fun hFO hPk vFn => by
      let G_pk (rho₀ : T.Seed) : T.Pk → BitVec m :=
        if rho₀ ∈ pubSeedSet then hPk else programFiber cfg.alg.pkSeed rho₀ vFn hPk
      let E_pk (rho₀ : T.Seed) (qs : Fin qD → DecapQuery T) : Prop := B_pkFn rho₀ vFn hPk hFO qs
      let _ : ∀ rho₀, DecidablePred (E_pk rho₀) := fun _ _ => Classical.propDecidable _
      have hrewL : ∀ (rho₀ : T.Seed) (qs : Fin qD → DecapQuery T),
          (if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
            wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) =
          if E_pk rho₀ qs then
            ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
              (mergeTables .H_pk (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk) (G_pk rho₀))
              (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0 :=
        fun rho₀ qs => by
          by_cases hm : rho₀ ∈ pubSeedSet
          · have h1 : ¬ B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs :=
              fun h => h.1 hm
            have h2 : ¬ E_pk rho₀ qs := fun h => h.1 hm
            rw [ite_eq_right h1, ite_eq_right h2]
          · obtain ⟨hfo_eq, ht, hd⟩ := hprog_pk_eq rho₀ hm vFn hPk hFO
            have hb_eq : B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs ↔
                E_pk rho₀ qs := by dsimp only [B_pkFn, E_pk]; rw [hfo_eq]
            by_cases hb : E_pk rho₀ qs
            · rw [ite_eq_left (hb_eq.mpr hb), ite_eq_left hb]
              simp only [G_pk, hm, ↓reduceIte, wt, ht, hd]
            · rw [ite_eq_right (mt hb_eq.mp hb), ite_eq_right hb]
      have hrewR : ∀ (rho₀ : T.Seed) (qs : Fin qD → DecapQuery T),
          (if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) =
          if E_pk rho₀ qs then
            ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
              (mergeTables .H_pk (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk) hPk)
              (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0 :=
        fun rho₀ qs => by
          have hm : mergeTables .H_pk (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk)
              hPk = smp.honestGame1Tables cfg hCt hPk hFO :=
            funext fun i => by cases i <;> simp [mergeTables, dropOracle, HonestSample.honestGame1Tables]
          by_cases hb : B_pkFn rho₀ vFn hPk hFO qs
          · rw [ite_eq_left hb, ite_eq_left (show E_pk rho₀ qs from hb)]; dsimp only [wt]; rw [hm]
          · rw [ite_eq_right hb, ite_eq_right (show ¬ E_pk rho₀ qs from hb)]
      have hrewL_sum : (∑ rho₀ : T.Seed, ∑ qs : Fin qD → DecapQuery T,
            if B_pkFn rho₀ vFn (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs then
              wt (programFiber cfg.alg.pkSeed rho₀ vFn hPk) hFO qs else 0) /
            (Fintype.card T.Seed : ℝ) =
          (∑ rho₀ : T.Seed, ∑ qs : Fin qD → DecapQuery T,
            if E_pk rho₀ qs then
              ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                (mergeTables .H_pk (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk) (G_pk rho₀))
                (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0) /
            (Fintype.card T.Seed : ℝ) :=
        congrArg (fun x : ℝ => x / (Fintype.card T.Seed : ℝ))
          (Finset.sum_congr rfl fun rho₀ _ => Finset.sum_congr rfl fun qs _ => hrewL rho₀ qs)
      have hrewR_sum : (∑ rho₀ : T.Seed, ∑ qs : Fin qD → DecapQuery T,
            if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
            (Fintype.card T.Seed : ℝ) =
          (∑ rho₀ : T.Seed, ∑ qs : Fin qD → DecapQuery T,
            if E_pk rho₀ qs then
              ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                (mergeTables .H_pk (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk) hPk)
                (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 else 0) /
            (Fintype.card T.Seed : ℝ) :=
        congrArg (fun x : ℝ => x / (Fintype.card T.Seed : ℝ))
          (Finset.sum_congr rfl fun rho₀ _ => Finset.sum_congr rfl fun qs _ => hrewR rho₀ qs)
      rw [hrewL_sum, hrewR_sum]
      have hb := multi_hidden_fiber_event_prob_le
        (A.toInteractiveQAlg (honestView cfg smp b)) .H_pk cfg.alg.pkSeed
        (dropOracle (smp.honestGame1Tables cfg hCt hPk hFO) .H_pk) G_pk hPk
        (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) E_pk
        (fun rho₀ pk hne => by
          dsimp only [G_pk]; split_ifs
          · rfl
          · exact programFiber_ne cfg.alg.pkSeed hne _ _)
      rw [hcardS] at hb ⊢
      have hq : (totalQueryCount (A.toInteractiveQAlg (honestView cfg smp b)).sched .H_pk : ℝ) =
          (A.qRO .H_pk : ℝ) := rfl
      rw [hq] at hb; linarith [(abs_sub_le_iff.mp hb).1]
    calc _ ≤ (∑ hFO : LiveFoTbl T m, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m,
            (2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ) +
            (∑ rho₀ : T.Seed, ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
              (Fintype.card T.Seed : ℝ))) /
            ((Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
             (Fintype.card (T.Pk → BitVec m) : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun hFO _ =>
            Finset.sum_le_sum fun hPk _ => Finset.sum_le_sum fun vFn _ => hpt hFO hPk vFn)
            (by positivity)
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, add_div]; congr 1
          · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hFOpos.ne', hPkpos.ne']
          · simp_rw [← Finset.sum_div, div_div]
            rw [show (Fintype.card T.Seed : ℝ) * ((Fintype.card (LiveFoTbl T m) : ℝ) *
                (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) =
              (Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
                (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) by ring]
            refine congrArg (· / _) ?_
            let g (hFO : LiveFoTbl T m) (hPk vFn : T.Pk → BitVec m) (rho₀ : T.Seed)
                (qs : Fin qD → DecapQuery T) : ℝ :=
              if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0
            change (∑ hFO, ∑ hPk, ∑ vFn, ∑ rho₀, ∑ qs, g hFO hPk vFn rho₀ qs) =
              ∑ rho₀, ∑ hPk, ∑ vFn, ∑ hFO, ∑ qs, g hFO hPk vFn rho₀ qs
            calc _ = ∑ hFO, ∑ hPk, ∑ rho₀, ∑ vFn, ∑ qs, g hFO hPk vFn rho₀ qs :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ hFO, ∑ rho₀, ∑ hPk, ∑ vFn, ∑ qs, g hFO hPk vFn rho₀ qs :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ rho₀, ∑ hFO, ∑ hPk, ∑ vFn, ∑ qs, g hFO hPk vFn rho₀ qs := Finset.sum_comm
              _ = ∑ rho₀, ∑ hPk, ∑ hFO, ∑ vFn, ∑ qs, g hFO hPk vFn rho₀ qs :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hfo := impl_g1a_to_g1b_o2h_fo_le cfg A b hspread smp hCt r
  dsimp only [wt, B_pkFn] at hfo
  have hfo' :
      (∑ rho₀ : T.Seed, ∑ hPk : T.Pk → BitVec m, ∑ vFn : T.Pk → BitVec m, ∑ hFO : LiveFoTbl T m,
        ∑ qs, if B_pkFn rho₀ vFn hPk hFO qs then wt hPk hFO qs else 0) /
        ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) ≤
      (M : ℝ) / (2 ^ m : ℝ) + 2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub := by
    refine le_trans (le_of_eq (congrArg (· / _) ?_)) hfo
    refine Finset.sum_congr rfl fun rho₀ _ => Finset.sum_congr rfl fun hPk _ =>
      Finset.sum_congr rfl fun vFn _ => Finset.sum_congr rfl fun hFO _ =>
      Finset.sum_congr rfl fun qs _ => ?_
    by_cases h1 : B_pkFn rho₀ vFn hPk hFO qs
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
  have hadd : 2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) =
      2 * (A.qRO .H_pk : ℝ) / Real.sqrt (2 ^ m : ℝ) +
      2 * (A.qRO .H_FO : ℝ) / Real.sqrt (2 ^ m : ℝ) := by ring
  have hM : 2 * (M : ℝ) / (2 ^ m : ℝ) = (M : ℝ) / (2 ^ m : ℝ) + (M : ℝ) / (2 ^ m : ℝ) := by ring
  linarith [hsplit_rho, hO2H_pk, hfo', hadd, hM]

/-- **Hop G1a → G1b (`O_real → decapU12PubOracle`, universal over `A`).**
Charges `qD * (2 * M / 2^m + 2 * (q_pk + q_FO) / √(2^m) + εSpreadUnpub)`, with zero `|T.Div|`
or `|T.Msg|` factor and zero `LiveHop12Witness`. -/
theorem impl_game1a_to_game1b_prob_le {εSpreadUnpub : ℝ}
    (hspread : SeedAvgUnpubSpreadBound cfg εSpreadUnpub) :
    |probImplG1a cfg A b - probImplG1b cfg A b| ≤
      (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
        2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
        εSpreadUnpub) := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : DecidableEq T.Ct := T.decEqCt
  let U := {d : T.Div // d ∉ Set.range cfg.diversifiers} → T.Seed
  let F1a (smp : HonestSample T m) := avgCtPkFo fun hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => honestDecapOracle cfg smp b hCt hPk hFO)
    else 0
  let F1b (smp : HonestSample T m) := avgCtPkFo fun hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO)
    else 0
  have hF1a_Icc : ∀ smp, 0 ≤ F1a smp ∧ F1a smp ≤ 1 := fun _ =>
    avgCtPkFo_mem_Icc_ihq _ fun _ _ _ => by
      split_ifs; exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hF1b_Icc : ∀ smp, 0 ≤ F1b smp ∧ F1b smp ≤ 1 := fun _ =>
    avgCtPkFo_mem_Icc_ihq _ fun _ _ _ => by
      split_ifs; exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  change |honestSampleAvg cfg F1a - honestSampleAvg cfg F1b| ≤ _
  rw [← avg_updateRhoUnpub_eq cfg F1a hF1a_Icc, ← avg_updateRhoUnpub_eq cfg F1b hF1b_Icc]
  refine abs_pmf_tsum_sub_le_ihq (honestSampleDist cfg) _ _ _
    (fun smp => avg_mem_Icc_ihq _ fun _ => hF1a_Icc _)
    (fun smp => avg_mem_Icc_ihq _ fun _ => hF1b_Icc _) fun smp => ?_
  let _ : ∀ hCt rho₀ hPk hFO r, DecidablePred (@unpubBadSingle T M m qD cfg b smp hCt rho₀ hPk hFO r) :=
    fun _ _ _ _ _ _ => Classical.propDecidable _
  have hUpos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : (0 : ℝ) < (Fintype.card T.Seed : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCtpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkpos : (0 : ℝ) < (Fintype.card (T.Pk → BitVec m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFOpos : (0 : ℝ) < (Fintype.card (LiveFoTbl T m) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let term (rhoU : U) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
      (r : Fin qD) (qs : Fin qD → DecapQuery T) : ℝ :=
    match recoversUnpubDiv cfg b smp hCt (qs r) with
    | none => 0
    | some d =>
      if hd : d ∈ Set.range cfg.diversifiers then 0
      else if unpubBadSingle cfg b smp hCt (rhoU ⟨d, hd⟩) hPk hFO r qs then
        ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
          (smp.honestGame1Tables cfg hCt hPk hFO)
          (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
      else 0
  have hterm_nn : ∀ rhoU hCt hPk hFO r qs, 0 ≤ term rhoU hCt hPk hFO r qs :=
    fun rhoU hCt hPk hFO r qs => by
      dsimp only [term]
      cases recoversUnpubDiv cfg b smp hCt (qs r) with
      | none => exact le_rfl
      | some d =>
        by_cases hd : d ∈ Set.range cfg.diversifiers
        · simp [hd]
        · simp only [hd, ↓reduceDIte]; split_ifs <;> positivity
  have hpt : ∀ rhoU : U,
      |F1a (updateRhoUnpub cfg smp rhoU) - F1b (updateRhoUnpub cfg smp rhoU)| ≤
      avgCtPkFo fun hCt hPk hFO => ∑ r : Fin qD, ∑ qs, term rhoU hCt hPk hFO r qs := fun rhoU => by
    dsimp only [F1a, F1b]; rw [avgCtPkFo_sub]
    unfold avgCtPkFo
    have hDpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
        (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) := by positivity
    rw [abs_div, abs_of_pos hDpos]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun hCt _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun hPk _ => (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun hFO _ => ?_) hDpos.le
    simp only [updateRhoUnpub_pkHashNoColl cfg smp rhoU hPk,
      updateRhoUnpub_honestView cfg b smp rhoU,
      updateRhoUnpub_tables cfg smp rhoU hCt hPk hFO,
      updateRhoUnpub_decapPub cfg b smp rhoU hCt hPk hFO]
    by_cases hnc : pkHashNoColl cfg smp hPk
    · simp only [hnc, ↓reduceIte]
      let BadQ (q : DecapQuery T) : Prop :=
        honestDecapOracle cfg (updateRhoUnpub cfg smp rhoU) b hCt hPk hFO q ≠
          decapU12PubOracle cfg smp b hCt hPk hFO q
      let _ : DecidablePred BadQ := Classical.decPred _
      refine (interactiveProb_sub_guarded_le_transcriptHitProb _ _ _ _ BadQ
        (fun _ h => Classical.not_not.mp h)).trans ?_
      unfold transcriptHitProb
      calc _ ≤ ∑ qs, ∑ r : Fin qD, term rhoU hCt hPk hFO r qs :=
            Finset.sum_le_sum fun qs _ => by
              by_cases hex : ∃ r : Fin qD, BadQ (qs r)
              · rcases hex with ⟨r₀, hr₀⟩; rw [ite_eq_left ⟨r₀, hr₀⟩]
                have hbi := impl_g1a_to_g1b_bad_impl cfg b smp rhoU hCt hPk hFO (qs r₀) hr₀
                have hle : ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                      (smp.honestGame1Tables cfg hCt hPk hFO)
                      (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2 ≤
                    term rhoU hCt hPk hFO r₀ qs := by
                  dsimp only [term]
                  cases hr : recoversUnpubDiv cfg b smp hCt (qs r₀) with
                  | none => simp [hr] at hbi
                  | some d =>
                    simp only [hr] at hbi; rcases hbi with ⟨hnot, hct⟩
                    simp only [hnot, ↓reduceDIte]
                    rw [ite_eq_left (show unpubBadSingle cfg b smp hCt (rhoU ⟨d, hnot⟩) hPk hFO r₀ qs from
                      ⟨by simp [hr], hct⟩)]
                exact hle.trans (Finset.single_le_sum (fun r _ => hterm_nn rhoU hCt hPk hFO r qs)
                  (Finset.mem_univ r₀))
              · rw [ite_eq_right hex]
                exact Finset.sum_nonneg fun r _ => hterm_nn rhoU hCt hPk hFO r qs
        _ = _ := Finset.sum_comm
    · simp only [hnc, ↓reduceIte, sub_self, abs_zero]
      exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun qs _ => hterm_nn rhoU hCt hPk hFO r qs
  rw [← sub_div, ← Finset.sum_sub_distrib]
  refine (abs_avg_le_avg_abs_ihq _).trans <|
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun rhoU _ => hpt rhoU) hUpos.le).trans ?_
  unfold avgCtPkFo
  have hsw1 : (∑ rhoU : U, (∑ hCt, ∑ hPk, ∑ hFO, ∑ r : Fin qD, ∑ qs, term rhoU hCt hPk hFO r qs) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (LiveFoTbl T m) : ℝ))) / (Fintype.card U : ℝ) =
      (∑ hCt, ∑ hPk, ∑ hFO, ∑ r : Fin qD, ∑ qs,
        (∑ rhoU : U, term rhoU hCt hPk hFO r qs) / (Fintype.card U : ℝ)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
         (Fintype.card (LiveFoTbl T m) : ℝ)) := by
    simp_rw [← Finset.sum_div, div_div]
    rw [mul_comm ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
      (Fintype.card (LiveFoTbl T m) : ℝ)) (Fintype.card U : ℝ)]
    refine congrArg (· / _) ?_
    trans ∑ hCt, ∑ rhoU, ∑ hPk, ∑ hFO, ∑ r, ∑ qs, term rhoU hCt hPk hFO r qs
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun hCt _ => ?_
    trans ∑ hPk, ∑ rhoU, ∑ hFO, ∑ r, ∑ qs, term rhoU hCt hPk hFO r qs
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun hPk _ => ?_
    trans ∑ hFO, ∑ rhoU, ∑ r, ∑ qs, term rhoU hCt hPk hFO r qs
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun hFO _ => ?_
    trans ∑ r, ∑ rhoU, ∑ qs, term rhoU hCt hPk hFO r qs
    · exact Finset.sum_comm
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsw1]
  have heval : ∀ hCt hPk hFO r qs,
      (∑ rhoU : U, term rhoU hCt hPk hFO r qs) / (Fintype.card U : ℝ) ≤
      (∑ rho₀ : T.Seed,
        if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then
          ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
            (smp.honestGame1Tables cfg hCt hPk hFO)
            (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
        else 0) / (Fintype.card T.Seed : ℝ) := fun hCt hPk hFO r qs => by
    let w := ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
      (smp.honestGame1Tables cfg hCt hPk hFO)
      (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
    cases hr : recoversUnpubDiv cfg b smp hCt (qs r) with
    | none =>
      have h0 : ∀ rhoU : U, term rhoU hCt hPk hFO r qs = 0 := fun _ => by simp [term, hr]
      simp_rw [h0, Finset.sum_const_zero, zero_div]
      refine div_nonneg (Finset.sum_nonneg fun rho₀ _ => ?_) hSpos.le
      by_cases hb : unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs
      · rw [ite_eq_left hb]; exact sq_nonneg _
      · rw [ite_eq_right hb]
    | some d =>
      by_cases hd : d ∈ Set.range cfg.diversifiers
      · have h0 : ∀ rhoU : U, term rhoU hCt hPk hFO r qs = 0 := fun _ => by
          dsimp only [term]; rw [hr]; dsimp only; rw [dite_eq_left hd]
        simp_rw [h0, Finset.sum_const_zero, zero_div]
        refine div_nonneg (Finset.sum_nonneg fun rho₀ _ => ?_) hSpos.le
        by_cases hb : unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs
        · rw [ite_eq_left hb]; exact sq_nonneg _
        · rw [ite_eq_right hb]
      · have hrew := avg_comp_regular_eq
          (eval_at_isRegularMap (α := {d' : T.Div // d' ∉ Set.range cfg.diversifiers})
            (β := T.Seed) ⟨d, hd⟩)
          (fun rho₀ : T.Seed =>
            if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then w else 0)
        refine le_of_eq ((congrArg (· / (Fintype.card U : ℝ)) (Finset.sum_congr rfl fun rhoU _ => by
          dsimp only [term]; rw [hr]; dsimp only; rw [dite_eq_right hd])).trans hrew)
  calc _ ≤ (∑ hCt, ∑ hPk, ∑ hFO, ∑ r : Fin qD, ∑ qs,
          (∑ rho₀ : T.Seed,
            if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then
              ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                (smp.honestGame1Tables cfg hCt hPk hFO)
                (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
            else 0) / (Fintype.card T.Seed : ℝ)) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
           (Fintype.card (LiveFoTbl T m) : ℝ)) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ =>
          Finset.sum_le_sum fun hPk _ => Finset.sum_le_sum fun hFO _ =>
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun qs _ =>
            heval hCt hPk hFO r qs) (by positivity)
    _ = (∑ hCt, ∑ r : Fin qD,
          (∑ rho₀ : T.Seed, ∑ hPk, ∑ hFO, ∑ qs,
            if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then
              ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                (smp.honestGame1Tables cfg hCt hPk hFO)
                (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
            else 0) /
          ((Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
           (Fintype.card (LiveFoTbl T m) : ℝ))) / (Fintype.card (T.Ct → BitVec m) : ℝ) := by
        simp_rw [← Finset.sum_div, div_div]
        rw [show (Fintype.card T.Seed : ℝ) * ((Fintype.card (T.Ct → BitVec m) : ℝ) *
            (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) =
          (Fintype.card T.Seed : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
            (Fintype.card (LiveFoTbl T m) : ℝ) * (Fintype.card (T.Ct → BitVec m) : ℝ) by ring]
        refine congrArg (· / _) (Finset.sum_congr rfl fun hCt _ => ?_)
        let g (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (r : Fin qD)
            (qs : Fin qD → DecapQuery T) (rho₀ : T.Seed) : ℝ :=
          if unpubBadSingle cfg b smp hCt rho₀ hPk hFO r qs then
            ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
              (smp.honestGame1Tables cfg hCt hPk hFO)
              (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO) qD (le_refl qD) qs‖ ^ 2
          else 0
        change (∑ hPk, ∑ hFO, ∑ r, ∑ qs, ∑ rho₀, g hPk hFO r qs rho₀) =
          ∑ r, ∑ rho₀, ∑ hPk, ∑ hFO, ∑ qs, g hPk hFO r qs rho₀
        calc _ = ∑ hPk, ∑ hFO, ∑ r, ∑ rho₀, ∑ qs, g hPk hFO r qs rho₀ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ hPk, ∑ r, ∑ hFO, ∑ rho₀, ∑ qs, g hPk hFO r qs rho₀ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r, ∑ hPk, ∑ hFO, ∑ rho₀, ∑ qs, g hPk hFO r qs rho₀ := Finset.sum_comm
          _ = ∑ r, ∑ hPk, ∑ rho₀, ∑ hFO, ∑ qs, g hPk hFO r qs rho₀ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ (∑ _hCt : T.Ct → BitVec m, ∑ _r : Fin qD,
          (2 * (M : ℝ) / (2 ^ m : ℝ) +
            2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
            εSpreadUnpub)) / (Fintype.card (T.Ct → BitVec m) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ =>
          Finset.sum_le_sum fun r _ => impl_g1a_to_g1b_per_round_le cfg A b hspread smp hCt r)
          hCtpos.le
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hCtpos.ne']

/-- **Hop G1b → G1c (exact equality `0` via `hSsOfQ_uniform_eq`).** -/
theorem impl_game1b_to_game1c_eq :
    probImplG1b cfg A b = probImplG1c cfg A b := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let F1 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
        (smp.honestGame1Tables cfg hCt hPk hFO)
        (fun _ => decapU12PubOracle cfg smp b hCt hPk hFO)
    else 0
  let F2 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  have hF1 : ∀ smp hCt hPk hFO, 0 ≤ F1 smp hCt hPk hFO ∧ F1 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F1]; split_ifs; exact ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ smp hCt hPk hFO, 0 ≤ F2 smp hCt hPk hFO ∧ F2 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F2]; split_ifs; exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  change honestFullAvg cfg F1 = honestFullAvg cfg F2
  let μNoSs := cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
    (uniform (BitVec m)).bind fun ssBits => (uniform (BitVec m)).bind fun kBits =>
    (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
    (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
    (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
    (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
    (uniform (LiveFoTbl T m)).map fun hFO =>
      (s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hFb, hKdf, hCt, hPk, hFO)
  let mk (c : T.SecretVec × (T.Div → T.Seed) × T.Msg × BitVec m × BitVec m × BitVec m ×
      (T.Seed × T.Div → BitVec m) × (T.Seed × T.CtHash → BitVec m) × LiveKdfTbl T m ×
      (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m) (hSs : LiveSsTbl T m) :
      HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m :=
    (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1,
      c.2.2.2.2.2.2.1, hSs, c.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.1⟩,
      c.2.2.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.2.2.2)
  have hdist : honestFullDist cfg = μNoSs.bind fun c => (uniform (LiveSsTbl T m)).map (mk c) := by
    unfold honestFullDist honestSampleDist μNoSs
    simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (cfg.secretDist.bind ·) (funext fun _ =>
      congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun _ =>
        congrArg ((uniform T.Msg).bind ·) (funext fun _ =>
          congrArg ((uniform (BitVec m)).bind ·) (funext fun _ =>
            congrArg ((uniform (BitVec m)).bind ·) (funext fun _ =>
              congrArg ((uniform (BitVec m)).bind ·) (funext fun _ =>
                congrArg ((uniform (T.Seed × T.Div → BitVec m)).bind ·) (funext fun _ => ?_)))))))
    conv_lhs =>
      rw [PMF.bind_comm]; arg 2; ext _; rw [PMF.bind_comm]; arg 2; ext _
      rw [PMF.bind_comm]; arg 2; ext _; rw [PMF.bind_comm]; arg 2; ext _
      rw [PMF.bind_comm]
    rfl
  rw [honestFullAvg_eq_bind_bernoulli cfg F1 hF1 μNoSs _ hdist,
    honestFullAvg_eq_bind_bernoulli cfg F2 hF2 μNoSs _ hdist]
  refine tsum_congr fun c => congrArg ((μNoSs c).toReal * ·) ?_
  have hr : ∀ (F : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
      LiveFoTbl T m → ℝ) (hF : ∀ smp hCt hPk hFO, 0 ≤ F smp hCt hPk hFO ∧ F smp hCt hPk hFO ≤ 1),
      (((uniform (LiveSsTbl T m)).map (mk c) |>.bind fun p =>
        bernoulliPMF (F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (hF p.1 p.2.1 p.2.2.1 p.2.2.2).1 (hF p.1 p.2.1 p.2.2.1 p.2.2.2).2) true).toReal =
      (∑ hSs : LiveSsTbl T m, let p := mk c hSs; F p.1 p.2.1 p.2.2.1 p.2.2.2) /
        (Fintype.card (LiveSsTbl T m) : ℝ) := fun F hF => by
    rw [PMF.bind_map]
    change (((uniform (LiveSsTbl T m)).bind fun hSs =>
      bernoulliPMF (let p := mk c hSs; F p.1 p.2.1 p.2.2.1 p.2.2.2)
        (hF _ _ _ _).1 (hF _ _ _ _).2) true).toReal = _
    rw [pmfBind_bernoulli_true_toReal (uniform (LiveSsTbl T m))
      (fun hSs => let p := mk c hSs; F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (fun hSs => hF _ _ _ _)]
    simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
  rw [hr F1 hF1, hr F2 hF2]
  set smp0 : HonestSample T m := (mk c (fun _ => 0#m)).1
  set hCt := c.2.2.2.2.2.2.2.2.2.1
  set hPk := c.2.2.2.2.2.2.2.2.2.2.1
  set hFO := c.2.2.2.2.2.2.2.2.2.2.2
  let tblOf (f : LiveSsTbl T m) : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m) := fun
    | .H_div => smp0.hDiv | .H_ct => hCt
    | .H_ss => programAt (smp0.challengeSsKey cfg hCt) smp0.ssStarBits f
    | .H_fb => smp0.hFb | .H_pk => hPk
    | .H_FO => smp0.programHFO cfg hPk hFO | .H_KDF => smp0.programHKdf cfg
  let orcOf (f : LiveSsTbl T m) : DecapQuery T → U12Outcome T.Note := fun q =>
    letI : DecidableEq T.Ct := T.decEqCt
    if q = smp0.challengeQuery cfg b then .botStage1
    else
      let t := cfg.codec.toTables (tblOf f)
      let msg := cfg.alg.pkeDecrypt smp0.secretVec q.ctX
      let ssX := t .H_ss (msg, t .H_ct q.ctX)
      let kEnc := t .H_KDF (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX)
      match cfg.alg.aeadDecrypt kEnc q.aeadCt with
      | none => .botStage1
      | some pt =>
        match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
        | none => .botStage1
        | some j =>
          let pkD := (smp0.pubKeys cfg j).2
          if q.ctX = cfg.alg.pkeEncrypt (t .H_FO (msg, t .H_pk pkD)) pkD msg then
            match cfg.alg.checkNote cfg.ivkC q.epk pt with
            | none => .botStage2
            | some n => .note n
          else .botStage1
  let G (f : LiveSsTbl T m) : ℝ :=
    interactiveProb (A.toInteractiveQAlg (honestView cfg smp0 b)) (tblOf f) (fun _ => orcOf f)
  have hterm_pub : ∀ hSs : LiveSsTbl T m,
      F1 (mk c hSs).1 (mk c hSs).2.1 (mk c hSs).2.2.1 (mk c hSs).2.2.2 =
        if pkHashNoColl cfg smp0 hPk then G hSs else 0 := fun hSs => by
    dsimp only [F1]
    by_cases hnc' : pkHashNoColl cfg smp0 hPk
    · rw [ite_eq_left (show pkHashNoColl cfg (mk c hSs).1 (mk c hSs).2.2.1 from hnc'), ite_eq_left hnc']
      have hview : honestView cfg (mk c hSs).1 b = honestView cfg smp0 b := rfl
      have htbl : (mk c hSs).1.honestGame1Tables cfg (mk c hSs).2.1 (mk c hSs).2.2.1 (mk c hSs).2.2.2 =
          tblOf hSs := funext fun i => by cases i <;> rfl
      have horc : decapU12PubOracle cfg (mk c hSs).1 b (mk c hSs).2.1 (mk c hSs).2.2.1 (mk c hSs).2.2.2 =
          orcOf hSs := funext fun q => by
        dsimp only [decapU12PubOracle, orcOf]; rw [htbl]
        have hqeq : (mk c hSs).1.challengeQuery cfg b = smp0.challengeQuery cfg b := rfl
        rw [hqeq]
        by_cases hq : q = smp0.challengeQuery cfg b
        · rw [ite_eq_left hq, ite_eq_left hq]
        · rw [ite_eq_right hq, ite_eq_right hq]; rfl
      rw [hview, htbl, horc]
    · rw [ite_eq_right (show ¬ pkHashNoColl cfg (mk c hSs).1 (mk c hSs).2.2.1 from hnc'), ite_eq_right hnc']
  have hterm_g1c : ∀ hSs : LiveSsTbl T m,
      F2 (mk c hSs).1 (mk c hSs).2.1 (mk c hSs).2.2.1 (mk c hSs).2.2.2 =
        if pkHashNoColl cfg smp0 hPk then
          (∑ hQ : T.Ct → BitVec m,
            G (hSsOfQ cfg smp0 hCt hPk (smp0.programHFO cfg hPk hFO) hSs hQ)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)
        else 0 := fun hSs => by
    dsimp only [F2]
    by_cases hnc' : pkHashNoColl cfg smp0 hPk
    · rw [ite_eq_left (show pkHashNoColl cfg (mk c hSs).1 (mk c hSs).2.2.1 from hnc'), ite_eq_left hnc']
      refine congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ))
        (Finset.sum_congr rfl fun hQ _ => ?_)
      have hview : honestView cfg (mk c hSs).1 b = honestView cfg smp0 b := rfl
      have htbl : implG1cTables cfg (mk c hSs).1 (mk c hSs).2.1 (mk c hSs).2.2.1 (mk c hSs).2.2.2 hQ =
          tblOf (hSsOfQ cfg smp0 hCt hPk (smp0.programHFO cfg hPk hFO) hSs hQ) :=
        funext fun i => by cases i <;> rfl
      have horc : decapU12PubG1cOracle cfg b (mk c hSs).1 (mk c hSs).2.1 (mk c hSs).2.2.1
            (mk c hSs).2.2.2 hQ =
          orcOf (hSsOfQ cfg smp0 hCt hPk (smp0.programHFO cfg hPk hFO) hSs hQ) := funext fun q => by
        dsimp only [decapU12PubG1cOracle, orcOf]; rw [htbl]
        have hqeq : (mk c hSs).1.challengeQuery cfg b = smp0.challengeQuery cfg b := rfl
        rw [hqeq]
        by_cases hq : q = smp0.challengeQuery cfg b
        · rw [ite_eq_left hq, ite_eq_left hq]
        · rw [ite_eq_right hq, ite_eq_right hq]; rfl
      rw [hview, htbl, horc]
    · rw [ite_eq_right (show ¬ pkHashNoColl cfg (mk c hSs).1 (mk c hSs).2.2.1 from hnc'), ite_eq_right hnc']
  simp_rw [hterm_pub, hterm_g1c]
  by_cases hnc : pkHashNoColl cfg smp0 hPk
  · simp only [hnc, ↓reduceIte]
    have hcov := avg_hSsOfQ_eq cfg smp0 hCt hPk (smp0.programHFO cfg hPk hFO) G
    refine hcov.symm.trans ?_
    simp_rw [← Finset.sum_div, div_div]
    rw [mul_comm (Fintype.card (LiveSsTbl T m) : ℝ) (Fintype.card (T.Ct → BitVec m) : ℝ)]
    exact congrArg (· / ((Fintype.card (T.Ct → BitVec m) : ℝ) *
      (Fintype.card (LiveSsTbl T m) : ℝ))) Finset.sum_comm
  · simp only [hnc, ↓reduceIte, Finset.sum_const_zero, zero_div]

/-- Probability that the honest challenge ciphertext fails PKE decryption under `smp.secretVec`. -/
noncomputable def pkeChallengeDfr {T : XiphosTypes}
    [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
    [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] {M m : ℕ}
    (cfg : HonestQromConfig T M m) : ℝ :=
  honestSampleAvg cfg fun smp =>
    if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then 1 else 0

/-! ### Composable single-oracle programs (`QProg`) for Hop G1c → G1d -/

section QProgSection

/-- Unitary quantum oracle program making `q` queries to a `BitVec m`-valued oracle on `X`. -/
private structure QProg (X : Type*) (m : ℕ) (Z : Type*) [Fintype X] [Fintype Z] where
  q : ℕ
  step : Fin (q + 1) → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
  step_unitary : ∀ k, IsUnitary (step k)

private def QProg.run {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (P : QProg X m Z) (H : X → BitVec m) :
    QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z) :=
  let rec go : (n : ℕ) → n ≤ P.q → (QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z))
    | 0, _ => P.step ⟨0, Nat.zero_lt_succ _⟩
    | n + 1, hn => (P.step ⟨n + 1, Nat.lt_succ_of_le hn⟩).comp
        ((bitVecXorOracle H).comp (go n (Nat.le_of_succ_le hn)))
  go P.q (le_refl P.q)

private def QProg.unitary {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)) (hU : IsUnitary U) :
    QProg X m Z where
  q := 0
  step _ := U
  step_unitary _ := hU

@[simp] private theorem QProg.run_unitary {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (U : QState (X × BitVec m × Z) →ₗ[ℂ] QState (X × BitVec m × Z)) (hU : IsUnitary U)
    (H : X → BitVec m) (ψ : QState (X × BitVec m × Z)) :
    (QProg.unitary U hU).run H ψ = U ψ := rfl

private def QProg.query {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z] : QProg X m Z where
  q := 1
  step _ := LinearMap.id
  step_unitary _ := IsUnitary.id

@[simp] private theorem QProg.run_query {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (H : X → BitVec m) (ψ : QState (X × BitVec m × Z)) :
    (QProg.query (X := X) (m := m) (Z := Z)).run H ψ = bitVecXorOracle H ψ := rfl

private def QProg.seq {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (P₁ P₂ : QProg X m Z) : QProg X m Z where
  q := P₁.q + P₂.q
  step k :=
    if h1 : k.val < P₁.q then P₁.step ⟨k.val, Nat.lt_succ_of_lt h1⟩
    else if h2 : k.val = P₁.q then
      (P₂.step ⟨0, Nat.zero_lt_succ _⟩).comp (P₁.step (Fin.last P₁.q))
    else P₂.step ⟨k.val - P₁.q, by omega⟩
  step_unitary k := by
    split_ifs with h1 h2
    · exact P₁.step_unitary _
    · exact (P₂.step_unitary _).comp (P₁.step_unitary _)
    · exact P₂.step_unitary _

private theorem QProg.run_seq_go {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (P₁ P₂ : QProg X m Z) (H : X → BitVec m) (ψ : QState (X × BitVec m × Z)) :
    (∀ (n : ℕ) (hn : n < P₁.q),
      QProg.run.go (P₁.seq P₂) H n (by change n ≤ P₁.q + P₂.q; omega) ψ =
        QProg.run.go P₁ H n (Nat.le_of_lt hn) ψ) ∧
    (∀ (j : ℕ) (hj : j ≤ P₂.q),
      QProg.run.go (P₁.seq P₂) H (P₁.q + j) (Nat.add_le_add_left hj P₁.q) ψ =
        QProg.run.go P₂ H j hj (QProg.run.go P₁ H P₁.q (le_refl P₁.q) ψ)) := by
  have hpref : ∀ (n : ℕ) (hn : n < P₁.q),
      QProg.run.go (P₁.seq P₂) H n (by change n ≤ P₁.q + P₂.q; omega) ψ =
        QProg.run.go P₁ H n (Nat.le_of_lt hn) ψ := fun n => by
    induction n with
    | zero => intro hk; simp [QProg.run.go, QProg.seq, hk]
    | succ k ih =>
      intro hk
      simp only [QProg.run.go, LinearMap.comp_apply, QProg.seq, hk, ↓reduceDIte]
      exact congrArg (fun v => P₁.step ⟨k + 1, Nat.lt_succ_of_lt hk⟩ (bitVecXorOracle H v))
        (ih (Nat.lt_of_succ_lt hk))
  refine ⟨hpref, fun j => ?_⟩
  induction j with
  | zero =>
    intro _
    rcases P₁ with ⟨q₁, st₁, hst₁⟩
    cases q₁ with
    | zero =>
      simp [QProg.run.go, QProg.seq]
    | succ k =>
      simp only [QProg.run.go, LinearMap.comp_apply, QProg.seq,
        show ¬ (k + 1 < k + 1) by omega, ↓reduceDIte]
      exact congrArg (fun v => P₂.step ⟨0, Nat.zero_lt_succ _⟩
        (st₁ (Fin.last (k + 1)) (bitVecXorOracle H v)))
        (hpref k (Nat.lt_succ_self k))
  | succ k ih =>
    intro hk
    have hgt : ¬ (P₁.q + k + 1 < P₁.q) := by omega
    have hne : P₁.q + k + 1 ≠ P₁.q := by omega
    change QProg.run.go (P₁.seq P₂) H ((P₁.q + k) + 1) _ ψ =
      QProg.run.go P₂ H (k + 1) hk (QProg.run.go P₁ H P₁.q (le_refl P₁.q) ψ)
    simp only [QProg.run.go, LinearMap.comp_apply, QProg.seq, hgt, hne, ↓reduceDIte]
    have hsub : P₁.q + k + 1 - P₁.q = k + 1 := by omega
    have hst : P₂.step ⟨P₁.q + k + 1 - P₁.q, by omega⟩ = P₂.step ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
      congrArg P₂.step (Fin.ext hsub)
    rw [hst]
    exact congrArg (fun v => P₂.step ⟨k + 1, Nat.lt_succ_of_le hk⟩ (bitVecXorOracle H v))
      (ih (Nat.le_of_succ_le hk))

@[simp] private theorem QProg.run_seq {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (P₁ P₂ : QProg X m Z) (H : X → BitVec m) (ψ : QState (X × BitVec m × Z)) :
    (P₁.seq P₂).run H ψ = P₂.run H (P₁.run H ψ) :=
  (QProg.run_seq_go P₁ P₂ H ψ).2 P₂.q (le_refl P₂.q)

private def QProg.toQAlg {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (P : QProg X m Z) (init : QState (X × BitVec m × Z)) (hinit : ‖init‖ = 1) :
    QAlg X (BitVec m) Z P.q where
  initState := init
  initState_norm := hinit
  step := P.step
  step_unitary := P.step_unitary

private theorem QProg.runQAlgBitVec_eq_run {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (P : QProg X m Z) (init : QState (X × BitVec m × Z)) (hinit : ‖init‖ = 1)
    (H : X → BitVec m) :
    runQAlgBitVec (P.toQAlg init hinit) H = P.run H init := by
  have hgo : ∀ (n : ℕ) (hn : n ≤ P.q),
      stateBeforeQueryWithAux (P.toQAlg init hinit) (bitVecXorOracle H) n hn =
        QProg.run.go P H n hn init := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [stateBeforeQueryWithAux, QProg.run.go, LinearMap.comp_apply, QProg.toQAlg]
      exact congrArg (fun v => P.step ⟨k + 1, Nat.lt_succ_of_le hk⟩ (bitVecXorOracle H v))
        (ih (Nat.le_of_succ_le hk))
  exact hgo P.q (le_refl P.q)

/-- Compile a `List` of `QProg` fragments in execution order (`hd` first). -/
private def QProg.ofList {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z] :
    List (QProg X m Z) → QProg X m Z
  | [] => QProg.unitary LinearMap.id IsUnitary.id
  | p :: ps => p.seq (QProg.ofList ps)

private theorem QProg.ofList_q {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (L : List (QProg X m Z)) : (QProg.ofList L).q = (L.map (·.q)).sum := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [QProg.ofList, QProg.seq, ih]

private theorem QProg.run_ofList_cons {X Z : Type*} {m : ℕ} [Fintype X] [Fintype Z]
    (p : QProg X m Z) (ps : List (QProg X m Z)) (H : X → BitVec m)
    (ψ : QState (X × BitVec m × Z)) :
    (QProg.ofList (p :: ps)).run H ψ = (QProg.ofList ps).run H (p.run H ψ) :=
  QProg.run_seq p (QProg.ofList ps) H ψ

/-- Dependent purification equivalence: measuring a `(z, D)` event on `decompAllLift m (runCompAlg A)`
equals the uniform average over `H : X → BitVec m` of measuring `(z, some ∘ H)` on `runQAlgBitVec A H`. -/
private theorem compressed_oracle_equiv_uniform_dep {X Z : Type*} {m q : ℕ}
    [Fintype X] [DecidableEq X] [Fintype Z]
    (A : QAlg X (BitVec m) Z q) (Bad : Z → DB X m → Prop) [DecidableRel Bad] :
    let S : Set (X × BitVec m × Z × DB X m) := {p | Bad p.2.2.1 p.2.2.2}
    measProb (coordProj S) (decompAllLift m (runCompAlg A)) =
    (∑ H : X → BitVec m,
      let SH : Set (X × BitVec m × Z) := {s | Bad s.2.2 (fun x => some (H x))}
      measProb (coordProj SH) (runQAlgBitVec A H)) / (Fintype.card (X → BitVec m) : ℝ) := by
  intro S
  have hcard_pos : (0 : ℝ) < (Fintype.card (X → BitVec m) : ℝ) := by
    rw [Fintype.card_fun, card_bitVec]; positivity
  have hinit : ∀ x y z D, decompAllLift m (compInitState A) (x, y, z, D) =
      A.initState (x, y, z) * decompAll m (QState.basis (emptyDB X m)) D := fun _ _ _ _ => by
    rw [decompAllLift_apply, decompAll_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [compInitState, tensorDB_apply]; ring
  have hstd : ∀ k : Fin (q + 1),
      (∀ D : DB X m, (¬ ∀ x : X, (D x).isSome) → ∀ x y z,
        purifiedState A (stdO m) (decompAllLift m (compInitState A)) k (x, y, z, D) = 0) ∧
      (∀ (H : X → BitVec m) (x : X) (y : BitVec m) (z : Z),
        purifiedState A (stdO m) (decompAllLift m (compInitState A)) k
          (x, y, z, fun x' => some (H x')) =
        ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) *
          stateBeforeQueryBitVec A H k (x, y, z)) := fun k =>
    Fin.induction ⟨fun D hntot x y z => by
        rw [purifiedState_zero, liftAdvOp_apply,
          show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
              decompAllLift m (compInitState A) (s.1, s.2.1, s.2.2, D)) = 0 by
            ext ⟨_, _, _⟩; simp [hinit, decompAll_emptyDB_apply, hntot], map_zero]; rfl,
      fun H x y z => by
        rw [purifiedState_zero, liftAdvOp_apply, stateBeforeQueryBitVec_zero,
          show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
              decompAllLift m (compInitState A) (s.1, s.2.1, s.2.2, fun x' => some (H x'))) =
            ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) • A.initState by
            ext ⟨_, _, _⟩; simp [hinit, decompAll_emptyDB_apply, mul_comm], map_smul]; rfl⟩
      (fun i ⟨ih_ntot, ih_tot⟩ => ⟨fun D hntot x y z => by
        rw [purifiedState_succ, liftAdvOp_apply,
          show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
              stdO m (purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc)
                (s.1, s.2.1, s.2.2, D)) = 0 by
            ext ⟨x', y', z'⟩
            change (match D x' with
              | none => purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc (x', y', z', D)
              | some v => purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc (x', y' ^^^ v, z', D)) = 0
            cases D x' <;> exact ih_ntot D hntot _ _ _, map_zero]; rfl,
      fun H x y z => by
        rw [purifiedState_succ, liftAdvOp_apply, stateBeforeQueryBitVec_succ,
          show (WithLp.toLp 2 fun s : X × BitVec m × Z =>
              stdO m (purifiedState A (stdO m) (decompAllLift m (compInitState A)) i.castSucc)
                (s.1, s.2.1, s.2.2, fun x' => some (H x'))) =
            ((1 / Real.sqrt (Fintype.card (X → BitVec m) : ℝ) : ℝ) : ℂ) •
              bitVecXorOracle H (stateBeforeQueryBitVec A H i.castSucc) by
            ext ⟨x', y', z'⟩; exact ih_tot H x' (y' ^^^ H x') z', map_smul]; rfl⟩) k
  obtain ⟨hntot, htot⟩ := hstd (Fin.last q)
  set ψstd := purifiedState A (stdO m) (decompAllLift m (compInitState A)) (Fin.last q)
  have hrun : decompAllLift m (runCompAlg A) = ψstd := decompAllLift_compStateBeforeQuery A (Fin.last q)
  unfold measProb
  have houter : ∑ p : X × BitVec m × Z × DB X m, ‖coordProj S ψstd p‖ ^ 2 =
      ∑ D : DB X m, ∑ s : X × BitVec m × Z, ‖coordProj S ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 := by
    let e : (X × BitVec m × Z × DB X m) ≃ DB X m × (X × BitVec m × Z) :=
      { toFun := fun p => (p.2.2.2, (p.1, p.2.1, p.2.2.1))
        invFun := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    calc ∑ p : X × BitVec m × Z × DB X m, ‖coordProj S ψstd p‖ ^ 2
        = ∑ q : DB X m × (X × BitVec m × Z), ‖coordProj S ψstd (q.2.1, q.2.2.1, q.2.2.2, q.1)‖ ^ 2 :=
          Fintype.sum_equiv e _ _ fun ⟨_, _, _, _⟩ => rfl
      _ = _ := Fintype.sum_prod_type _
  rw [hrun, QState.norm_sq_eq, houter]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun D : DB X m => ∀ x, (D x).isSome)]
  have hrest0 : ∑ D ∈ Finset.univ.filter (fun D : DB X m => ¬ ∀ x, (D x).isSome),
      ∑ s : X × BitVec m × Z, ‖coordProj S ψstd (s.1, s.2.1, s.2.2, D)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun ⟨x, y, z⟩ _ => by
      simp only [coordProj_apply, hntot D (Finset.mem_filter.mp hD).2 x y z, ite_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
  rw [hrest0, add_zero, (Finset.sum_bij (fun H _ => fun x => some (H x)) (fun _ _ => by simp)
    (fun _ _ _ _ h => funext fun x => Option.some.inj (congrFun h x))
    (fun D hD => let htotD := (Finset.mem_filter.mp hD).2
      ⟨fun x => Option.get (D x) (htotD x), Finset.mem_univ _, funext fun x => Option.some_get (htotD x)⟩)
    (fun _ _ => rfl)).symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [QState.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun ⟨x, y, z⟩ _ => ?_
  simp only [coordProj_apply, S, Set.mem_ofPred_eq]
  by_cases hb : Bad z (fun x' => some (H x'))
  · simp only [hb, ↓reduceIte, htot H x y z, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(Fintype.card (X → BitVec m) : ℝ)),
      div_pow, one_pow, Real.sq_sqrt hcard_pos.le]
    change _ = ‖(stateBeforeQueryBitVec A H (Fin.last q)).ofLp (x, y, z)‖ ^ 2 / _
    ring
  · simp only [hb, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]

/-- Standard-basis collision union bound for `N` conditional pairs `(c₁ k z, c₂ k z)` after
applying `decompAllLift m` to `runCompAlg A`. -/
private theorem qrom_pair_coll_union_prob_le {X Z : Type*} {m q N : ℕ}
    [Fintype X] [DecidableEq X] [Fintype Z]
    (A : QAlg X (BitVec m) Z q) (c₁ c₂ : Fin N → Z → X) :
    (∑ H : X → BitVec m,
      let SH : Set (X × BitVec m × Z) :=
        {s | ∃ k : Fin N, c₁ k s.2.2 ≠ c₂ k s.2.2 ∧ H (c₁ k s.2.2) = H (c₂ k s.2.2)}
      letI : DecidablePred (· ∈ SH) := fun _ => Classical.propDecidable _
      measProb (coordProj SH) (runQAlgBitVec A H)) / (Fintype.card (X → BitVec m) : ℝ) ≤
      16 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) + 144 * (N : ℝ) / (2 ^ m : ℝ) := by
  let Bad (z : Z) (D : DB X m) : Prop :=
    ∃ k : Fin N, c₁ k z ≠ c₂ k z ∧ ∃ v : BitVec m, D (c₁ k z) = some v ∧ D (c₂ k z) = some v
  let PairBad (k : Fin N) (z : Z) (D : DB X m) : Prop :=
    c₁ k z ≠ c₂ k z ∧ ∃ v : BitVec m, D (c₁ k z) = some v ∧ D (c₂ k z) = some v
  let _ : DecidableRel Bad := fun _ _ => Classical.propDecidable _
  let S : Set (X × BitVec m × Z × DB X m) := {p | Bad p.2.2.1 p.2.2.2}
  let _ : DecidablePred (· ∈ S) := fun _ => Classical.propDecidable _
  let PkSet (k : Fin N) : Set (X × BitVec m × Z × DB X m) := {p | PairBad k p.2.2.1 p.2.2.2}
  let _ : ∀ k, DecidablePred (· ∈ PkSet k) := fun _ _ => Classical.propDecidable _
  have heq : (∑ H : X → BitVec m,
      let SH : Set (X × BitVec m × Z) :=
        {s | ∃ k : Fin N, c₁ k s.2.2 ≠ c₂ k s.2.2 ∧ H (c₁ k s.2.2) = H (c₂ k s.2.2)}
      measProb (coordProj SH) (runQAlgBitVec A H)) / (Fintype.card (X → BitVec m) : ℝ) =
      measProb (coordProj S) (decompAllLift m (runCompAlg A)) := by
    rw [compressed_oracle_equiv_uniform_dep A Bad]
    refine congrArg (· / (Fintype.card (X → BitVec m) : ℝ))
      (Finset.sum_congr rfl fun H _ => ?_)
    have hset : ({s : X × BitVec m × Z |
          ∃ k : Fin N, c₁ k s.2.2 ≠ c₂ k s.2.2 ∧ H (c₁ k s.2.2) = H (c₂ k s.2.2)} : Set _) =
        {s : X × BitVec m × Z | Bad s.2.2 (fun x => some (H x))} :=
      Set.ext fun ⟨_, _, z⟩ => exists_congr fun k => and_congr_right fun _ =>
        ⟨fun h => ⟨H (c₁ k z), rfl, congrArg some h.symm⟩,
         fun ⟨_, h1, h2⟩ => (Option.some.inj h1).trans (Option.some.inj h2).symm⟩
    unfold measProb
    refine congrArg (‖·‖ ^ 2) (by
      ext ⟨x, y, z⟩
      have hiff : (∃ k : Fin N, c₁ k z ≠ c₂ k z ∧ H (c₁ k z) = H (c₂ k z)) ↔
          Bad z (fun x' => some (H x')) := Set.ext_iff.mp hset (x, y, z)
      rw [coordProj_apply, coordProj_apply]
      by_cases hb : Bad z (fun x' => some (H x'))
      · rw [ite_eq_left (show (x, y, z) ∈ _ from hiff.mpr hb),
            ite_eq_left (show (x, y, z) ∈ _ from hb)]
      · rw [ite_eq_right (show (x, y, z) ∉ _ from fun h => hb (hiff.mp h)),
            ite_eq_right (show (x, y, z) ∉ _ from hb)])
  refine le_trans (le_of_eq ((congrArg (· / (Fintype.card (X → BitVec m) : ℝ))
    (Finset.sum_congr rfl fun H _ => by
      dsimp only; unfold measProb; refine congrArg (‖·‖ ^ 2) (by
        ext ⟨x, y, z⟩; rw [coordProj_apply, coordProj_apply]
        by_cases h : ∃ k : Fin N, c₁ k z ≠ c₂ k z ∧ H (c₁ k z) = H (c₂ k z)
        · rw [ite_eq_left (show (x, y, z) ∈ _ from h), ite_eq_left (show (x, y, z) ∈ _ from h)]
        · rw [ite_eq_right (show (x, y, z) ∉ _ from h), ite_eq_right (show (x, y, z) ∉ _ from h)]))).trans heq)) ?_
  set φ := runCompAlg A
  set φc := dbCollisionProj φ
  set ψ0 := φ - φc
  have hnorm_φ : ‖φ‖ ^ 2 = 1 := by
    rw [show φ = compStateBeforeQuery A (Fin.last q) from rfl, norm_compStateBeforeQuery, one_pow]
  have hpy : ‖φ‖ ^ 2 = ‖φc‖ ^ 2 + ‖ψ0‖ ^ 2 :=
    (dbCollisionProj_isProj (X := X) (Z := Z) (m := m)).pythagoras φ
  have hψ0_le : ‖ψ0‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖φc‖]
  have hcoll : ‖φc‖ ^ 2 ≤ 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) := qrom_collision_prob_le A
  have hdeq : decompAllLift m φ = decompAllLift m φc + decompAllLift m ψ0 := by
    rw [← map_add, show φc + ψ0 = φ by simp [ψ0]]
  have htri : ‖coordProj S (decompAllLift m φ)‖ ^ 2 ≤
      2 * ‖coordProj S (decompAllLift m φc)‖ ^ 2 + 2 * ‖coordProj S (decompAllLift m ψ0)‖ ^ 2 := by
    rw [hdeq, map_add]
    have h := norm_add_le (coordProj S (decompAllLift m φc)) (coordProj S (decompAllLift m ψ0))
    have h2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 :=
      fun a b _ _ => by nlinarith [sq_nonneg (a - b)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (h2 _ _ (norm_nonneg _) (norm_nonneg _))
  have hpart1 : ‖coordProj S (decompAllLift m φc)‖ ^ 2 ≤ 8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) :=
    ((coordProj_isProj S).norm_sq_le _).trans <|
      ((decompAllLift_isUnitary m).norm_sq_eq φc).le.trans hcoll
  have hpair : ∀ k : Fin N,
      ‖coordProj (PkSet k) (decompAllLift m ψ0)‖ ^ 2 ≤ 72 / (2 ^ m : ℝ) := fun k => by
    let Act := {a : X × BitVec m × Z // c₁ k a.2.2 ≠ c₂ k a.2.2}
    let ψk : QState (Act × DB X m) := WithLp.toLp 2 fun p => ψ0 (p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.2)
    have hψk_norm : ‖ψk‖ ^ 2 ≤ ‖ψ0‖ ^ 2 := by
      rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type]
      have hrhs : ∑ p : X × BitVec m × Z × DB X m, ‖ψ0 p‖ ^ 2 =
          ∑ a : X × BitVec m × Z, ∑ D : DB X m, ‖ψ0 (a.1, a.2.1, a.2.2, D)‖ ^ 2 := by
        simp_rw [Fintype.sum_prod_type]
      rw [hrhs]
      calc ∑ a : Act, ∑ D : DB X m, ‖ψk (a, D)‖ ^ 2
          = ∑ a ∈ Finset.univ.filter (fun a : X × BitVec m × Z => c₁ k a.2.2 ≠ c₂ k a.2.2),
              ∑ D : DB X m, ‖ψ0 (a.1, a.2.1, a.2.2, D)‖ ^ 2 :=
            Finset.sum_bij (fun a _ => a.1) (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ a : X × BitVec m × Z, ∑ D : DB X m, ‖ψ0 (a.1, a.2.1, a.2.2, D)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound := norm_sq_eq_pair_decompAllOnDB_le (A := Act) (X := X) (m := m)
      (fun a => c₁ k a.1.2.2) (fun a => c₂ k a.1.2.2) (fun a => a.2) ψk
    let PeqSet : Set (Act × DB X m) :=
      {q | ∃ v : BitVec m, q.2 (c₁ k q.1.1.2.2) = some v ∧ q.2 (c₂ k q.1.1.2.2) = some v}
    let _ : DecidablePred (· ∈ PeqSet) := fun _ => Classical.propDecidable _
    have hzero : ‖coordProj PeqSet ψk‖ ^ 2 = 0 := by
      rw [QState.norm_sq_eq]
      refine Finset.sum_eq_zero fun ⟨⟨⟨x, y, z⟩, ha⟩, D⟩ _ => ?_
      rw [coordProj_apply]
      by_cases h : ∃ v : BitVec m, D (c₁ k z) = some v ∧ D (c₂ k z) = some v
      · have hcol : dbHasCollision D := by
          rcases h with ⟨v, h1, h2⟩; exact ⟨c₁ k z, c₂ k z, ha, v, h1, h2⟩
        have hψ0_0 : ψ0 (x, y, z, D) = 0 := by
          change φ (x, y, z, D) - dbCollisionProj φ (x, y, z, D) = 0
          simp [dbCollisionProj, dbPropProj, coordProj_apply, hcol]
        rw [ite_eq_left (show (⟨⟨x, y, z⟩, ha⟩, D) ∈ PeqSet from h)]; simp [ψk, hψ0_0]
      · rw [ite_eq_right (show (⟨⟨x, y, z⟩, ha⟩, D) ∉ PeqSet from h), norm_zero,
            zero_pow (by norm_num : 2 ≠ 0)]
    have hlhs : ‖coordProj (PkSet k) (decompAllLift m ψ0)‖ ^ 2 =
        ‖coordProj PeqSet (decompAllOnDB m ψk)‖ ^ 2 := by
      rw [QState.norm_sq_eq, QState.norm_sq_eq]
      have hl : ∑ p : X × BitVec m × Z × DB X m, ‖coordProj (PkSet k) (decompAllLift m ψ0) p‖ ^ 2 =
          ∑ a : X × BitVec m × Z, ∑ D : DB X m,
            ‖coordProj (PkSet k) (decompAllLift m ψ0) (a.1, a.2.1, a.2.2, D)‖ ^ 2 := by
        let e : (X × BitVec m × Z × DB X m) ≃ (X × BitVec m × Z) × DB X m :=
          { toFun := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2)
            invFun := fun q => (q.1.1, q.1.2.1, q.1.2.2, q.2)
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
        calc ∑ p : X × BitVec m × Z × DB X m, ‖coordProj (PkSet k) (decompAllLift m ψ0) p‖ ^ 2
            = ∑ q : (X × BitVec m × Z) × DB X m,
                ‖coordProj (PkSet k) (decompAllLift m ψ0) (q.1.1, q.1.2.1, q.1.2.2, q.2)‖ ^ 2 :=
              Fintype.sum_equiv e _ _ fun ⟨_, _, _, _⟩ => rfl
          _ = _ := Fintype.sum_prod_type _
      rw [hl]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : X × BitVec m × Z => c₁ k a.2.2 ≠ c₂ k a.2.2)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : X × BitVec m × Z => ¬ c₁ k a.2.2 ≠ c₂ k a.2.2),
          ∑ D : DB X m, ‖coordProj (PkSet k) (decompAllLift m ψ0) (a.1, a.2.1, a.2.2, D)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun D _ => by
          have hna := (Finset.mem_filter.mp ha).2
          rw [coordProj_apply, ite_eq_right (show (a.1, a.2.1, a.2.2, D) ∉ PkSet k from fun hp => hna hp.1),
            norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨a, ha⟩ _ => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        (fun a ha => Finset.sum_congr rfl fun D _ => by
          have hna := (Finset.mem_filter.mp ha).2
          have hd : decompAllLift m ψ0 (a.1, a.2.1, a.2.2, D) =
              decompAllOnDB m ψk (⟨a, hna⟩, D) := by
            rw [decompAllLift_apply, decompAllOnDB_apply]
          rw [coordProj_apply, coordProj_apply]
          by_cases he : ∃ v : BitVec m, D (c₁ k a.2.2) = some v ∧ D (c₂ k a.2.2) = some v
          · rw [ite_eq_left (show (a.1, a.2.1, a.2.2, D) ∈ PkSet k from ⟨hna, he⟩),
                ite_eq_left (show (⟨a, hna⟩, D) ∈ PeqSet from he), hd]
          · rw [ite_eq_right (show (a.1, a.2.1, a.2.2, D) ∉ PkSet k from fun hp => he hp.2),
                ite_eq_right (show (⟨a, hna⟩, D) ∉ PeqSet from he)])
    rw [hlhs]
    have hb_eq : ‖coordProj PeqSet (decompAllOnDB m ψk)‖ ^ 2 ≤
        2 * ‖coordProj PeqSet ψk‖ ^ 2 + (72 / (2 ^ m : ℝ)) * ‖ψk‖ ^ 2 := by
      have heq_p : ∀ (ξ : QState (Act × DB X m)) (d₁ d₂ : DecidablePred (· ∈ PeqSet)),
          ‖@coordProj _ PeqSet d₁ ξ‖ ^ 2 = ‖@coordProj _ PeqSet d₂ ξ‖ ^ 2 :=
        fun ξ d₁ d₂ => congrArg (‖·‖ ^ 2) (by
          ext q; rw [coordProj_apply, coordProj_apply]
          by_cases hq : q ∈ PeqSet <;> simp [hq])
      dsimp only at hbound
      refine le_trans (le_of_eq (heq_p _ _ _)) (hbound.trans (le_of_eq ?_))
      rw [heq_p _ _ _]
    calc _ ≤ 2 * 0 + (72 / (2 ^ m : ℝ)) * ‖ψk‖ ^ 2 := by linarith [hb_eq, hzero]
      _ ≤ (72 / (2 ^ m : ℝ)) * 1 := by
          have := mul_le_mul_of_nonneg_left (hψk_norm.trans hψ0_le)
            (by positivity : (0 : ℝ) ≤ 72 / (2 ^ m : ℝ))
          linarith
      _ = 72 / (2 ^ m : ℝ) := mul_one _
  have hpart2 : ‖coordProj S (decompAllLift m ψ0)‖ ^ 2 ≤ 72 * (N : ℝ) / (2 ^ m : ℝ) := by
    have hunion : ‖coordProj S (decompAllLift m ψ0)‖ ^ 2 ≤
        ∑ k : Fin N, ‖coordProj (PkSet k) (decompAllLift m ψ0)‖ ^ 2 := by
      simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [coordProj_apply]
      by_cases hb : Bad p.2.2.1 p.2.2.2
      · rcases hb with ⟨k₀, hk₀⟩
        have hle := Finset.single_le_sum
          (f := fun k : Fin N => ‖coordProj (PkSet k) (decompAllLift m ψ0) p‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k₀)
        rw [ite_eq_left (show p ∈ S from ⟨k₀, hk₀⟩)]
        exact (le_of_eq (by rw [coordProj_apply, ite_eq_left (show p ∈ PkSet k₀ from hk₀)])).trans hle
      · rw [ite_eq_right (show p ∉ S from hb), norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hunion.trans <| (Finset.sum_le_sum fun k _ => hpair k).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  unfold measProb
  have harith : 2 * (8 * (q : ℝ) ^ 3 / (2 ^ m : ℝ)) + 2 * (72 * (N : ℝ) / (2 ^ m : ℝ)) =
      16 * (q : ℝ) ^ 3 / (2 ^ m : ℝ) + 144 * (N : ℝ) / (2 ^ m : ℝ) := by ring
  linarith [htri, hpart1, hpart2, harith]

end QProgSection

/-! ### Hop G1c → G1d: switching `ssX` from `hSsOfQ` to `programAt ct* ss* hQ` -/

section Hop1cd

private theorem involUnitary_isUnitary_ihq {α : Type*} [Fintype α] {f : α → α}
    (hf : ∀ x, f (f x) = x) : IsUnitary (involUnitary f) := fun ψ φ => by
  let he : α ≃ α := ⟨f, f, hf, hf⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv he _ _ fun x => ?_
  rw [involUnitary_apply, involUnitary_apply]; rfl

/-- Ancilla + host register state when compiling an interactive `XiphosOracleId` adversary
onto its `.H_ct` oracle. -/
private abbrev HctHostZ (T : XiphosTypes) (M m qD : ℕ) (W : Type) :=
  PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD ×
    (Fin (M + 1) → BitVec m)

private abbrev HctFullState (T : XiphosTypes) (M m qD : ℕ) (W : Type) :=
  T.Ct × BitVec m × HctHostZ T M m qD W

section HctCompiler

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Ct] [DecidableEq T.Ct] [Fintype T.Div] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed]

/-- Tensor a purified state with zeroed `(x_q, y_q) = (ct0, 0#m)` and `anc = 0`. -/
private def hctLiftState (ct0 : T.Ct)
    (ψ : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    QState (HctFullState T M m qD W) :=
  WithLp.toLp 2 fun s =>
    if s.1 = ct0 ∧ s.2.1 = 0#m ∧ s.2.2.2 = (fun _ => 0#m) then ψ s.2.2.1 else 0

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctLiftState_norm (ct0 : T.Ct)
    (ψ : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    ‖hctLiftState (M := M) ct0 ψ‖ = ‖ψ‖ := by
  have hsq : ‖hctLiftState (M := M) ct0 ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single ct0]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single 0#m]
      · rw [Fintype.sum_prod_type_right, Finset.sum_eq_single (fun _ : Fin (M + 1) => 0#m)]
        · exact Finset.sum_congr rfl fun _ _ => by simp [hctLiftState]
        · intro anc _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hctLiftState, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hne; rw [Fintype.sum_prod_type_right]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hctLiftState, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hne; rw [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [Fintype.sum_prod_type_right]
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hctLiftState, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  nlinarith [norm_nonneg (hctLiftState (M := M) ct0 ψ), norm_nonneg ψ]

/-- Lift a unitary acting on `PurifiedReg` to `HctFullState`, leaving `(x_q, y_q, anc)` fixed. -/
private def hctLiftOp
    (U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    QState (HctFullState T M m qD W) →ₗ[ℂ] QState (HctFullState T M m qD W) where
  toFun ψ := WithLp.toLp 2 fun s =>
    U (WithLp.toLp 2 fun p => ψ (s.1, s.2.1, p, s.2.2.2)) s.2.2.1
  map_add' ψ φ := by
    ext ⟨x, y, p, anc⟩
    change U (WithLp.toLp 2 (fun p' => ψ (x, y, p', anc)) +
      WithLp.toLp 2 (fun p' => φ (x, y, p', anc))) p = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨x, y, p, anc⟩
    change U (c • WithLp.toLp 2 (fun p' => ψ (x, y, p', anc))) p = _
    rw [map_smul]; rfl

omit [DecidableEq T.Ct] [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctLiftOp_isUnitary
    {U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)}
    (hU : IsUnitary U) : IsUnitary (hctLiftOp (M := M) U) := by
  intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun anc _ => ?_
  have hfib := hU (WithLp.toLp 2 fun p => ψ (x, y, p, anc))
    (WithLp.toLp 2 fun p => φ (x, y, p, anc))
  rw [PiLp.inner_apply, PiLp.inner_apply] at hfib
  exact hfib

omit [Fintype T.Ct] [Fintype T.Div] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctLiftOp_hctLiftState (ct0 : T.Ct)
    (U : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD) →ₗ[ℂ]
      QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD))
    (ψ : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    hctLiftOp (M := M) U (hctLiftState (M := M) ct0 ψ) = hctLiftState (M := M) ct0 (U ψ) := by
  ext ⟨x, y, p, anc⟩
  by_cases h : x = ct0 ∧ y = 0#m ∧ anc = fun _ => 0#m
  · have heq : (WithLp.toLp 2 fun p' => hctLiftState (M := M) ct0 ψ (x, y, p', anc)) = ψ := by
      ext p'; simp [hctLiftState, h]
    change U (WithLp.toLp 2 fun p' => hctLiftState (M := M) ct0 ψ (x, y, p', anc)) p = _
    rw [heq]; simp [hctLiftState, h]
  · have heq : (WithLp.toLp 2 fun p' => hctLiftState (M := M) ct0 ψ (x, y, p', anc)) = 0 := by
      ext p'; simp [hctLiftState, h]
    change U (WithLp.toLp 2 fun p' => hctLiftState (M := M) ct0 ψ (x, y, p', anc)) p = _
    rw [heq, map_zero]; simp [hctLiftState, h]

/-- Swap the host `(x_q, y_q)` pair with `(reg .H_ct)`. -/
private def hctSwapCtReg :
    QState (HctFullState T M m qD W) →ₗ[ℂ] QState (HctFullState T M m qD W) :=
  involUnitary fun ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩ =>
    ((reg .H_ct).1, (reg .H_ct).2,
      ⟨⟨Function.update reg .H_ct (x, y), w⟩, rec⟩, anc)

omit [DecidableEq T.Ct] [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctSwapCtReg_isUnitary :
    IsUnitary (hctSwapCtReg (T := T) (M := M) (m := m) (qD := qD) (W := W)) :=
  involUnitary_isUnitary_ihq fun ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩ => by
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

/-- Swap `x_q` via `swapVal ct0 (pts (reg .H_ss).1 k)` and swap `y_q` with `anc k`. -/
private def hctSwapSlot (ct0 : T.Ct) (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (k : Fin (M + 1)) :
    QState (HctFullState T M m qD W) →ₗ[ℂ] QState (HctFullState T M m qD W) :=
  involUnitary fun ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩ =>
    (swapVal ct0 (pts (reg .H_ss).1 k) x, anc k,
      ⟨⟨reg, w⟩, rec⟩, Function.update anc k y)

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctSwapSlot_isUnitary (ct0 : T.Ct)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct) (k : Fin (M + 1)) :
    IsUnitary (hctSwapSlot (T := T) (M := M) (m := m) (qD := qD) (W := W) ct0 pts k) :=
  involUnitary_isUnitary_ihq fun ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩ => by
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self, swapVal_involutive]

/-- Single-slot query XORing `hCt (pts (reg .H_ss).1 k)` into `anc k` when `(x_q, y_q) = (ct0, 0#m)`. -/
private def hctQuerySlotProg (ct0 : T.Ct) (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (k : Fin (M + 1)) : QProg T.Ct m (HctHostZ T M m qD W) :=
  let sw := QProg.unitary (hctSwapSlot ct0 pts k) (hctSwapSlot_isUnitary ct0 pts k)
  sw.seq (QProg.query.seq sw)

/-- XOR `fVal (reg .H_ss).1 anc` into `(reg .H_ss).2`. -/
private def hctXorHssOp (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m) :
    QState (HctFullState T M m qD W) →ₗ[ℂ] QState (HctFullState T M m qD W) :=
  involUnitary fun ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩ =>
    (x, y, ⟨⟨Function.update reg .H_ss ((reg .H_ss).1, (reg .H_ss).2 ^^^ fVal (reg .H_ss).1 anc), w⟩, rec⟩, anc)

omit [DecidableEq T.Ct] [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash]
  [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctXorHssOp_isUnitary
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m) :
    IsUnitary (hctXorHssOp (T := T) (M := M) (m := m) (qD := qD) (W := W) fVal) :=
  involUnitary_isUnitary_ihq fun ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩ => by
    simp only [Function.update_self, Function.update_idem, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero, Function.update_eq_self]

/-- Compile a single `XiphosOracleId` query onto `.H_ct`, using `2*(M+1)` queries for `.H_ss`. -/
private def hctCompileOracle (ct0 : T.Ct) (tbl : LiveTables T m)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m) :
    XiphosOracleId → QProg T.Ct m (HctHostZ T M m qD W)
  | .H_ct =>
    let sw := QProg.unitary hctSwapCtReg hctSwapCtReg_isUnitary
    sw.seq (QProg.query.seq sw)
  | .H_ss =>
    let comp := QProg.ofList ((List.finRange (M + 1)).map (hctQuerySlotProg ct0 pts))
    comp.seq ((QProg.unitary (hctXorHssOp fVal) (hctXorHssOp_isUnitary fVal)).seq comp)
  | j =>
    QProg.unitary (hctLiftOp (liftLeft (multiXorOracle j (tbl j))))
      (hctLiftOp_isUnitary (liftLeft_isUnitary
        (involUnitary_isUnitary_ihq fun ⟨_, _⟩ => by
          simp [Function.update_self, Function.update_idem, BitVec.xor_assoc])))

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileOracle_q (ct0 : T.Ct) (tbl : LiveTables T m)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (i : XiphosOracleId) :
    (hctCompileOracle (qD := qD) (W := W) ct0 tbl pts fVal i).q =
      if i = .H_ct then 1 else if i = .H_ss then 2 * (M + 1) else 0 := by
  cases i <;> simp only [hctCompileOracle, QProg.seq, QProg.unitary, QProg.query, QProg.ofList_q,
    List.map_map, Function.comp_def, hctQuerySlotProg, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul, reduceCtorEq, ↓reduceIte]
  ring

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctQuerySlotProg_run (ct0 : T.Ct)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct) (k : Fin (M + 1))
    (hCt : T.Ct → BitVec m) (ψ : QState (HctFullState T M m qD W))
    (x : T.Ct) (y : BitVec m) (reg : (j : XiphosOracleId) → xiphosQDom T j × BitVec m)
    (w : W) (rec : Fin qD → Option (DecapQuery T)) (anc : Fin (M + 1) → BitVec m) :
    (hctQuerySlotProg ct0 pts k).run hCt ψ (x, y, ⟨⟨reg, w⟩, rec⟩, anc) =
      ψ (x, y, ⟨⟨reg, w⟩, rec⟩,
        Function.update anc k (anc k ^^^ hCt (swapVal ct0 (pts (reg .H_ss).1 k) x))) := by
  simp only [hctQuerySlotProg, QProg.run_seq, QProg.run_unitary, QProg.run_query,
    hctSwapSlot, involUnitary_apply, bitVecXorOracle_apply,
    Function.update_self, Function.update_idem, swapVal_involutive]

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileAnc_run_aux (ct0 : T.Ct)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (ks : List (Fin (M + 1))) (hnodup : ks.Nodup)
    (hCt : T.Ct → BitVec m) (ψ : QState (HctFullState T M m qD W))
    (y : BitVec m) (reg : (j : XiphosOracleId) → xiphosQDom T j × BitVec m)
    (w : W) (rec : Fin qD → Option (DecapQuery T)) (anc : Fin (M + 1) → BitVec m) :
    (QProg.ofList (ks.map (hctQuerySlotProg ct0 pts))).run hCt ψ
      (ct0, y, ⟨⟨reg, w⟩, rec⟩, anc) =
      ψ (ct0, y, ⟨⟨reg, w⟩, rec⟩,
        fun k => if k ∈ ks then anc k ^^^ hCt (pts (reg .H_ss).1 k) else anc k) := by
  induction ks generalizing anc ψ with
  | nil => simp [QProg.ofList]
  | cons k ks ih =>
    have hnotmem : k ∉ ks := (List.nodup_cons.mp hnodup).1
    have hnd : ks.Nodup := (List.nodup_cons.mp hnodup).2
    rw [List.map_cons, QProg.run_ofList_cons, ih hnd, hctQuerySlotProg_run, swapVal_left]
    refine congrArg ψ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))))
    by_cases hjk : j = k
    · subst hjk; simp [hnotmem]
    · by_cases hjm : j ∈ ks <;> simp [hjk, hjm]

omit [Fintype T.Note] [DecidableEq W] [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash]
  [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileOracle_run_lift (ct0 : T.Ct) (tbl : LiveTables T m)
    (hCt : T.Ct → BitVec m) (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (i : XiphosOracleId)
    (ψ : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    let tblH : LiveTables T m := fun
      | .H_ct => hCt
      | .H_ss => fun x => fVal x (fun k => hCt (pts x k))
      | j => tbl j
    (hctCompileOracle ct0 tbl pts fVal i).run hCt (hctLiftState ct0 ψ) =
      hctLiftState ct0 (liftLeft (multiXorOracle i (tblH i)) ψ) := by
  intro tblH
  cases i with
  | H_ct =>
    ext ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩
    simp only [hctCompileOracle, QProg.run_seq, QProg.run_unitary, QProg.run_query,
      hctSwapCtReg, involUnitary_apply, bitVecXorOracle_apply,
      Function.update_self, Function.update_idem,
      hctLiftState, liftLeft_apply, multiXorOracle_apply, tblH]
  | H_ss =>
    ext ⟨x, y, ⟨⟨reg, w⟩, rec⟩, anc⟩
    simp only [hctCompileOracle, QProg.run_seq, QProg.run_unitary]
    by_cases hx : x = ct0
    · subst hx
      rw [hctCompileAnc_run_aux x pts (List.finRange (M + 1)) (List.nodup_finRange _)]
      simp only [hctXorHssOp, involUnitary_apply]
      rw [hctCompileAnc_run_aux x pts (List.finRange (M + 1)) (List.nodup_finRange _)]
      have hmem : ∀ k : Fin (M + 1), k ∈ List.finRange (M + 1) := List.mem_finRange
      simp only [hmem, ↓reduceIte, Function.update_self, hctLiftState, true_and,
        liftLeft_apply, multiXorOracle_apply, tblH]
      have hupd : (fun k : Fin (M + 1) =>
          anc k ^^^ hCt (pts (reg .H_ss).1 k) ^^^ hCt (pts (reg .H_ss).1 k)) = anc :=
        funext fun k => by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      rw [hupd]
      by_cases hy : y = 0#m
      · subst hy
        by_cases ha : anc = fun _ => 0#m
        · subst ha
          have hf0 : (fun k : Fin (M + 1) => (0#m : BitVec m) ^^^ hCt (pts (reg .H_ss).1 k)) =
              fun k => hCt (pts (reg .H_ss).1 k) := funext fun _ => BitVec.zero_xor
          simp only [true_and, ↓reduceIte, hf0]
        · simp [ha]
      · simp [hy]
    · have hpres : ∀ (ks : List (Fin (M + 1))) (φ : QState (HctFullState T M m qD W)),
          (∀ x' y' p' anc', x' ≠ ct0 → φ (x', y', p', anc') = 0) →
          ∀ x' y' p' anc', x' ≠ ct0 →
            (QProg.ofList (ks.map (hctQuerySlotProg ct0 pts))).run hCt φ (x', y', p', anc') = 0 := by
        intro ks; induction ks with
        | nil => intro φ hφ x' y' p' anc' hx'; simpa [QProg.ofList] using hφ x' y' p' anc' hx'
        | cons k ks ih =>
          intro φ hφ x' y' p' anc' hx'
          rw [List.map_cons, QProg.run_ofList_cons]
          exact ih _ (fun x'' y'' ⟨⟨r'', w''⟩, rc''⟩ anc'' hx'' => by
            rw [hctQuerySlotProg_run]; exact hφ x'' y'' _ _ hx'') x' y' p' anc' hx'
      rw [hpres _ _ (fun x' y' ⟨⟨r', w'⟩, rc'⟩ anc' hx' => by
        simp only [hctXorHssOp, involUnitary_apply]
        exact hpres _ _ (fun x'' _ _ _ hx'' => by simp [hctLiftState, hx'']) _ _ _ _ hx')
        x y _ anc hx]
      simp [hctLiftState, hx]
  | H_div | H_fb | H_pk | H_FO | H_KDF =>
    simpa [hctCompileOracle, tblH] using
      hctLiftOp_hctLiftState (M := M) ct0 (liftLeft (multiXorOracle _ (tbl _))) ψ

/-- Compile an entire interactive multi-oracle adversary onto `.H_ct` (with fixed `O_dec`). -/
private def hctCompileBlockAux
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (r : Fin (qD + 1)) : (n : ℕ) → n ≤ (A.sched r).length → QProg T.Ct m (HctHostZ T M m qD W)
  | 0, _ =>
    QProg.unitary (hctLiftOp (ctrlBlockUnitary A O_dec r ⟨0, Nat.zero_lt_succ _⟩))
      (hctLiftOp_isUnitary (ctrlBlockUnitary_isUnitary A O_dec r _))
  | n + 1, hn =>
    ((hctCompileBlockAux A ct0 tbl O_dec pts fVal r n (Nat.le_of_succ_le hn)).seq
      (hctCompileOracle ct0 tbl pts fVal (A.sched r)[n])).seq
      (QProg.unitary (hctLiftOp (ctrlBlockUnitary A O_dec r ⟨n + 1, Nat.lt_succ_of_le hn⟩))
        (hctLiftOp_isUnitary (ctrlBlockUnitary_isUnitary A O_dec r _)))

omit [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileBlockAux_run
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (hCt : T.Ct → BitVec m)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length)
    (ψ : QState (PurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) qD)) :
    let tblH : LiveTables T m := fun
      | .H_ct => hCt
      | .H_ss => fun x => fVal x (fun k => hCt (pts x k))
      | j => tbl j
    (hctCompileBlockAux A ct0 tbl O_dec pts fVal r n hn).run hCt (hctLiftState ct0 ψ) =
      hctLiftState ct0 (purifiedBlockOpAux A tblH O_dec r n hn ψ) := by
  intro tblH
  induction n with
  | zero => exact hctLiftOp_hctLiftState ct0 _ ψ
  | succ k ih =>
    simp only [hctCompileBlockAux, QProg.run_seq, QProg.run_unitary, purifiedBlockOpAux,
      LinearMap.comp_apply]
    rw [ih (Nat.le_of_succ_le hn), hctCompileOracle_run_lift, hctLiftOp_hctLiftState]

omit [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileBlockAux_q
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ (A.sched r).length) :
    (hctCompileBlockAux A ct0 tbl O_dec pts fVal r n hn).q =
      ((A.sched r).take n).count .H_ct + 2 * (M + 1) * ((A.sched r).take n).count .H_ss := by
  induction n with
  | zero => simp [hctCompileBlockAux, QProg.unitary]
  | succ k ih =>
    simp only [hctCompileBlockAux, QProg.seq, QProg.unitary, hctCompileOracle_q, ih,
      List.take_add_one, List.getElem?_eq_getElem (by omega : k < (A.sched r).length),
      Option.toList_some, List.count_append]
    by_cases hct : (A.sched r)[k] = .H_ct
    · simp [hct]; ring
    · by_cases hss : (A.sched r)[k] = .H_ss
      · simp [hss]; ring
      · rw [ite_eq_right hss, ite_eq_right hct]
        simp only [List.count_singleton, beq_iff_eq]
        rw [ite_eq_right hct, ite_eq_right hss]; ring

private def hctCompileUpTo
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m) :
    (r : ℕ) → r ≤ qD → QProg T.Ct m (HctHostZ T M m qD W)
  | 0, _ => hctCompileBlockAux A ct0 tbl O_dec pts fVal ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _)
  | r + 1, hr =>
    ((hctCompileUpTo A ct0 tbl O_dec pts fVal r (Nat.le_of_succ_le hr)).seq
      (QProg.unitary (hctLiftOp (recordQueryUnitary (A.queryExtract ⟨r, hr⟩) ⟨r, hr⟩))
        (hctLiftOp_isUnitary (recordQueryUnitary_isUnitary _ _)))).seq
      (hctCompileBlockAux A ct0 tbl O_dec pts fVal ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _))

omit [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileUpTo_run
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (hCt : T.Ct → BitVec m)
    (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (r : ℕ) (hr : r ≤ qD) :
    let tblH : LiveTables T m := fun
      | .H_ct => hCt
      | .H_ss => fun x => fVal x (fun k => hCt (pts x k))
      | j => tbl j
    (hctCompileUpTo A ct0 tbl O_dec pts fVal r hr).run hCt (hctLiftState ct0 (purifiedInit A)) =
      hctLiftState ct0 (purifiedStateAt A tblH O_dec r hr) := by
  intro tblH
  induction r with
  | zero => exact hctCompileBlockAux_run A ct0 tbl hCt O_dec pts fVal ⟨0, Nat.zero_lt_succ qD⟩ _ _ _
  | succ k ih =>
    rw [hctCompileUpTo, QProg.run_seq, QProg.run_seq, QProg.run_unitary, purifiedStateAt,
      ih (Nat.le_of_succ_le hr), hctLiftOp_hctLiftState,
      hctCompileBlockAux_run A ct0 tbl hCt O_dec pts fVal ⟨k + 1, Nat.lt_succ_of_le hr⟩ _ _ _]
    rfl

omit [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
private theorem hctCompileUpTo_q
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (r : ℕ) (hr : r ≤ qD) :
    (hctCompileUpTo A ct0 tbl O_dec pts fVal r hr).q =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ r), (A.sched i).count .H_ct) +
        2 * (M + 1) * (∑ i ∈ Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ r),
          (A.sched i).count .H_ss) := by
  induction r with
  | zero =>
    rw [hctCompileUpTo, hctCompileBlockAux_q, List.take_length]
    have hflt : Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ 0) = {⟨0, Nat.zero_lt_succ qD⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton, Finset.sum_singleton]
  | succ k ih =>
    rw [hctCompileUpTo]
    change (hctCompileUpTo A ct0 tbl O_dec pts fVal k (Nat.le_of_succ_le hr)).q + 0 +
      (hctCompileBlockAux A ct0 tbl O_dec pts fVal ⟨k + 1, Nat.lt_succ_of_le hr⟩ _ (le_refl _)).q = _
    rw [Nat.add_zero, ih (Nat.le_of_succ_le hr), hctCompileBlockAux_q, List.take_length]
    have hflt : Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ k + 1) =
        insert ⟨k + 1, Nat.lt_succ_of_le hr⟩
          (Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    have hnm : ⟨k + 1, Nat.lt_succ_of_le hr⟩ ∉
        Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ k) := by simp
    rw [hflt, Finset.sum_insert hnm, Finset.sum_insert hnm]; ring

omit [Fintype T.Msg] [Fintype T.CtHash] [Fintype T.PkHash] [Fintype T.SharedSecret] [Fintype T.Seed] in
/-- Average over `hCt` of the probability that `A` submits a query pair `(c₁ k, c₂ k)` colliding
under `hCt` when `O_dec` is independent of `hCt` and `.H_ss` reads `hCt` only at `M + 1` points. -/
private theorem hct_pair_coll_prob_le {N : ℕ}
    (A : InteractiveQAlg XiphosOracleId (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD)
    (ct0 : T.Ct) (tbl : LiveTables T m) (O_dec : Fin qD → DecapQuery T → U12Outcome T.Note)
    (pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct)
    (fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m)
    (c₁ c₂ : Fin N → (Fin qD → Option (DecapQuery T)) → T.Ct) :
    let tblH (hCt : T.Ct → BitVec m) : LiveTables T m := fun
      | .H_ct => hCt
      | .H_ss => fun x => fVal x (fun k => hCt (pts x k))
      | j => tbl j
    let Qct : ℕ := totalQueryCount A.sched .H_ct + 2 * (M + 1) * totalQueryCount A.sched .H_ss
    (∑ hCt : T.Ct → BitVec m,
      ∑ qs : Fin qD → DecapQuery T,
        if ∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
            hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
        then ‖branchStateAux A (tblH hCt) O_dec qD (le_refl qD) qs‖ ^ 2
        else 0) / (Fintype.card (T.Ct → BitVec m) : ℝ) ≤
      16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) + 144 * (N : ℝ) / (2 ^ m : ℝ) := by
  intro tblH Qct
  let P := hctCompileUpTo A ct0 tbl O_dec pts fVal qD (le_refl qD)
  have hPq : P.q = Qct := by
    rw [hctCompileUpTo_q]
    have hflt : Finset.univ.filter (fun i : Fin (qD + 1) => i.val ≤ qD) = Finset.univ := by
      ext i; simp [Nat.le_of_lt_succ i.isLt]
    rw [hflt]; rfl
  let init := hctLiftState (M := M) ct0 (purifiedInit A)
  have hinit : ‖init‖ = 1 := (hctLiftState_norm ct0 (purifiedInit A)).trans (norm_purifiedInit A)
  let B := P.toQAlg init hinit
  have hbound : (∑ H : T.Ct → BitVec m,
      let SH : Set (T.Ct × BitVec m × HctHostZ T M m qD W) :=
        {s | ∃ k : Fin N, c₁ k s.2.2.1.2 ≠ c₂ k s.2.2.1.2 ∧ H (c₁ k s.2.2.1.2) = H (c₂ k s.2.2.1.2)}
      measProb (coordProj SH) (runQAlgBitVec B H)) / (Fintype.card (T.Ct → BitVec m) : ℝ) ≤
      16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) + 144 * (N : ℝ) / (2 ^ m : ℝ) := by
    have hb := (qrom_pair_coll_union_prob_le B (fun k z => c₁ k z.1.2) (fun k z => c₂ k z.1.2)).trans_eq
      (by rw [hPq])
    refine le_trans (le_of_eq (congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ))
      (Finset.sum_congr rfl fun H _ => ?_))) hb
    dsimp only; unfold measProb; refine congrArg (‖·‖ ^ 2) (by
      ext s; rw [coordProj_apply, coordProj_apply]
      by_cases hs : ∃ k : Fin N, c₁ k s.2.2.1.2 ≠ c₂ k s.2.2.1.2 ∧ H (c₁ k s.2.2.1.2) = H (c₂ k s.2.2.1.2)
      · rw [ite_eq_left (show s ∈ _ from hs), ite_eq_left (show s ∈ _ from hs)]
      · rw [ite_eq_right (show s ∉ _ from hs), ite_eq_right (show s ∉ _ from hs)])
  refine le_trans (le_of_eq (congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ))
    (Finset.sum_congr rfl fun hCt _ => ?_))) hbound
  rw [QProg.runQAlgBitVec_eq_run, hctCompileUpTo_run]
  unfold measProb; rw [QState.norm_sq_eq]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem ct0 (Finset.mem_univ _)]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem 0#m (Finset.mem_univ _)]
    · rw [Fintype.sum_prod_type_right,
        Finset.sum_eq_single_of_mem (fun _ : Fin (M + 1) => 0#m) (Finset.mem_univ _)]
      · rw [Fintype.sum_prod_type_right]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun rec : Fin qD → Option (DecapQuery T) => ∃ qs : Fin qD → DecapQuery T, rec = partialRecord qs)]
        refine Eq.trans (add_zero _).symm (congrArg₂ (· + ·) ?_
          (Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => by
            have hp := (purifiedStateAt_eq_branchState A (tblH hCt) O_dec qD (le_refl qD)).2 rec
              (Finset.mem_filter.mp hrec).2 s
            dsimp only [tblH] at hp
            simp only [coordProj_apply, hctLiftState]
            rw [show (purifiedStateAt A (fun x => match x with
                | .H_ct => hCt | .H_ss => fun x => fVal x fun k => hCt (pts x k) | j => tbl j)
                O_dec qD (le_refl qD)).ofLp (s, rec) = 0 from hp]
            simp only [ite_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]).symm)
        refine Finset.sum_bij (fun qs _ => partialRecord qs)
          (fun qs _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨qs, rfl⟩⟩)
          (fun qs₁ _ qs₂ _ h => funext fun k => by
            have := congrFun h k; simpa [partialRecord, k.isLt] using this)
          (fun rec hrec => let ⟨qs, hqs⟩ := (Finset.mem_filter.mp hrec).2; ⟨qs, Finset.mem_univ _, hqs.symm⟩)
          (fun qs _ => ?_)
        have hfib : ∀ s, purifiedFinalState A (tblH hCt) O_dec (s, partialRecord qs) =
            branchStateAux A (tblH hCt) O_dec qD (le_refl qD) qs s :=
          (purifiedStateAt_eq_branchState A (tblH hCt) O_dec qD (le_refl qD)).1 qs
        by_cases hb : ∃ k : Fin N, c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
            hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
        · rw [ite_eq_left hb, QState.norm_sq_eq]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [coordProj_apply, ite_eq_left (show (ct0, 0#m, (s, partialRecord qs), fun _ => 0#m) ∈ _ from hb)]
          have hfs : (purifiedStateAt A (fun x => match x with
              | .H_ct => hCt | .H_ss => fun x => fVal x fun k => hCt (pts x k) | j => tbl j)
              O_dec qD (le_refl qD)).ofLp (s, partialRecord qs) =
              (branchStateAux A (tblH hCt) O_dec qD (le_refl qD) qs).ofLp s := hfib s
          simp only [hctLiftState, and_self, ↓reduceIte, hfs]
        · rw [ite_eq_right hb]
          exact (Finset.sum_eq_zero fun s _ => by
            rw [coordProj_apply, ite_eq_right (show (ct0, 0#m, (s, partialRecord qs), fun _ => 0#m) ∉ _ from hb)]
            simp).symm
      · intro anc _ hne; exact Finset.sum_eq_zero fun _ _ => by
          rw [coordProj_apply]; split_ifs <;> simp [hctLiftState, hne]
    · intro y _ hne; rw [Fintype.sum_prod_type_right]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [coordProj_apply]; split_ifs <;> simp [hctLiftState, hne]
  · intro x _ hne; rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun _ _ => by
      rw [Fintype.sum_prod_type_right]; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by rw [coordProj_apply]; split_ifs <;> simp [hctLiftState, hne]

end HctCompiler

/-- **Hop G1c → G1d:** switch `ssX` from `programAt (m*, H_ct(ct*)) ss* (hSsOfQ ...)` to
`programAt ct* ss* hQ` by compiling `A` onto `.H_ct` with `M + 1` ancilla slots. -/
theorem impl_game1c_to_game1d_prob_le :
    let Qct : ℕ := A.qRO .H_ct + 2 * (M + 1) * A.qRO .H_ss
    |probImplG1c cfg A b - probImplG1d cfg A b| ≤
      pkeChallengeDfr cfg + 16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) +
        144 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ) := by
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret; let _ : Fintype T.Seed := T.fintypeSeed
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  intro Qct
  let F1 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  let F2 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
            (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
            hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  have hF1 : ∀ smp hCt hPk hFO, 0 ≤ F1 smp hCt hPk hFO ∧ F1 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by
      dsimp only [F1]; split_ifs
      · exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ smp hCt hPk hFO, 0 ≤ F2 smp hCt hPk hFO ∧ F2 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by
      dsimp only [F2]; split_ifs
      · exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩
      · exact ⟨le_rfl, zero_le_one⟩
  let errCol : ℝ := 16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) +
    144 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)
  have hper_smp : ∀ (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m),
      |(∑ hCt : T.Ct → BitVec m, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)| ≤
        (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
          errCol := fun smp hPk hFO => by
    have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    by_cases hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar
    · rw [ite_eq_right (not_not.mpr hcorr), zero_add]
      by_cases hnc : pkHashNoColl cfg smp hPk
      · have hrew : (∑ hCt : T.Ct → BitVec m, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ) =
            (∑ hQ : T.Ct → BitVec m,
              (∑ hCt : T.Ct → BitVec m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
                      (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
                      hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg)))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ)) /
              (Fintype.card (T.Ct → BitVec m) : ℝ) := by
          have hsub : ∀ hCt, F1 smp hCt hPk hFO - F2 smp hCt hPk hFO =
              (∑ hQ, (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                  (implG1cTables cfg smp hCt hPk hFO hQ)
                  (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                  (implG1cTables cfg smp hCt hPk hFO hQ)
                  (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
                    (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
                    hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg)))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ) := fun hCt => by
            dsimp only [F1, F2]
            simp only [hnc, ↓reduceIte]; rw [← sub_div, ← Finset.sum_sub_distrib]
          simp_rw [hsub, ← Finset.sum_div]; rw [Finset.sum_comm]
        rw [hrew]
        refine abs_avg_le_of_forall_abs_le _ errCol fun hQ => ?_
        let hFOe := smp.programHFO cfg hPk hFO
        let pks : Fin M → T.Pk := fun j => (smp.pubKeys cfg j).2
        let ct0 : T.Ct := smp.challengeCt cfg
        let pts : (T.Msg × T.CtHash) → Fin (M + 1) → T.Ct := fun x =>
          Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j x.1)
        let fVal : (T.Msg × T.CtHash) → (Fin (M + 1) → BitVec m) → BitVec m := fun x anc =>
          if x = (smp.mStar, cfg.codec.toCtHashEquiv (anc 0)) then smp.ssStarBits
          else match (List.finRange M).find? (fun j =>
              decide (cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j x.1) = x.1 ∧
                cfg.codec.toCtHashEquiv (anc j.succ) = x.2)) with
            | some j => hQ (pubCtAt cfg pks hPk hFOe j x.1)
            | none => smp.hSs x
        let tbl0 : LiveTables T m := fun
          | .H_div => smp.hDiv | .H_ct => fun _ => 0#m | .H_ss => smp.hSs
          | .H_fb => smp.hFb | .H_pk => hPk | .H_FO => hFOe | .H_KDF => smp.programHKdf cfg
        let O_d := decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
          (programAt ct0 smp.ssStarBits hQ) hPk hFOe (smp.programHKdf cfg)
        let c₁ : Fin (qD * (M + 1)) → (Fin qD → Option (DecapQuery T)) → T.Ct := fun k rec =>
          match rec (finProdFinEquiv.symm k).1 with
          | none => ct0
          | some q => q.ctX
        let c₂ : Fin (qD * (M + 1)) → (Fin qD → Option (DecapQuery T)) → T.Ct := fun k rec =>
          match rec (finProdFinEquiv.symm k).1 with
          | none => ct0
          | some q =>
            Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j (cfg.alg.pkeDecrypt smp.secretVec q.ctX))
              (finProdFinEquiv.symm k).2
        have htbl_eq : ∀ hCt : T.Ct → BitVec m,
            (fun j => match j with
              | .H_ct => hCt
              | .H_ss => fun x => fVal x (fun k => hCt (pts x k))
              | j => tbl0 j) = implG1cTables cfg smp hCt hPk hFO hQ := fun hCt =>
          funext fun j => by
            cases j with
            | H_ss =>
              funext ⟨msg, cth⟩
              dsimp only [fVal, pts, implG1cTables, programAt, HonestSample.challengeSsKey,
                HonestSample.challengeCth, hSsOfQ, hSsSlot, firstGoodPublishedIdx,
                Fin.cases_zero, Fin.cases_succ, pks, hFOe, ct0]
              rw [Function.update_apply]
              by_cases hc : (msg, cth) = (smp.mStar, cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg)))
              · simp only [hc, ↓reduceIte]
              · simp only [hc, ↓reduceIte]
                have hfind_eq : ∀ (p₁ p₂ : Fin M → Bool), (∀ j, p₁ j = p₂ j) →
                    (match (List.finRange M).find? p₁ with
                    | some j => hQ (pubCtAt cfg pks hPk hFOe j msg)
                    | none => smp.hSs (msg, cth)) =
                    (match (List.finRange M).find? p₂ with
                    | some j => hQ (pubCtAt cfg pks hPk hFOe j msg)
                    | none => smp.hSs (msg, cth)) := fun _ _ h => by
                  rw [show _ = _ from congrArg (List.find? · (List.finRange M)) (funext h)]
                refine (hfind_eq _ (fun j =>
                    letI := T.decEqMsg; letI := T.decEqCtHash
                    decide (cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg ∧
                      cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth))
                  (fun j => by by_cases hp :
                    cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg ∧
                      cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth <;>
                    simp [hp, pks, hFOe])).trans ?_
                change (match firstGoodPublishedIdx cfg smp hCt hPk hFOe msg cth with
                  | some j => hQ (pubCtAt cfg pks hPk hFOe j msg)
                  | none => smp.hSs (msg, cth)) = _
                cases hf : firstGoodPublishedIdx cfg smp hCt hPk hFOe msg cth <;>
                  simp [hSsOfQ, hSsSlot, hf, pks, hFOe]
            | _ => rfl
        have hagree : ∀ (hCt : T.Ct → BitVec m) (q : DecapQuery T),
            (¬ ∃ slot : Fin (M + 1),
              let p₁ := q.ctX
              let p₂ := Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j
                (cfg.alg.pkeDecrypt smp.secretVec q.ctX)) slot
              p₁ ≠ p₂ ∧ hCt p₁ = hCt p₂) →
            decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ q = O_d q := fun hCt q hno => by
          dsimp only [decapU12PubG1cOracle, O_d, decapU12ValidHqOracle]
          by_cases hqs : q = smp.challengeQuery cfg b
          · rw [ite_eq_left hqs, ite_eq_left hqs]
          · rw [ite_eq_right hqs, ite_eq_right hqs]
            set msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
            set cth := cfg.codec.toCtHashEquiv (hCt q.ctX)
            have hss_eq_of_hit : (q.ctX = ct0 ∨ ∃ j : Fin M, q.ctX = pubCtAt cfg pks hPk hFOe j msg) →
                implG1cTables cfg smp hCt hPk hFO hQ .H_ss (msg, cth) =
                  programAt ct0 smp.ssStarBits hQ q.ctX := fun hhit => by
              rcases hhit with hcteq | ⟨j, hjeq⟩
              · have hmsg_eq : msg = smp.mStar := by
                  rw [show msg = cfg.alg.pkeDecrypt smp.secretVec q.ctX from rfl, hcteq, hcorr]
                have hcth_eq : cth = cfg.codec.toCtHashEquiv (hCt ct0) := by simp [cth, hcteq]
                dsimp only [implG1cTables, programAt, HonestSample.challengeSsKey, HonestSample.challengeCth]
                rw [Function.update_apply, Function.update_apply,
                  ite_eq_left (Prod.ext hmsg_eq hcth_eq), ite_eq_left hcteq]
              · by_cases hcteq : q.ctX = ct0
                · have hmsg_eq : msg = smp.mStar := by
                    rw [show msg = cfg.alg.pkeDecrypt smp.secretVec q.ctX from rfl, hcteq, hcorr]
                  have hcth_eq : cth = cfg.codec.toCtHashEquiv (hCt ct0) := by simp [cth, hcteq]
                  dsimp only [implG1cTables, programAt, HonestSample.challengeSsKey, HonestSample.challengeCth]
                  rw [Function.update_apply, Function.update_apply,
                    ite_eq_left (Prod.ext hmsg_eq hcth_eq), ite_eq_left hcteq]
                · have hne_key : (msg, cth) ≠ smp.challengeSsKey cfg hCt := fun heq => by
                    have hc := congrArg Prod.snd heq
                    have hheq : hCt q.ctX = hCt ct0 := cfg.codec.toCtHashEquiv.injective hc
                    exact hno ⟨0, hcteq, hheq⟩
                  have hdec_j : cfg.alg.pkeDecrypt smp.secretVec (pubCtAt cfg pks hPk hFOe j msg) = msg := by
                    rw [← hjeq]
                  have hcth_j : cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pks hPk hFOe j msg)) = cth := by
                    rw [← hjeq]
                  obtain ⟨j₀, hj₀⟩ := firstGoodPublishedIdx_isSome_of_exists cfg smp hCt hPk hFOe hdec_j hcth_j
                  have hsp := firstGoodPublishedIdx_spec cfg smp hCt hPk hFOe hj₀
                  have hqeq : pubCtAt cfg pks hPk hFOe j₀ msg = q.ctX := by
                    by_contra hne
                    exact hno ⟨j₀.succ, Ne.symm hne, (cfg.codec.toCtHashEquiv.injective hsp.2).symm⟩
                  dsimp only [implG1cTables, programAt]
                  rw [Function.update_apply, Function.update_apply, ite_eq_right hne_key,
                    ite_eq_right hcteq, hSsOfQ_of_some cfg smp hCt hPk hFOe smp.hSs hQ hj₀, hqeq]
            by_cases hhit : q.ctX = ct0 ∨ ∃ j : Fin M, q.ctX = pubCtAt cfg pks hPk hFOe j msg
            · have hss := hss_eq_of_hit hhit
              change (match cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                  (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                    cfg.codec.toSharedSecretEquiv (implG1cTables cfg smp hCt hPk hFO hQ .H_ss (msg, cth))))) q.aeadCt with
                | none => U12Outcome.botStage1
                | some pt => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => U12Outcome.botStage1
                  | some j => if q.ctX = pubCtAt cfg pks hPk hFOe j msg then
                    match cfg.alg.checkNote cfg.ivkC q.epk pt with
                    | none => U12Outcome.botStage2 | some n => U12Outcome.note n else U12Outcome.botStage1) =
                (match cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                  (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                    cfg.codec.toSharedSecretEquiv (programAt ct0 smp.ssStarBits hQ q.ctX)))) q.aeadCt with
                | none => U12Outcome.botStage1
                | some pt => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => U12Outcome.botStage1
                  | some j => if q.ctX = pubCtAt cfg pks hPk hFOe j msg then
                    match cfg.alg.checkNote cfg.ivkC q.epk pt with
                    | none => U12Outcome.botStage2 | some n => U12Outcome.note n else U12Outcome.botStage1)
              rw [hss]
            · have hboth_bot : ∀ (ss : T.SharedSecret),
                  (match cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                    (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt with
                  | none => U12Outcome.botStage1
                  | some pt => match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                    | none => U12Outcome.botStage1
                    | some j => if q.ctX = pubCtAt cfg pks hPk hFOe j msg then
                        match cfg.alg.checkNote cfg.ivkC q.epk pt with
                        | none => U12Outcome.botStage2 | some n => U12Outcome.note n
                      else U12Outcome.botStage1) = U12Outcome.botStage1 := fun ss => by
                cases cfg.alg.aeadDecrypt _ q.aeadCt with
                | none => rfl
                | some pt =>
                  dsimp only
                  cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => rfl
                  | some j => exact ite_eq_right fun heq => hhit (Or.inr ⟨j, heq⟩)
              exact (hboth_bot _).trans (hboth_bot _).symm
        calc |(∑ hCt : T.Ct → BitVec m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_d))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ)|
            ≤ (∑ hCt : T.Ct → BitVec m,
                |interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12PubG1cOracle cfg b smp hCt hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_d)|) /
                (Fintype.card (T.Ct → BitVec m) : ℝ) := by
              rw [abs_div, abs_of_pos hCtpos]
              exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hCtpos.le
          _ ≤ (∑ hCt : T.Ct → BitVec m,
                ∑ qs : Fin qD → DecapQuery T,
                  if ∃ k : Fin (qD * (M + 1)),
                      c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
                      hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs))
                  then ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_d) qD (le_refl qD) qs‖ ^ 2
                  else 0) / (Fintype.card (T.Ct → BitVec m) : ℝ) := by
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ => ?_) hCtpos.le
              let BadQ (q : DecapQuery T) : Prop := ∃ slot : Fin (M + 1),
                let p₂ := Fin.cases ct0 (fun j => pubCtAt cfg pks hPk hFOe j
                  (cfg.alg.pkeDecrypt smp.secretVec q.ctX)) slot
                q.ctX ≠ p₂ ∧ hCt q.ctX = hCt p₂
              let _ : DecidablePred BadQ := fun _ => Classical.propDecidable _
              refine (interactiveProb_sub_guarded_le_transcriptHitProb
                (A.toInteractiveQAlg (honestView cfg smp b))
                (implG1cTables cfg smp hCt hPk hFO hQ) _ _ BadQ
                (fun q hnb => hagree hCt q hnb)).trans ?_
              unfold transcriptHitProb
              refine Finset.sum_le_sum fun qs _ => ?_
              have hiff : (∃ r : Fin qD, BadQ (qs r)) ↔
                  ∃ k : Fin (qD * (M + 1)),
                    c₁ k (partialRecord qs) ≠ c₂ k (partialRecord qs) ∧
                    hCt (c₁ k (partialRecord qs)) = hCt (c₂ k (partialRecord qs)) := by
                constructor
                · rintro ⟨r, slot, hne, heq⟩
                  refine ⟨finProdFinEquiv (r, slot), ?_⟩
                  dsimp only [c₁, c₂]
                  rw [Equiv.symm_apply_apply]
                  dsimp only [partialRecord]
                  rw [dite_eq_left r.isLt]
                  exact ⟨hne, heq⟩
                · rintro ⟨k, hne, heq⟩
                  obtain ⟨⟨r, slot⟩, hk⟩ : ∃ p, finProdFinEquiv.symm k = p := ⟨_, rfl⟩
                  dsimp only [c₁, c₂] at hne heq
                  rw [hk] at hne heq
                  dsimp only [partialRecord] at hne heq
                  rw [dite_eq_left r.isLt] at hne heq
                  exact ⟨r, slot, hne, heq⟩
              by_cases hex : ∃ r : Fin qD, BadQ (qs r)
              · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
              · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]
          _ ≤ errCol := by
              have hpc := hct_pair_coll_prob_le (A.toInteractiveQAlg (honestView cfg smp b))
                ct0 tbl0 (fun _ => O_d) pts fVal c₁ c₂
              have hq_eq : totalQueryCount (A.toInteractiveQAlg (honestView cfg smp b)).sched .H_ct +
                  2 * (M + 1) * totalQueryCount (A.toInteractiveQAlg (honestView cfg smp b)).sched .H_ss =
                  Qct := rfl
              refine le_trans (le_of_eq (congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ))
                (Finset.sum_congr rfl fun hCt _ => by rw [← htbl_eq hCt]))) ?_
              simpa only [hq_eq] using hpc
      · simp only [F1, F2, hnc, ↓reduceIte, sub_self, Finset.sum_const_zero, zero_div, abs_zero]
        exact by positivity
    · rw [ite_eq_left hcorr]
      refine (abs_avg_le_of_forall_abs_le (fun hCt => F1 smp hCt hPk hFO - F2 smp hCt hPk hFO) 1
        fun hCt => abs_sub_le_iff.mpr
          ⟨by linarith [(hF1 smp hCt hPk hFO).2, (hF2 smp hCt hPk hFO).1],
           by linarith [(hF2 smp hCt hPk hFO).2, (hF1 smp hCt hPk hFO).1]⟩).trans ?_
      linarith [show (0 : ℝ) ≤ errCol by positivity]
  have h1d_eq : probImplG1d cfg A b = honestFullAvg cfg F2 := rfl
  rw [show probImplG1c cfg A b = honestFullAvg cfg F1 from rfl, h1d_eq]
  change |honestSampleAvg cfg (fun smp => avgCtPkFo (F1 smp)) -
      honestSampleAvg cfg (fun smp => avgCtPkFo (F2 smp))| ≤ _
  have hdiff : ∀ smp, |avgCtPkFo (F1 smp) - avgCtPkFo (F2 smp)| ≤
      (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
        errCol := fun smp => by
    have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    have hFOpos : (0 : ℝ) < Fintype.card (LiveFoTbl T m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    rw [avgCtPkFo_sub]
    unfold avgCtPkFo
    rw [show (∑ hCt, ∑ hPk, ∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
          (Fintype.card (LiveFoTbl T m) : ℝ)) =
        (∑ hPk, ∑ hFO, (∑ hCt, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)) /
          ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) by
      simp_rw [← Finset.sum_div, div_div]
      rw [show (Fintype.card (T.Ct → BitVec m) : ℝ) *
            ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) =
          (Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
            (Fintype.card (LiveFoTbl T m) : ℝ) by ring]
      refine congrArg (· / _) ?_
      calc ∑ hCt, ∑ hPk, ∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)
          = ∑ hPk, ∑ hCt, ∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO) := Finset.sum_comm
        _ = ∑ hPk, ∑ hFO, ∑ hCt, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    rw [abs_div, abs_of_pos (mul_pos hPkpos hFOpos)]
    calc _ ≤ (∑ hPk, ∑ hFO, |(∑ hCt, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)|) /
            ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (∑ _hPk : T.Pk → BitVec m, ∑ _hFO : LiveFoTbl T m,
            ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
              errCol)) / ((Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun hPk _ =>
            Finset.sum_le_sum fun hFO _ => hper_smp smp hPk hFO) (by positivity)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hPkpos.ne', hFOpos.ne']
  have hsumm_ui : ∀ G : HonestSample T m → ℝ, (∀ smp, 0 ≤ G smp ∧ G smp ≤ 1) →
      Summable fun smp => (honestSampleDist cfg smp).toReal * G smp := fun G hG =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hG smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr fun smp => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG smp).1]
  have hsum1 := hsumm_ui (fun smp => avgCtPkFo (F1 smp))
    (fun smp => avgCtPkFo_mem_Icc_ihq _ fun hCt hPk hFO => hF1 smp hCt hPk hFO)
  have hsum2 := hsumm_ui (fun smp => avgCtPkFo (F2 smp))
    (fun smp => avgCtPkFo_mem_Icc_ihq _ fun hCt hPk hFO => hF2 smp hCt hPk hFO)
  have hsumD := hsumm_ui
    (fun smp => if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0)
    (fun _ => by split_ifs <;> norm_num)
  have hsumP : Summable fun smp => (honestSampleDist cfg smp).toReal :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (honestSampleDist cfg).tsum_coe.le))
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    have h := ENNReal.tsum_toReal_eq fun smp =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (honestSampleDist cfg) smp)
    rw [← h, (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  have hsumE : Summable fun smp => (honestSampleDist cfg smp).toReal * errCol := hsumP.mul_right errCol
  have hsum : |honestSampleAvg cfg (fun smp => avgCtPkFo (F1 smp)) -
        honestSampleAvg cfg (fun smp => avgCtPkFo (F2 smp))| ≤
      honestSampleAvg cfg (fun smp =>
        (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
          errCol) := by
    unfold honestSampleAvg
    have hsub := hsum1.tsum_sub hsum2
    rw [← hsub]
    have hle1 : ∀ smp, (honestSampleDist cfg smp).toReal * avgCtPkFo (F1 smp) -
        (honestSampleDist cfg smp).toReal * avgCtPkFo (F2 smp) ≤
        (honestSampleDist cfg smp).toReal *
          ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
            errCol) := fun smp => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hdiff smp)) ENNReal.toReal_nonneg
    have hle2 : ∀ smp, -((honestSampleDist cfg smp).toReal * avgCtPkFo (F1 smp) -
        (honestSampleDist cfg smp).toReal * avgCtPkFo (F2 smp)) ≤
        (honestSampleDist cfg smp).toReal *
          ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
            errCol) := fun smp => by
      rw [neg_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff smp))
        ENNReal.toReal_nonneg
    have hsumR : Summable fun smp => (honestSampleDist cfg smp).toReal *
        ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
          errCol) := (hsumD.add hsumE).congr fun _ => (mul_add _ _ _).symm
    have hneg : ∑' smp, -((honestSampleDist cfg smp).toReal * avgCtPkFo (F1 smp) -
        (honestSampleDist cfg smp).toReal * avgCtPkFo (F2 smp)) =
        -(∑' smp, ((honestSampleDist cfg smp).toReal * avgCtPkFo (F1 smp) -
          (honestSampleDist cfg smp).toReal * avgCtPkFo (F2 smp))) := tsum_neg
    exact abs_le.mpr ⟨by linarith [(hsum1.sub hsum2).neg.tsum_le_tsum hle2 hsumR, hneg],
      (hsum1.sub hsum2).tsum_le_tsum hle1 hsumR⟩
  have havg_rhs : honestSampleAvg cfg (fun smp =>
      (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
        errCol) = pkeChallengeDfr cfg + errCol := by
    unfold honestSampleAvg pkeChallengeDfr
    simp_rw [mul_add]
    rw [hsumD.tsum_add hsumE, tsum_mul_right, hP1, one_mul]; rfl
  calc |honestSampleAvg cfg (fun smp => avgCtPkFo (F1 smp)) -
          honestSampleAvg cfg (fun smp => avgCtPkFo (F2 smp))|
      ≤ honestSampleAvg cfg (fun smp =>
          (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
            errCol) := hsum
    _ = pkeChallengeDfr cfg + errCol := havg_rhs
    _ = _ := by ring

end Hop1cd

end GamesM2

end Milestone2

/-! ## Milestone 3: Eliminating `s` via `implicitHqRecordedOracle`, OW-CPA, KDF, and INT-CTXT -/

section Milestone3

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS]
  [Fintype T.Epk] [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)

/-- Per-published-key PKE ciphertext spreadness bound over `r ← uniform T.FoRand`,
quantified only over keys reachable by `cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))`. -/
def PublishedKeySpreadBound (cfg : HonestQromConfig T M m) (εSpread : ℝ) : Prop :=
  letI : Fintype T.FoRand := T.fintypeFoRand
  letI : DecidableEq T.Ct := T.decEqCt
  0 ≤ εSpread ∧
  ∀ (s : T.SecretVec) (rho : T.Seed) (j : Fin M) (msg : T.Msg) (ct : T.Ct),
    let _ := j
    ((Finset.univ.filter fun r : T.FoRand =>
        cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct).card : ℝ) /
      (Fintype.card T.FoRand : ℝ) ≤ εSpread

/-- Worst-key PKE decryption failure rate bound across all `M` published keys of `s`. -/
def PublishedKeyDfrBound (cfg : HonestQromConfig T M m) (εDfr : ℝ) : Prop :=
  0 ≤ εDfr ∧
  ∀ (s : T.SecretVec) (rhoOf : T.Div → T.Seed),
    (pkeMaxKeyDfr cfg.alg s
      (fun j => (cfg.diversifiers j, cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))))).toReal ≤
      εDfr

/-- Entry predicate flagging `H_FO` coins `(msg, pkh) ↦ rBits` that fail decryption under some
published key `pk_j` whose hash matches `pkh`. -/
def BadFoEntry (cfg : HonestQromConfig T M m) (s : T.SecretVec)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m)
    (x : T.Msg × T.PkHash) (rBits : BitVec m) : Prop :=
  ∃ j : Fin M,
    cfg.codec.toPkHashEquiv (hPk (pubKeys j)) = x.2 ∧
    cfg.alg.pkeDecrypt s (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys j) x.1) ≠ x.1

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] in
/-- Under `pkHashNoColl`, every `(msg, pkh)` coordinate has at most a `pkeMaxKeyDfr` fraction of
`BadFoEntry` coins. -/
theorem badFoEntry_card_div_le (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hnc : pkHashNoColl cfg smp hPk)
    (x : T.Msg × T.PkHash) :
    letI : DecidablePred (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x) :=
      fun _ => Classical.propDecidable _
    ((Finset.univ.filter (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x)).card : ℝ) /
      (2 ^ m : ℝ) ≤ (pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg)).toReal := by
  let _ : Fintype T.FoRand := T.fintypeFoRand
  let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash
  let _ : DecidablePred (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x) :=
    fun _ => Classical.propDecidable _
  have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  by_cases hex : ∃ j : Fin M, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2) = x.2
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsub : (Finset.univ.filter
        (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x)).card ≤
        (Finset.univ.filter fun r : T.FoRand =>
          cfg.alg.pkeDecrypt smp.secretVec
            (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1).card := by
      have hcard_eq : (Finset.univ.filter fun r : T.FoRand =>
            cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1).card =
          (Finset.univ.filter fun rBits : BitVec m =>
            cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (smp.pubKeys cfg j₀).2 x.1) ≠
                x.1).card :=
        Finset.card_bij (fun r _ => cfg.codec.toFoRandEquiv.symm r)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.symm.injective h)
          (fun rB hrB => ⟨cfg.codec.toFoRandEquiv rB, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hrB).2⟩, by simp⟩)
      rw [hcard_eq]
      refine Finset.card_le_card fun rBits hr => ?_
      rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj, hfail⟩
      have hjeq : j = j₀ := hnc (hj.trans hj₀.symm)
      subst hjeq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩
    have hmax := pke_fail_prob_le_maxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) j₀ x.1
    have hmeas : (uniform T.FoRand).toOuterMeasure
        {r | cfg.alg.pkeDecrypt smp.secretVec
          (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1} =
        ENNReal.ofReal (((Finset.univ.filter fun r : T.FoRand =>
          cfg.alg.pkeDecrypt smp.secretVec
            (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1).card : ℝ) /
          (2 ^ m : ℝ)) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [show (∑ r : T.FoRand, Set.indicator _ (fun r => (uniform T.FoRand) r) r) =
          ∑ r ∈ Finset.univ.filter (fun r : T.FoRand =>
            cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1),
            ((Fintype.card T.FoRand : ℝ≥0∞)⁻¹) by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : cfg.alg.pkeDecrypt smp.secretVec
            (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1
        · simp [Set.indicator, h, uniform_apply]
        · simp [Set.indicator, h]]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_fo]
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      simp [div_eq_mul_inv]
    rw [hmeas] at hmax
    have htop : pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun j => iSup_le fun msg =>
        ((uniform T.FoRand).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
          (by change (uniform T.FoRand).toOuterMeasure Set.univ = 1
              rw [PMF.toOuterMeasure_apply]; simp only [Set.indicator_univ]
              exact (uniform T.FoRand).tsum_coe))
    have hleR := (ENNReal.toReal_mono htop hmax)
    rw [ENNReal.toReal_ofReal (by positivity)] at hleR
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hpos.le).trans hleR
  · have hemp : Finset.univ.filter
        (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x) = ∅ := by
      ext rBits; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro ⟨j, hj, _⟩; exact hex ⟨j, hj⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact ENNReal.toReal_nonneg

/-- Secret-free challenge-ciphertext decryption oracle for `q.ctX = ct*` (checking
`extractDiv pt = cfg.diversifiers cfg.challengeIdx` directly against `kStar`/`hKdf`). -/
def decapU12CtStarOracle (cfg : HonestQromConfig T M m) (qStar : DecapQuery T)
    (kStar : T.AeadKey) (ssStar : T.SharedSecret) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.Epk := T.decEqEpk
  letI : DecidableEq T.Div := T.decEqDiv
  if q = qStar then .botStage1
  else
    let kEnc := if q.epk = qStar.epk then kStar
      else cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssStar))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      if cfg.alg.extractDiv pt = cfg.diversifiers cfg.challengeIdx then
        match cfg.alg.checkNote cfg.ivkC q.epk pt with
        | none => .botStage2
        | some n => .note n
      else .botStage1

/-- Hybrid oracle for Game 1e: `decapU12CtStarOracle` when `q.ctX = ct*`, and
`decapU12ValidHqOracle` (reading `hQ` and `hFO`) when `q.ctX ≠ ct*`. -/
def decapU12CtStarValidOracle (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (hQ : T.Ct → BitVec m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = qStar.ctX then
    decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) hKdf q
  else
    decapU12ValidHqOracle cfg smp qStar (programAt qStar.ctX smp.ssStarBits hQ) hPk hFO hKdf q

/-- Implicit-`H_q` Game 1e: `q.ctX = ct*` is handled by secret-free `decapU12CtStarOracle`, and
`q.ctX ≠ ct*` uses unprogrammed `hFO` (eliminating `programHFO` from `O_dec`). -/
noncomputable def probImplG1e : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
            hQ hPk hFO (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0

/-- **Hop G1d → G1e:** replace `O_valid_hQ` on `q.ctX = ct*` with secret-free
`decapU12CtStarOracle`, and replace `programHFO` with unprogrammed `hFO` on `q.ctX ≠ ct*`. -/
theorem impl_game1d_to_game1e_prob_le {εSpread : ℝ}
    (hspread : PublishedKeySpreadBound cfg εSpread) :
    |probImplG1d cfg A b - probImplG1e cfg A b| ≤
      pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : DecidableEq T.Epk := T.decEqEpk
  have hεnn : 0 ≤ εSpread := hspread.1
  have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
  -- Spreadness helper in `BitVec m` coordinates.
  have hspread_bv : ∀ (s : T.SecretVec) (rho : T.Seed) (j : Fin M) (msg : T.Msg) (ct : T.Ct),
      ((Finset.univ.filter fun rB : BitVec m =>
          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (cfg.alg.derivePk s rho) msg = ct).card : ℝ) /
        (2 ^ m : ℝ) ≤ εSpread := fun s rho j msg ct => by
    have hc : (Finset.univ.filter fun rB : BitVec m =>
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (cfg.alg.derivePk s rho) msg = ct).card =
        (Finset.univ.filter fun r : T.FoRand =>
          cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct).card :=
      Finset.card_bij (fun rB _ => cfg.codec.toFoRandEquiv rB)
        (fun rB hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
        (fun r hr => ⟨cfg.codec.toFoRandEquiv.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
    rw [hc, show (2 ^ m : ℝ) = (Fintype.card T.FoRand : ℝ) by rw [hcard_fo]; norm_cast]
    exact hspread.2 s rho j msg ct
  -- Intermediate game: `decapU12CtStarOracle` for `q.ctX = ct*`, still keeping `programHFO` for `q.ctX ≠ ct*`.
  let O_mid (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
      (hQ : T.Ct → BitVec m) (q : DecapQuery T) : U12Outcome T.Note :=
    if q.ctX = (smp.challengeQuery cfg b).ctX then
      decapU12CtStarOracle cfg (smp.challengeQuery cfg b) (smp.kStar cfg) (smp.ssStar cfg)
        (smp.programHKdf cfg) q
    else
      decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
        (programAt (smp.challengeCt cfg) smp.ssStarBits hQ) hPk
        (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg) q
  let F1 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12ValidHqOracle cfg smp (smp.challengeQuery cfg b)
            (programAt (smp.challengeCt cfg) smp.ssStarBits hQ)
            hPk (smp.programHFO cfg hPk hFO) (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  let Fmid (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => O_mid smp hPk hFO hQ)) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  let F2 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
            hQ hPk hFO (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  have hF1 : ∀ smp hCt hPk hFO, 0 ≤ F1 smp hCt hPk hFO ∧ F1 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F1]; split_ifs; exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hFmid : ∀ smp hCt hPk hFO, 0 ≤ Fmid smp hCt hPk hFO ∧ Fmid smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [Fmid]; split_ifs; exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ smp hCt hPk hFO, 0 ≤ F2 smp hCt hPk hFO ∧ F2 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F2]; split_ifs; exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hsumm_ui : ∀ G : HonestSample T m → ℝ, (∀ smp, 0 ≤ G smp ∧ G smp ≤ 1) →
      Summable fun smp => (honestSampleDist cfg smp).toReal * G smp := fun G hG =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hG smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr fun smp => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG smp).1]
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    have h := ENNReal.tsum_toReal_eq fun smp =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (honestSampleDist cfg) smp)
    rw [← h, (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  -- First sub-hop: `|probImplG1d - honestFullAvg Fmid| ≤ pkeChallengeDfr cfg + (M - 1) * εSpread`.
  have hstep1 : |honestFullAvg cfg F1 - honestFullAvg cfg Fmid| ≤
      pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread := by
    -- Pointwise agreement outside `pkeDecrypt s ct* ≠ m*` and `∃ j ≠ j*, pubCtAt ... j m* = ct*`.
    let CrossBad (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) : Prop :=
      ∃ j : Fin M, j ≠ cfg.challengeIdx ∧
        pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j smp.mStar = smp.challengeCt cfg
    have hpt1 : ∀ smp hCt hPk hFO,
        |F1 smp hCt hPk hFO - Fmid smp hCt hPk hFO| ≤
          (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) +
          (if CrossBad smp hPk hFO then (1 : ℝ) else 0) := fun smp hCt hPk hFO => by
      by_cases hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar
      · rw [ite_eq_right (not_not.mpr hcorr), zero_add]
        by_cases hxb : CrossBad smp hPk hFO
        · rw [ite_eq_left hxb]
          exact abs_sub_le_iff.mpr
            ⟨by linarith [(hF1 smp hCt hPk hFO).2, (hFmid smp hCt hPk hFO).1],
             by linarith [(hFmid smp hCt hPk hFO).2, (hF1 smp hCt hPk hFO).1]⟩
        · rw [ite_eq_right hxb]
          by_cases hnc : pkHashNoColl cfg smp hPk
          · have heq : F1 smp hCt hPk hFO = Fmid smp hCt hPk hFO := by
              dsimp only [F1, Fmid]; simp only [hnc, ↓reduceIte]
              refine congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ))
                (Finset.sum_congr rfl fun hQ _ => congrArg
                  (interactiveProb _ _) (funext fun _ => funext fun q => ?_))
              dsimp only [O_mid]
              by_cases hct : q.ctX = (smp.challengeQuery cfg b).ctX
              · rw [ite_eq_left hct]
                dsimp only [decapU12ValidHqOracle, decapU12CtStarOracle]
                by_cases hqs : q = smp.challengeQuery cfg b
                · rw [ite_eq_left hqs, ite_eq_left hqs]
                · rw [ite_eq_right hqs, ite_eq_right hqs]
                  have hct' : q.ctX = smp.challengeCt cfg := hct
                  have hmsg : cfg.alg.pkeDecrypt smp.secretVec q.ctX = smp.mStar := by rw [hct', hcorr]
                  have hss : cfg.codec.toSharedSecretEquiv
                      (programAt (smp.challengeCt cfg) smp.ssStarBits hQ q.ctX) = smp.ssStar cfg := by
                    rw [hct', programAt_self]; rfl
                  have hk : cfg.codec.toAeadKeyEquiv
                      (smp.programHKdf cfg (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg)) =
                      if q.epk = (smp.challengeQuery cfg b).epk then smp.kStar cfg
                      else cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
                        (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg)) := by
                    by_cases hep : q.epk = cfg.epkStar
                    · rw [ite_eq_left (show q.epk = (smp.challengeQuery cfg b).epk from hep), hep]
                      dsimp only [HonestSample.programHKdf]
                      rw [show (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, smp.ssStar cfg) =
                          smp.challengeKdfKey cfg from rfl, programAt_self]; rfl
                    · rw [ite_eq_right (show q.epk ≠ (smp.challengeQuery cfg b).epk from hep)]
                  rw [hmsg, hss]
                  have hk_eq : (if q.epk = (smp.challengeQuery cfg b).epk then smp.kStar cfg
                      else cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
                        (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg))) =
                      cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
                        (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, smp.ssStar cfg)) := hk.symm
                  rw [hk_eq]
                  cases cfg.alg.aeadDecrypt _ q.aeadCt with
                  | none => rfl
                  | some pt =>
                    dsimp only
                    by_cases hdiv : cfg.alg.extractDiv pt = cfg.diversifiers cfg.challengeIdx
                    · have hfi : findPublishedDivIdx cfg (cfg.alg.extractDiv pt) = some cfg.challengeIdx :=
                        (findPublishedDivIdx_eq_some_iff cfg _ _).mpr hdiv.symm
                      rw [hfi, ite_eq_left hdiv]
                      dsimp only
                      have hfo_self : smp.programHFO cfg hPk hFO
                          (smp.mStar, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2)) =
                          smp.rStarBits := by
                        dsimp only [HonestSample.programHFO]
                        rw [show (smp.mStar, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2)) =
                            smp.challengeFoKey cfg hPk from rfl, programAt_self]
                      rw [hfo_self, ite_eq_left (by rw [hct']; rfl)]
                    · rw [ite_eq_right hdiv]
                      cases hfi : findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                      | none => rfl
                      | some j =>
                        have hjne : j ≠ cfg.challengeIdx := fun he => by
                          subst he; exact hdiv ((findPublishedDivIdx_eq_some_iff cfg _ _).mp hfi).symm
                        have hkey_ne : (smp.mStar, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) ≠
                            smp.challengeFoKey cfg hPk := fun he =>
                          hjne (hnc (congrArg Prod.snd he))
                        dsimp only
                        have hfo_j : smp.programHFO cfg hPk hFO
                            (smp.mStar, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
                            hFO (smp.mStar, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) :=
                          programAt_ne hkey_ne _ _
                        rw [hfo_j, ite_eq_right (fun he => hxb ⟨j, hjne, by
                          dsimp only [pubCtAt]; rw [← he, hct']⟩)]
              · rw [ite_eq_right hct]
            rw [heq, sub_self, abs_zero]
          · simp only [F1, Fmid, hnc, ↓reduceIte, sub_self, abs_zero, le_refl]
      · rw [ite_eq_left hcorr]
        refine (abs_sub_le_iff.mpr
          ⟨by linarith [(hF1 smp hCt hPk hFO).2, (hFmid smp hCt hPk hFO).1],
           by linarith [(hFmid smp hCt hPk hFO).2, (hF1 smp hCt hPk hFO).1]⟩).trans ?_
        linarith [show (0 : ℝ) ≤ if CrossBad smp hPk hFO then (1 : ℝ) else 0 by split_ifs <;> norm_num]
    -- Average `CrossBad` over `smp.rStarBits ← uniform (BitVec m)`.
    let μNoR := cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun ssBits =>
      (uniform (BitVec m)).bind fun kBits => (uniform (T.Seed × T.Div → BitVec m)).bind fun hDiv =>
      (uniform (LiveSsTbl T m)).bind fun hSs =>
      (uniform (T.Seed × T.CtHash → BitVec m)).bind fun hFb =>
      (uniform (T.ClassicalSS × T.Epk × T.SharedSecret → BitVec m)).bind fun hKdf =>
      (uniform (T.Ct → BitVec m)).bind fun hCt => (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (LiveFoTbl T m)).map fun hFO =>
        (s, rhoOf, mStar, ssBits, kBits, hDiv, hSs, hFb, hKdf, hCt, hPk, hFO)
    let mkR (c : T.SecretVec × (T.Div → T.Seed) × T.Msg × BitVec m × BitVec m ×
        (T.Seed × T.Div → BitVec m) × LiveSsTbl T m × (T.Seed × T.CtHash → BitVec m) ×
        LiveKdfTbl T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m)
        (rBits : BitVec m) :
        HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × LiveFoTbl T m :=
      (⟨c.1, c.2.1, c.2.2.1, rBits, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1,
        c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.1⟩,
        c.2.2.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.2.2.2.2)
    have hdistR : honestFullDist cfg = μNoR.bind fun c => (uniform (BitVec m)).map (mkR c) := by
      unfold honestFullDist honestSampleDist μNoR
      simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (cfg.secretDist.bind ·) (funext fun _ =>
        congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun _ =>
          congrArg ((uniform T.Msg).bind ·) (funext fun _ => ?_)))
      conv_lhs =>
        rw [PMF.bind_comm]; arg 2; ext _; rw [PMF.bind_comm]; arg 2; ext _
        rw [PMF.bind_comm]; arg 2; ext _; rw [PMF.bind_comm]; arg 2; ext _
        rw [PMF.bind_comm]; arg 2; ext _; rw [PMF.bind_comm]; arg 2; ext _
        rw [PMF.bind_comm]; arg 2; ext _; rw [PMF.bind_comm]; arg 2; ext _
        rw [PMF.bind_comm]
      rfl
    have hcross_avg : honestFullAvg cfg (fun smp _ hPk hFO => if CrossBad smp hPk hFO then (1 : ℝ) else 0) ≤
        ((M - 1 : ℕ) : ℝ) * εSpread := by
      rw [honestFullAvg_eq_bind_bernoulli cfg _ (fun _ _ _ _ => by split_ifs <;> norm_num) μNoR _ hdistR]
      have hper_c : ∀ c, (((uniform (BitVec m)).map (mkR c) |>.bind fun p =>
          bernoulliPMF (if CrossBad p.1 p.2.2.1 p.2.2.2 then (1 : ℝ) else 0)
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal ≤
          ((M - 1 : ℕ) : ℝ) * εSpread := fun c => by
        rw [PMF.bind_map]
        change (((uniform (BitVec m)).bind fun rB =>
          bernoulliPMF (if CrossBad (mkR c rB).1 (mkR c rB).2.2.1 (mkR c rB).2.2.2 then (1 : ℝ) else 0)
            (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)) true).toReal ≤ _
        rw [pmfBind_bernoulli_true_toReal (uniform (BitVec m)) _ (fun _ => by split_ifs <;> norm_num)]
        simp_rw [uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, inv_mul_eq_div]
        have hpos : (0 : ℝ) < (Fintype.card (BitVec m) : ℝ) := by rw [card_bitVec]; positivity
        have hun : ∑ rB : BitVec m,
            (if CrossBad (mkR c rB).1 (mkR c rB).2.2.1 (mkR c rB).2.2.2 then (1 : ℝ) else 0) ≤
            ∑ j ∈ Finset.univ.erase cfg.challengeIdx,
              ∑ rB : BitVec m,
                if cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB)
                    (cfg.alg.derivePk c.1 (c.2.1 (cfg.diversifiers cfg.challengeIdx))) c.2.2.1 =
                  pubCtAt cfg (fun i => ((mkR c 0#m).1.pubKeys cfg i).2)
                    c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2 j c.2.2.1
                then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun rB _ => ?_
          by_cases hx : CrossBad (mkR c rB).1 (mkR c rB).2.2.1 (mkR c rB).2.2.2
          · rcases hx with ⟨j₀, hj₀, hct₀⟩
            rw [ite_eq_left ⟨j₀, hj₀, hct₀⟩]
            have hle := Finset.single_le_sum
              (f := fun j : Fin M => if cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB)
                    (cfg.alg.derivePk c.1 (c.2.1 (cfg.diversifiers cfg.challengeIdx))) c.2.2.1 =
                  pubCtAt cfg (fun i => ((mkR c 0#m).1.pubKeys cfg i).2)
                    c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2 j c.2.2.1
                then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num)
              (Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩)
            have heq : cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB)
                (cfg.alg.derivePk c.1 (c.2.1 (cfg.diversifiers cfg.challengeIdx))) c.2.2.1 =
                pubCtAt cfg (fun i => ((mkR c 0#m).1.pubKeys cfg i).2)
                  c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2 j₀ c.2.2.1 := hct₀.symm
            simpa only [heq, ↓reduceIte] using hle
          · rw [ite_eq_right hx]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        calc _ ≤ (∑ j ∈ Finset.univ.erase cfg.challengeIdx,
                ((Finset.univ.filter fun rB : BitVec m =>
                  cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB)
                    (cfg.alg.derivePk c.1 (c.2.1 (cfg.diversifiers cfg.challengeIdx))) c.2.2.1 =
                  pubCtAt cfg (fun i => ((mkR c 0#m).1.pubKeys cfg i).2)
                    c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2 j c.2.2.1).card : ℝ) /
                  (2 ^ m : ℝ)) := by
              rw [← Finset.sum_div, card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
              refine div_le_div_of_nonneg_right (hun.trans_eq (Finset.sum_congr rfl fun j _ => ?_))
                (by positivity : (0 : ℝ) ≤ 2 ^ m)
              simp
          _ ≤ ∑ _j ∈ Finset.univ.erase cfg.challengeIdx, εSpread :=
              Finset.sum_le_sum fun j _ => hspread_bv c.1 (c.2.1 (cfg.diversifiers cfg.challengeIdx))
                cfg.challengeIdx c.2.2.1 _
          _ = ((M - 1 : ℕ) : ℝ) * εSpread := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      let fB := fun c => (PMF.map (mkR c) (uniform (BitVec m))).bind fun p =>
        bernoulliPMF (if CrossBad p.1 p.2.2.1 p.2.2.2 then (1 : ℝ) else 0)
          (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      have hsumm_l : Summable fun c => (μNoR c).toReal * (fB c true).toReal :=
        (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
          (ENNReal.tsum_le_tsum fun c => mul_le_of_le_one_right zero_le (PMF.coe_le_one (fB c) true)).trans_eq
            μNoR.tsum_coe)).congr fun c => ENNReal.toReal_mul
      have hsumm_m : Summable fun c => (μNoR c).toReal :=
        ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top μNoR.tsum_coe.le)
      have hμ1 : ∑' c, (μNoR c).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq fun c => ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one μNoR c),
          μNoR.tsum_coe, ENNReal.toReal_one]
      calc _ ≤ ∑' c, (μNoR c).toReal * (((M - 1 : ℕ) : ℝ) * εSpread) :=
            hsumm_l.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hper_c c) ENNReal.toReal_nonneg)
              (hsumm_m.mul_right _)
        _ = ((M - 1 : ℕ) : ℝ) * εSpread := by rw [tsum_mul_right, hμ1, one_mul]
    -- Combine `hpt1` via `honestFullAvg_eq_tsum`.
    have hd_avg : honestFullAvg cfg (fun smp _ _ _ =>
        if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) =
        pkeChallengeDfr cfg := by
      unfold honestFullAvg pkeChallengeDfr honestSampleAvg
      refine tsum_congr fun smp => congrArg _ ?_
      unfold avgCtPkFo
      have hpos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
          (Fintype.card (T.Pk → BitVec m) : ℝ) * (Fintype.card (LiveFoTbl T m) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, card_bitVec]; positivity
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hpos.ne']
    have hsumm_f : ∀ G : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) →
        LiveFoTbl T m → ℝ, (∀ smp hCt hPk hFO, 0 ≤ G smp hCt hPk hFO ∧ G smp hCt hPk hFO ≤ 1) →
        Summable fun p => (honestFullDist cfg p).toReal * G p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      fun G hG => (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (ENNReal.tsum_le_tsum fun p => by
          simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hG p.1 p.2.1 p.2.2.1 p.2.2.2).2)
            (honestFullDist cfg p)).trans_eq (honestFullDist cfg).tsum_coe)).congr fun p => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG p.1 p.2.1 p.2.2.1 p.2.2.2).1]
    rw [honestFullAvg_eq_tsum cfg F1 hF1, honestFullAvg_eq_tsum cfg Fmid hFmid,
      ← hd_avg, honestFullAvg_eq_tsum cfg _ (fun _ _ _ _ => by split_ifs <;> norm_num)]
    have hs1 := hsumm_f F1 hF1
    have hs2 := hsumm_f Fmid hFmid
    have hsD := hsumm_f (fun smp _ _ _ =>
      if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0)
      (fun _ _ _ _ => by split_ifs <;> norm_num)
    have hsX := hsumm_f (fun smp _ hPk hFO => if CrossBad smp hPk hFO then (1 : ℝ) else 0)
      (fun _ _ _ _ => by split_ifs <;> norm_num)
    have hx_tsum := honestFullAvg_eq_tsum cfg (fun smp _ hPk hFO => if CrossBad smp hPk hFO then (1 : ℝ) else 0)
      (fun _ _ _ _ => by split_ifs <;> norm_num)
    rw [← hs1.tsum_sub hs2]
    have hle1 : ∀ p, (honestFullDist cfg p).toReal * F1 p.1 p.2.1 p.2.2.1 p.2.2.2 -
        (honestFullDist cfg p).toReal * Fmid p.1 p.2.1 p.2.2.1 p.2.2.2 ≤
        (honestFullDist cfg p).toReal *
          (if cfg.alg.pkeDecrypt p.1.secretVec (p.1.challengeCt cfg) ≠ p.1.mStar then (1 : ℝ) else 0) +
        (honestFullDist cfg p).toReal * (if CrossBad p.1 p.2.2.1 p.2.2.2 then (1 : ℝ) else 0) :=
      fun p => by
        rw [← mul_sub, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hpt1 _ _ _ _)) ENNReal.toReal_nonneg
    have hle2 : ∀ p, -((honestFullDist cfg p).toReal * F1 p.1 p.2.1 p.2.2.1 p.2.2.2 -
        (honestFullDist cfg p).toReal * Fmid p.1 p.2.1 p.2.2.1 p.2.2.2) ≤
        (honestFullDist cfg p).toReal *
          (if cfg.alg.pkeDecrypt p.1.secretVec (p.1.challengeCt cfg) ≠ p.1.mStar then (1 : ℝ) else 0) +
        (honestFullDist cfg p).toReal * (if CrossBad p.1 p.2.2.1 p.2.2.2 then (1 : ℝ) else 0) :=
      fun p => by
        rw [neg_sub, ← mul_sub, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by rw [abs_sub_comm]; exact hpt1 _ _ _ _))
          ENNReal.toReal_nonneg
    have hneg : ∑' p, -((honestFullDist cfg p).toReal * F1 p.1 p.2.1 p.2.2.1 p.2.2.2 -
        (honestFullDist cfg p).toReal * Fmid p.1 p.2.1 p.2.2.1 p.2.2.2) =
        -(∑' p, ((honestFullDist cfg p).toReal * F1 p.1 p.2.1 p.2.2.1 p.2.2.2 -
          (honestFullDist cfg p).toReal * Fmid p.1 p.2.1 p.2.2.1 p.2.2.2)) := tsum_neg
    have hadd_le : (∑' p, ((honestFullDist cfg p).toReal *
          (if cfg.alg.pkeDecrypt p.1.secretVec (p.1.challengeCt cfg) ≠ p.1.mStar then (1 : ℝ) else 0) +
        (honestFullDist cfg p).toReal * (if CrossBad p.1 p.2.2.1 p.2.2.2 then (1 : ℝ) else 0))) ≤
        (∑' p, (honestFullDist cfg p).toReal *
          (if cfg.alg.pkeDecrypt p.1.secretVec (p.1.challengeCt cfg) ≠ p.1.mStar then (1 : ℝ) else 0)) +
        ((M - 1 : ℕ) : ℝ) * εSpread := by
      rw [hsD.tsum_add hsX, ← hx_tsum]; linarith [hcross_avg]
    exact abs_le.mpr ⟨by linarith [(hs1.sub hs2).neg.tsum_le_tsum hle2 (hsD.add hsX), hneg, hadd_le],
      by linarith [(hs1.sub hs2).tsum_le_tsum hle1 (hsD.add hsX), hadd_le]⟩
  -- Second sub-hop: `|honestFullAvg Fmid - probImplG1e| ≤ qD * εSpread` (over unqueried `hFO(x*)`).
  have hstep2 : |honestFullAvg cfg Fmid - honestFullAvg cfg F2| ≤ (qD : ℝ) * εSpread := by
    change |honestSampleAvg cfg (fun smp => avgCtPkFo (Fmid smp)) -
        honestSampleAvg cfg (fun smp => avgCtPkFo (F2 smp))| ≤ _
    refine (abs_pmf_tsum_sub_le_ihq (honestSampleDist cfg)
      (fun smp => avgCtPkFo (Fmid smp)) (fun smp => avgCtPkFo (F2 smp)) ((qD : ℝ) * εSpread)
      (fun smp => avgCtPkFo_mem_Icc_ihq _ fun hCt hPk hFO => hFmid smp hCt hPk hFO)
      (fun smp => avgCtPkFo_mem_Icc_ihq _ fun hCt hPk hFO => hF2 smp hCt hPk hFO) fun smp => ?_)
    have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    have hFOpos : (0 : ℝ) < Fintype.card (LiveFoTbl T m) := by
      rw [Fintype.card_fun, card_bitVec]; positivity
    rw [avgCtPkFo_sub]; unfold avgCtPkFo; rw [abs_div, abs_of_pos (mul_pos (mul_pos hCtpos hPkpos) hFOpos)]
    calc _ ≤ (∑ hCt, ∑ hPk,
            |(∑ hFO, (Fmid smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
              (Fintype.card (LiveFoTbl T m) : ℝ)|) /
            ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
          rw [show (Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ) *
              (Fintype.card (LiveFoTbl T m) : ℝ) =
              (Fintype.card (LiveFoTbl T m) : ℝ) *
                ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) by ring,
            ← div_div]
          refine div_le_div_of_nonneg_right ?_ (mul_pos hCtpos hPkpos).le
          calc (|∑ hCt, ∑ hPk, ∑ hFO, (Fmid smp hCt hPk hFO - F2 smp hCt hPk hFO)|) /
                  (Fintype.card (LiveFoTbl T m) : ℝ)
              ≤ (∑ hCt, ∑ hPk, |∑ hFO, (Fmid smp hCt hPk hFO - F2 smp hCt hPk hFO)|) /
                  (Fintype.card (LiveFoTbl T m) : ℝ) :=
                div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hFOpos.le
            _ = ∑ hCt, ∑ hPk, |(∑ hFO, (Fmid smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
                  (Fintype.card (LiveFoTbl T m) : ℝ)| := by
                simp_rw [abs_div, abs_of_pos hFOpos, Finset.sum_div]
      _ ≤ (∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m, (qD : ℝ) * εSpread) /
            ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ =>
            Finset.sum_le_sum fun hPk _ => ?_) (by positivity)
          by_cases hnc : pkHashNoColl cfg smp hPk
          · have hsub_fo : ∀ hFO, Fmid smp hCt hPk hFO - F2 smp hCt hPk hFO =
                (∑ hQ, (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_mid smp hPk hFO hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)))) /
                  (Fintype.card (T.Ct → BitVec m) : ℝ) := fun hFO => by
              dsimp only [Fmid, F2]; simp only [hnc, ↓reduceIte]
              rw [← sub_div, ← Finset.sum_sub_distrib]
            simp_rw [hsub_fo, ← Finset.sum_div]; rw [Finset.sum_comm, div_div, mul_comm, ← div_div, Finset.sum_div]
            refine abs_avg_le_of_forall_abs_le _ ((qD : ℝ) * εSpread) fun hQ => ?_
            -- Split `hFO` into `hFO_base` (with `x* ↦ 0#m`) and the unused value `u = hFO x*`.
            let xStar := smp.challengeFoKey cfg hPk
            let e := tableSplitAt xStar 0#m
            have havg_split : (∑ hFO : LiveFoTbl T m,
                  (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hFO hQ) (fun _ => O_mid smp hPk hFO hQ) -
                    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hFO hQ)
                      (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                        hQ hPk hFO (smp.programHKdf cfg)))) /
                  (Fintype.card (LiveFoTbl T m) : ℝ) =
                (∑ hB : {H : LiveFoTbl T m // H xStar = 0#m},
                  (∑ u : BitVec m,
                    (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                        (implG1cTables cfg smp hCt hPk hB.1 hQ) (fun _ => O_mid smp hPk hB.1 hQ) -
                      interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                        (implG1cTables cfg smp hCt hPk hB.1 hQ)
                        (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                          hQ hPk (programAt xStar u hB.1) (smp.programHKdf cfg)))) /
                    (2 ^ m : ℝ)) /
                  (Fintype.card {H : LiveFoTbl T m // H xStar = 0#m} : ℝ) := by
              have hbv : (Fintype.card (BitVec m) : ℝ) = 2 ^ m := by rw [card_bitVec]; simp
              rw [show (∑ hFO : LiveFoTbl T m, _) =
                  ∑ p : {H : LiveFoTbl T m // H xStar = 0#m} × BitVec m, _ from
                Fintype.sum_equiv e _ (fun p =>
                  let hFO := programAt xStar p.2 p.1.1
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk p.1.1 hQ) (fun _ => O_mid smp hPk p.1.1 hQ) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk p.1.1 hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg))) fun hFO => by
                  have hprog : smp.programHFO cfg hPk (programAt xStar (hFO xStar) (programAt xStar 0#m hFO)) =
                      smp.programHFO cfg hPk hFO := by
                    dsimp only [HonestSample.programHFO, xStar]
                    rw [programAt_idem, programAt_idem]
                  have htbl : implG1cTables cfg smp hCt hPk (programAt xStar 0#m hFO) hQ =
                      implG1cTables cfg smp hCt hPk hFO hQ := funext fun i => by
                    cases i <;> simp [implG1cTables, HonestSample.programHFO, xStar]
                  have homid : O_mid smp hPk (programAt xStar 0#m hFO) hQ =
                      O_mid smp hPk hFO hQ := funext fun q => by
                    dsimp only [O_mid, decapU12ValidHqOracle, HonestSample.programHFO, xStar]
                    simp [programAt_idem]
                  have hesymm : programAt xStar (hFO xStar) (programAt xStar 0#m hFO) = hFO := by
                    funext x; by_cases hx : x = xStar <;> simp [hx]
                  dsimp only [e, tableSplitAt, Equiv.coe_fn_mk]
                  rw [htbl, homid, hesymm],
                Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, hbv]
              simp_rw [← Finset.sum_div, div_div, mul_comm]
            have : Nonempty {H : LiveFoTbl T m // H xStar = 0#m} := ⟨⟨fun _ => 0#m, rfl⟩⟩
            rw [havg_split]
            refine abs_avg_le_of_forall_abs_le _ ((qD : ℝ) * εSpread) fun hB => ?_
            have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
            have hagree_u : ∀ (u : BitVec m) (q : DecapQuery T),
                ¬ (q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                  (smp.challengePk cfg) smp.mStar) →
                O_mid smp hPk hB.1 hQ q =
                  decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                    hQ hPk (programAt xStar u hB.1) (smp.programHKdf cfg) q := fun u q hnb => by
              dsimp only [O_mid, decapU12CtStarValidOracle]
              by_cases hct : q.ctX = (smp.challengeQuery cfg b).ctX
              · rw [ite_eq_left hct, ite_eq_left hct]
              · rw [ite_eq_right hct, ite_eq_right hct]
                dsimp only [decapU12ValidHqOracle]
                have hqs : q ≠ smp.challengeQuery cfg b := fun he => hct (by rw [he])
                rw [ite_eq_right hqs, ite_eq_right hqs]
                have hct_eq : (smp.challengeQuery cfg b).ctX = smp.challengeCt cfg := rfl
                rw [hct_eq]
                cases cfg.alg.aeadDecrypt _ q.aeadCt with
                | none => rfl
                | some pt =>
                  dsimp only
                  cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                  | none => rfl
                  | some j =>
                    dsimp only
                    by_cases hkey : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                        cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
                    · have hm : cfg.alg.pkeDecrypt smp.secretVec q.ctX = smp.mStar :=
                        congrArg Prod.fst hkey
                      have hjeq : j = cfg.challengeIdx := hnc (congrArg Prod.snd hkey)
                      subst hjeq
                      have h1 : smp.programHFO cfg hPk hB.1 xStar = smp.rStarBits :=
                        programAt_self xStar _ _
                      have h2 : programAt xStar u hB.1 xStar = u :=
                        programAt_self xStar _ _
                      have hnb' : ¬ q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                          (smp.pubKeys cfg cfg.challengeIdx).2 smp.mStar := hnb
                      rw [hkey, h1, h2, hm,
                        ite_eq_right (fun he => hct (by rw [he]; rfl)),
                        ite_eq_right hnb']
                    · have h1 : smp.programHFO cfg hPk hB.1 _ = hB.1 _ :=
                        programAt_ne hkey _ _
                      have h2 : programAt xStar u hB.1 _ = hB.1 _ :=
                        programAt_ne hkey _ _
                      rw [h1, h2]
            rw [abs_div, abs_of_pos h2pos]
            calc _ ≤ (∑ u : BitVec m,
                    transcriptHitProb (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hB.1 hQ) (fun _ => O_mid smp hPk hB.1 hQ)
                      (fun q => q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                        (smp.challengePk cfg) smp.mStar)) / (2 ^ m : ℝ) :=
                  div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun u _ =>
                      interactiveProb_sub_guarded_le_transcriptHitProb
                        (A.toInteractiveQAlg (honestView cfg smp b))
                        (implG1cTables cfg smp hCt hPk hB.1 hQ)
                        (decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                          hQ hPk (programAt xStar u hB.1) (smp.programHKdf cfg))
                        (O_mid smp hPk hB.1 hQ)
                        (fun q => q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                          (smp.challengePk cfg) smp.mStar)
                        (fun q hnb => (hagree_u u q hnb).symm) |> fun h => by
                          rwa [abs_sub_comm] at h)) h2pos.le
              _ = (∑ qs : Fin qD → DecapQuery T,
                    ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hB.1 hQ)
                      (fun _ => O_mid smp hPk hB.1 hQ) qD (le_refl qD) qs‖ ^ 2 *
                    ((∑ u : BitVec m, if ∃ r : Fin qD, (qs r).ctX =
                        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u) (smp.challengePk cfg) smp.mStar
                      then (1 : ℝ) else 0) / (2 ^ m : ℝ))) := by
                  unfold transcriptHitProb; rw [Finset.sum_comm, Finset.sum_div]
                  refine Finset.sum_congr rfl fun qs _ => ?_
                  rw [← mul_div_assoc, Finset.mul_sum]
                  refine congrArg (· / _) (Finset.sum_congr rfl fun u _ => by
                    dsimp only; split_ifs <;> ring)
              _ ≤ (∑ qs : Fin qD → DecapQuery T,
                    ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hB.1 hQ)
                      (fun _ => O_mid smp hPk hB.1 hQ) qD (le_refl qD) qs‖ ^ 2 *
                    ((qD : ℝ) * εSpread)) :=
                  Finset.sum_le_sum fun qs _ => mul_le_mul_of_nonneg_left (by
                    have hun : ∑ u : BitVec m, (if ∃ r : Fin qD, (qs r).ctX =
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u) (smp.challengePk cfg) smp.mStar
                        then (1 : ℝ) else 0) ≤
                        ∑ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                            (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ) := by
                      have : ∀ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                              (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ) =
                          ∑ u : BitVec m, if cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                              (smp.challengePk cfg) smp.mStar = (qs r).ctX then (1 : ℝ) else 0 :=
                        fun _ => by simp
                      simp_rw [this]; rw [Finset.sum_comm]
                      refine Finset.sum_le_sum fun u _ => ?_
                      by_cases hex : ∃ r : Fin qD, (qs r).ctX =
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u) (smp.challengePk cfg) smp.mStar
                      · rcases hex with ⟨r₀, hr₀⟩
                        rw [ite_eq_left ⟨r₀, hr₀⟩]
                        have hle := Finset.single_le_sum
                          (f := fun r : Fin qD => if cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                              (smp.challengePk cfg) smp.mStar = (qs r).ctX then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r₀)
                        simpa only [hr₀.symm, ↓reduceIte] using hle
                      · rw [ite_eq_right hex]
                        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                    calc _ ≤ (∑ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                              (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ)) / (2 ^ m : ℝ) :=
                          div_le_div_of_nonneg_right hun (by positivity)
                      _ = ∑ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                            cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                              (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ) / (2 ^ m : ℝ) :=
                          Finset.sum_div _ _ _
                      _ ≤ ∑ _r : Fin qD, εSpread :=
                          Finset.sum_le_sum fun r _ =>
                            hspread_bv smp.secretVec (smp.rhoOf (cfg.diversifiers cfg.challengeIdx))
                              cfg.challengeIdx smp.mStar (qs r).ctX
                      _ = (qD : ℝ) * εSpread := by simp [Finset.sum_const, nsmul_eq_mul]) (sq_nonneg _)
              _ = (qD : ℝ) * εSpread := by
                  rw [← Finset.sum_mul, sum_norm_sq_branchStateAux, one_mul]
          · simp only [Fmid, F2, hnc, ↓reduceIte, sub_self, Finset.sum_const_zero, zero_div, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) hεnn
      _ = (qD : ℝ) * εSpread := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hCtpos.ne', hPkpos.ne']
  calc |probImplG1d cfg A b - probImplG1e cfg A b|
      = |honestFullAvg cfg F1 - honestFullAvg cfg F2| := rfl
    _ ≤ |honestFullAvg cfg F1 - honestFullAvg cfg Fmid| +
          |honestFullAvg cfg Fmid - honestFullAvg cfg F2| := abs_sub_le _ _ _
    _ ≤ pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread := by
        linarith [hstep1, hstep2]

end Milestone3


/-! ### Compressed-`H_FO` simulation engine (Hop G1e → G1f_real → G1f_diag → G1g_recorded) -/

section CompressedFoEngine

variable {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]

/-- Dynamic optional-coordinate decompression: applies `stdDecompLocal m` at `x` when
`coord? a = some x`, and acts as the identity when `coord? a = none`. -/
noncomputable def decompAtDBOpt (m : ℕ) (coord? : A → Option X) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    match coord? q.1 with
    | none => ψ q
    | some x => ∑ d' : Option (BitVec m),
        stdDecompMat m (q.2 x) d' * ψ (q.1, Function.update q.2 x d')
  map_add' ψ φ := by
    ext ⟨a, D⟩
    simp only [PiLp.add_apply]
    cases coord? a with
    | none => simp
    | some x => simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨a, D⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases coord? a with
    | none => simp
    | some x =>
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] [Fintype X] in
private theorem decompAtDBOpt_apply_none (m : ℕ) (coord? : A → Option X)
    (ψ : QState (A × DB X m)) {a : A} (h : coord? a = none) (D : DB X m) :
    decompAtDBOpt m coord? ψ (a, D) = ψ (a, D) := by
  change (match coord? a with | none => _ | some _ => _) = _; rw [h]

omit [Fintype A] [Fintype X] in
private theorem decompAtDBOpt_apply_some (m : ℕ) (coord? : A → Option X)
    (ψ : QState (A × DB X m)) {a : A} {x : X} (h : coord? a = some x) (D : DB X m) :
    decompAtDBOpt m coord? ψ (a, D) =
      ∑ d' : Option (BitVec m), stdDecompMat m (D x) d' * ψ (a, Function.update D x d') := by
  change (match coord? a with | none => _ | some _ => _) = _; rw [h]

omit [Fintype A] [Fintype X] in
/-- `decompAtDBOpt m coord?` is involutive. -/
private theorem decompAtDBOpt_apply_self (m : ℕ) (coord? : A → Option X)
    (ψ : QState (A × DB X m)) :
    decompAtDBOpt m coord? (decompAtDBOpt m coord? ψ) = ψ := by
  ext ⟨a, D⟩
  cases h : coord? a with
  | none => rw [decompAtDBOpt_apply_none _ _ _ h, decompAtDBOpt_apply_none _ _ _ h]
  | some x =>
    have h1 := decompAtDB_apply_self m (fun _ : A => x) ψ
    have heq : ∀ χ : QState (A × DB X m), ∀ D' : DB X m,
        decompAtDBOpt m coord? χ (a, D') = decompAtDB m (fun _ : A => x) χ (a, D') :=
      fun χ D' => by rw [decompAtDBOpt_apply_some _ _ _ h, decompAtDB_apply]
    rw [heq]
    have hfib : ∑ d' : Option (BitVec m),
        stdDecompMat m (D x) d' * decompAtDBOpt m coord? ψ (a, Function.update D x d') =
        decompAtDB m (fun _ : A => x) (decompAtDB m (fun _ : A => x) ψ) (a, D) := by
      rw [decompAtDB_apply]
      exact Finset.sum_congr rfl fun d' _ => congrArg _ (heq ψ _)
    exact hfib.trans (congrArg (fun f : QState (A × DB X m) => f (a, D)) h1)

/-- `decompAtDBOpt m coord?` is unitary. -/
private theorem decompAtDBOpt_isUnitary (m : ℕ) (coord? : A → Option X) :
    IsUnitary (decompAtDBOpt (A := A) (X := X) m coord?) := fun ψ φ => by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : coord? a with
  | none =>
    exact Finset.sum_congr rfl fun D _ => by
      rw [decompAtDBOpt_apply_none _ _ _ h, decompAtDBOpt_apply_none _ _ _ h]
  | some x =>
    let ψa : QState (Unit × DB X m) := WithLp.toLp 2 fun p => ψ (a, p.2)
    let φa : QState (Unit × DB X m) := WithLp.toLp 2 fun p => φ (a, p.2)
    have hu := decompAtDB_isUnitary (A := Unit) (X := X) m (fun _ => x) ψa φa
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at hu
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hu
    refine (Finset.sum_congr rfl fun D _ => ?_).trans hu
    rw [decompAtDBOpt_apply_some _ _ _ h, decompAtDBOpt_apply_some _ _ _ h]
    change ⟪decompAtDB m (fun _ : Unit => x) ψa ((), D),
      decompAtDB m (fun _ : Unit => x) φa ((), D)⟫_ℂ = _
    rfl

/-- `decompAtDBOpt m coord?` is self-adjoint. -/
private theorem decompAtDBOpt_selfAdjoint (m : ℕ) (coord? : A → Option X)
    (ψ φ : QState (A × DB X m)) :
    ⟪decompAtDBOpt m coord? ψ, φ⟫_ℂ = ⟪ψ, decompAtDBOpt m coord? φ⟫_ℂ := by
  have hu := decompAtDBOpt_isUnitary m coord? ψ (decompAtDBOpt m coord? φ)
  rwa [decompAtDBOpt_apply_self] at hu

/-- Projector onto databases containing at least one entry `(x, some v)` satisfying `Bad x v`. -/
private noncomputable def dbHasBadProj {m : ℕ} (Bad : X → BitVec m → Prop) [DecidableRel Bad] :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    if ∃ x : X, ∃ v : BitVec m, q.2 x = some v ∧ Bad x v then ψ q else 0
  map_add' ψ φ := by
    ext q; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    ext q; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype A] [DecidableEq X] in
private theorem dbHasBadProj_apply {m : ℕ} (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    (ψ : QState (A × DB X m)) (q : A × DB X m) :
    dbHasBadProj Bad ψ q =
      if ∃ x : X, ∃ v : BitVec m, q.2 x = some v ∧ Bad x v then ψ q else 0 := rfl

/-- Commutator bound between `decompAtDBOpt m coord?` and `dbHasBadProj Bad`:
`‖[decompAtDBOpt, dbHasBadProj] ψ‖ ≤ √(2 * δ) * ‖ψ‖` when every coordinate has at most a `δ`
fraction of `Bad` outputs. -/
private theorem norm_comm_decompAtDBOpt_dbHasBadProj_le {m : ℕ}
    (coord? : A → Option X) (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ : ∀ x : X, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ δ)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
      dbHasBadProj Bad (decompAtDBOpt m coord? ψ)‖ ≤ Real.sqrt (2 * δ) * ‖ψ‖ := by
  have hsq : ‖decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
      dbHasBadProj Bad (decompAtDBOpt m coord? ψ)‖ ^ 2 ≤ 2 * δ * ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    cases hc : coord? a with
    | none =>
      have h0 : ∑ D : DB X m, ‖(decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
          dbHasBadProj Bad (decompAtDBOpt m coord? ψ)) (a, D)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun D _ => by
          change ‖decompAtDBOpt m coord? (dbHasBadProj Bad ψ) (a, D) -
            dbHasBadProj Bad (decompAtDBOpt m coord? ψ) (a, D)‖ ^ 2 = 0
          rw [decompAtDBOpt_apply_none _ _ _ hc, dbHasBadProj_apply, dbHasBadProj_apply,
            decompAtDBOpt_apply_none _ _ _ hc, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [h0]; exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    | some x =>
      let T_x : Finset (BitVec m) := Finset.univ.filter (Bad x)
      let e := dbSplitEquiv m x
      have hlhs : ∑ D : DB X m, ‖(decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
            dbHasBadProj Bad (decompAtDBOpt m coord? ψ)) (a, D)‖ ^ 2 =
          ∑ Dr : DBRest X m x, ∑ d : Option (BitVec m),
            ‖(decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
              dbHasBadProj Bad (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2 := by
        rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]; rfl
      have hrhs : ∑ D : DB X m, ‖ψ (a, D)‖ ^ 2 =
          ∑ Dr : DBRest X m x, ∑ d : Option (BitVec m), ‖ψ (a, dbMerge x Dr d)‖ ^ 2 := by
        rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]; rfl
      rw [hlhs, hrhs, Finset.mul_sum]
      refine Finset.sum_le_sum fun Dr _ => ?_
      by_cases hother : ∃ x' : X, ∃ hne : x' ≠ x, ∃ v : BitVec m, Dr ⟨x', hne⟩ = some v ∧ Bad x' v
      · have hbad_all : ∀ d : Option (BitVec m),
            ∃ x' : X, ∃ v : BitVec m, dbMerge x Dr d x' = some v ∧ Bad x' v := fun d => by
          rcases hother with ⟨x', hne, v, hDr, hb⟩
          exact ⟨x', v, by rw [dbMerge_ne hne]; exact hDr, hb⟩
        have h0 : ∑ d : Option (BitVec m),
            ‖(decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
              dbHasBadProj Bad (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun d _ => by
            change ‖decompAtDBOpt m coord? (dbHasBadProj Bad ψ) (a, dbMerge x Dr d) -
              dbHasBadProj Bad (decompAtDBOpt m coord? ψ) (a, dbMerge x Dr d)‖ ^ 2 = 0
            rw [decompAtDBOpt_apply_some _ _ _ hc, dbHasBadProj_apply,
              ite_eq_left (hbad_all d), decompAtDBOpt_apply_some _ _ _ hc]
            have heq_s : ∑ d' : Option (BitVec m),
                stdDecompMat m (dbMerge x Dr d x) d' *
                  dbHasBadProj Bad ψ (a, Function.update (dbMerge x Dr d) x d') =
                ∑ d' : Option (BitVec m),
                  stdDecompMat m (dbMerge x Dr d x) d' *
                    ψ (a, Function.update (dbMerge x Dr d) x d') :=
              Finset.sum_congr rfl fun d' _ => congrArg _ (by
                rw [update_dbMerge, dbHasBadProj_apply, ite_eq_left (hbad_all d')])
            rw [heq_s, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        rw [h0]; exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have hiff : ∀ d : Option (BitVec m),
            (∃ x' : X, ∃ v : BitVec m, dbMerge x Dr d x' = some v ∧ Bad x' v) ↔
            inSubsetOpt T_x d := fun d => by
          constructor
          · rintro ⟨x', v, hdx, hb⟩
            by_cases hx' : x' = x
            · subst hx'; rw [dbMerge_self] at hdx; subst hdx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
            · rw [dbMerge_ne hx'] at hdx; exact absurd ⟨x', hx', v, hdx, hb⟩ hother
          · intro hd
            cases d with
            | none => exact False.elim hd
            | some v => exact ⟨x, v, dbMerge_self x Dr v, (Finset.mem_filter.mp hd).2⟩
        set φ : QState (Option (BitVec m)) := WithLp.toLp 2 fun d => ψ (a, dbMerge x Dr d)
        have hfib : ∑ d : Option (BitVec m),
            ‖(decompAtDBOpt m coord? (dbHasBadProj Bad ψ) -
              dbHasBadProj Bad (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2 =
            ‖stdDecompLocal m (subsetProj T_x φ) - subsetProj T_x (stdDecompLocal m φ)‖ ^ 2 := by
          rw [QState.norm_sq_eq]; refine Finset.sum_congr rfl fun d _ => congrArg (‖·‖ ^ 2) ?_
          change decompAtDBOpt m coord? (dbHasBadProj Bad ψ) (a, dbMerge x Dr d) -
            dbHasBadProj Bad (decompAtDBOpt m coord? ψ) (a, dbMerge x Dr d) =
            stdDecompLocal m (subsetProj T_x φ) d - subsetProj T_x (stdDecompLocal m φ) d
          congr 1
          · rw [decompAtDBOpt_apply_some _ _ _ hc, stdDecompLocal_apply, dbMerge_self]
            refine Finset.sum_congr rfl fun d' _ => congrArg _ ?_
            rw [update_dbMerge, dbHasBadProj_apply]
            by_cases hd' : inSubsetOpt T_x d'
            · rw [ite_eq_left ((hiff d').mpr hd')]; cases d' with
              | none => exact False.elim hd'
              | some v => change ψ (a, dbMerge x Dr (some v)) = if v ∈ T_x then φ (some v) else 0
                          rw [ite_eq_left (show v ∈ T_x from hd')]
            · rw [ite_eq_right (fun h => hd' ((hiff d').mp h))]; cases d' with
              | none => rfl
              | some v => change 0 = if v ∈ T_x then φ (some v) else 0
                          rw [ite_eq_right (show v ∉ T_x from hd')]
          · rw [dbHasBadProj_apply]
            by_cases hd : inSubsetOpt T_x d
            · rw [ite_eq_left ((hiff d).mpr hd), decompAtDBOpt_apply_some _ _ _ hc, dbMerge_self]
              have hsub_eq : subsetProj T_x (stdDecompLocal m φ) d = stdDecompLocal m φ d := by
                cases d with
                | none => exact False.elim hd
                | some v => change (if v ∈ T_x then _ else 0) = _
                            rw [ite_eq_left (show v ∈ T_x from hd)]
              rw [hsub_eq, stdDecompLocal_apply]
              exact Finset.sum_congr rfl fun d' _ => congrArg _ (by rw [update_dbMerge])
            · rw [ite_eq_right (fun h => hd ((hiff d).mp h))]
              cases d with
              | none => rfl
              | some v => change 0 = if v ∈ T_x then _ else 0
                          rw [ite_eq_right (show v ∉ T_x from hd)]
        rw [hfib, ← QState.norm_sq_eq φ]
        exact norm_sq_comm_stdDecompLocal_subsetProj_le T_x (hδ x) φ
  have hnn : 0 ≤ Real.sqrt (2 * δ) * ‖ψ‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hsq) hnn

/-- Apply `stdDecompMat m` to every database coordinate outside `skip a`. -/
private noncomputable def decompAllExceptFinset (m : ℕ) (skip : A → Finset X) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    ∑ r : {x : X // x ∉ skip q.1} → Option (BitVec m),
      (∏ u : {x : X // x ∉ skip q.1}, stdDecompMat m (q.2 u.1) (r u)) *
        ψ (q.1, fun x => if hx : x ∉ skip q.1 then r ⟨x, hx⟩ else q.2 x)
  map_add' ψ φ := by ext ⟨_, _⟩; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext ⟨a, D⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype A] in
private theorem decompAllExceptFinset_apply (m : ℕ) (skip : A → Finset X)
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m) :
    decompAllExceptFinset m skip ψ (a, D) =
      ∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
        (∏ u : {x : X // x ∉ skip a}, stdDecompMat m (D u.1) (r u)) *
          ψ (a, fun x => if hx : x ∉ skip a then r ⟨x, hx⟩ else D x) := rfl

omit [Fintype A] in
private theorem decompAllExceptFinset_empty (m : ℕ) (ψ : QState (A × DB X m)) :
    decompAllExceptFinset m (fun _ : A => (∅ : Finset X)) ψ = decompAllOnDB m ψ := by
  ext ⟨a, D⟩; rw [decompAllOnDB_apply, decompAllExceptFinset_apply]
  let e : ({x : X // x ∉ (∅ : Finset X)} → Option (BitVec m)) ≃ DB X m :=
    { toFun := fun r x => r ⟨x, Finset.notMem_empty x⟩
      invFun := fun D' u => D' u.1
      left_inv := fun r => funext fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun r => ?_
  have hprod : ∏ u : {x : X // x ∉ (∅ : Finset X)}, stdDecompMat m (D u.1) (r u) =
      ∏ x : X, stdDecompMat m (D x) (e r x) :=
    Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun x => Finset.notMem_empty x) _ _ fun _ => rfl
  rw [hprod]; rfl

omit [Fintype A] in
/-- Peeling one coordinate `coord? a = some x` off `decompAllExceptFinset` via `decompAtDBOpt`. -/
private theorem decompAllExceptFinset_comp_decompAtDBOpt (m : ℕ)
    (skip : A → Finset X) (coord? : A → Option X)
    (hfresh : ∀ a x, coord? a = some x → x ∉ skip a)
    (ψ : QState (A × DB X m)) :
    decompAllExceptFinset m skip ψ =
      decompAllExceptFinset m (fun a => match coord? a with | none => skip a | some x => insert x (skip a))
        (decompAtDBOpt m coord? ψ) := by
  ext ⟨a, D⟩
  rw [decompAllExceptFinset_apply, decompAllExceptFinset_apply]
  cases hc : coord? a with
  | none =>
    simp only [decompAtDBOpt_apply_none _ _ _ hc]
  | some x₀ =>
    have hnx : x₀ ∉ skip a := hfresh a x₀ hc
    let skip' := insert x₀ (skip a)
    let e : ({x : X // x ∉ skip a} → Option (BitVec m)) ≃
        Option (BitVec m) × ({x : X // x ∉ skip'} → Option (BitVec m)) :=
      { toFun := fun r => (r ⟨x₀, hnx⟩, fun u => r ⟨u.1, fun h => u.2 (Finset.mem_insert_of_mem h)⟩)
        invFun := fun p u =>
          if h : u.1 = x₀ then p.1
          else p.2 ⟨u.1, by intro hm; rcases Finset.mem_insert.mp hm with rfl | h2; exact h rfl; exact u.2 h2⟩
        left_inv := fun r => funext fun ⟨x, hx⟩ => by
          by_cases h : x = x₀
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨d, r'⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by
          have hne : x ≠ x₀ := fun h => hx (h ▸ Finset.mem_insert_self x₀ (skip a))
          simp [hne]) }
    have hlhs : ∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          ψ (a, fun x => if hx : x ∉ skip a then r ⟨x, hx⟩ else D x) =
        ∑ r' : {x : X // x ∉ skip'} → Option (BitVec m),
          (∏ u : {x : X // x ∉ skip'}, stdDecompMat m (D u.1) (r' u)) *
            decompAtDBOpt m coord? ψ (a, fun x => if hx : x ∉ skip' then r' ⟨x, hx⟩ else D x) := by
      rw [Fintype.sum_equiv e _ (fun p =>
          (stdDecompMat m (D x₀) p.1 * ∏ u : {x : X // x ∉ skip'}, stdDecompMat m (D u.1) (p.2 u)) *
            ψ (a, Function.update (fun x => if hx : x ∉ skip' then p.2 ⟨x, hx⟩ else D x) x₀ p.1))
        fun r => ?_, Fintype.sum_prod_type_right]
      · refine Finset.sum_congr rfl fun r' _ => ?_
        rw [decompAtDBOpt_apply_some _ _ _ hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ => ?_
        have hnot : ¬ x₀ ∉ skip' := fun h => h (Finset.mem_insert_self x₀ _)
        dsimp only
        rw [dite_eq_right hnot]; ring
      · have hprod : ∏ u : {x : X // x ∉ skip a}, stdDecompMat m (D u.1) (r u) =
            stdDecompMat m (D x₀) (r ⟨x₀, hnx⟩) *
              ∏ u : {x : X // x ∉ skip'}, stdDecompMat m (D u.1)
                (r ⟨u.1, fun h => u.2 (Finset.mem_insert_of_mem h)⟩) := by
          let eu : {x : X // x ∉ skip a} ≃ Unit ⊕ {x : X // x ∉ skip'} :=
            { toFun := fun u => if h : u.1 = x₀ then Sum.inl ()
                else Sum.inr ⟨u.1, by intro hm; rcases Finset.mem_insert.mp hm with rfl | h2; exact h rfl; exact u.2 h2⟩
              invFun := Sum.elim (fun _ => ⟨x₀, hnx⟩) (fun u => ⟨u.1, fun h => u.2 (Finset.mem_insert_of_mem h)⟩)
              left_inv := fun ⟨x, hx⟩ => by by_cases h : x = x₀ <;> [subst h; skip] <;> simp [*]
              right_inv := fun s => by cases s with
                | inl _ => simp
                | inr u =>
                  have hne : u.1 ≠ x₀ := fun h => u.2 (h ▸ Finset.mem_insert_self _ _)
                  simp [hne] }
          rw [Fintype.prod_equiv eu _ (Sum.elim (fun _ => stdDecompMat m (D x₀) (r ⟨x₀, hnx⟩))
            (fun u => stdDecompMat m (D u.1) (r ⟨u.1, fun h => u.2 (Finset.mem_insert_of_mem h)⟩)))
            fun ⟨x, hx⟩ => by by_cases h : x = x₀ <;> [subst h; skip] <;> simp [eu, *],
            Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton]
          rfl
        rw [hprod]
        refine congrArg _ (congrArg ψ (Prod.ext rfl (funext fun x => ?_)))
        by_cases hx0 : x = x₀
        · subst hx0; simp [e, hnx]
        · by_cases hxs : x ∉ skip a
          · have hxs' : x ∉ skip' := by intro hm; rcases Finset.mem_insert.mp hm with rfl | h2; exact hx0 rfl; exact hxs h2
            simp [e, hx0, hxs, hxs']
          · have hxs' : ¬ x ∉ skip' := fun h => hxs (fun hm => h (Finset.mem_insert_of_mem hm))
            simp [e, hx0, hxs, hxs']
    rw [hlhs]

omit [Fintype A] in
/-- Any basis-permutation involution `f : A × DB X m → A × DB X m` that leaves `a` fixed,
leaves all coordinates outside `skip a` fixed, and depends on `D` only inside `skip a`
commutes with `decompAllExceptFinset m skip`. -/
private theorem decompAllExceptFinset_comm_invol {m : ℕ} (skip : A → Finset X)
    (f : A × DB X m → A × DB X m)
    (hf_a : ∀ a D, (f (a, D)).1 = a)
    (hf_out : ∀ a D x, x ∉ skip a → (f (a, D)).2 x = D x)
    (hf_dep : ∀ a D D', (∀ x ∈ skip a, D' x = D x) →
      (∀ x ∈ skip a, (f (a, D')).2 x = (f (a, D)).2 x))
    (ψ : QState (A × DB X m)) :
    decompAllExceptFinset m skip (involUnitary f ψ) =
      involUnitary f (decompAllExceptFinset m skip ψ) := by
  ext ⟨a, D⟩
  rw [decompAllExceptFinset_apply, involUnitary_apply,
    show f (a, D) = ((f (a, D)).1, (f (a, D)).2) from rfl, hf_a a D, decompAllExceptFinset_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [involUnitary_apply]
  have hprod : ∏ u : {x : X // x ∉ skip a}, stdDecompMat m (D u.1) (r u) =
      ∏ u : {x : X // x ∉ skip a}, stdDecompMat m ((f (a, D)).2 u.1) (r u) :=
    Finset.prod_congr rfl fun u _ => by rw [hf_out a D u.1 u.2]
  rw [hprod]
  refine congrArg _ (congrArg ψ (Prod.ext (hf_a a _) (funext fun x => ?_)))
  by_cases hx : x ∉ skip a
  · dsimp only
    rw [hf_out a _ x hx, dite_eq_left hx, dite_eq_left hx]
  · dsimp only
    rw [dite_eq_right hx]
    exact hf_dep a D (fun x => if hx : x ∉ skip a then r ⟨x, hx⟩ else D x)
      (fun x' hx' => by rw [dite_eq_right (not_not.mpr hx')]) x (not_not.mp hx)

/-- `decompAllExceptFinset m skip` is unitary. -/
private theorem decompAllExceptFinset_isUnitary (m : ℕ) (skip : A → Finset X) :
    IsUnitary (decompAllExceptFinset (A := A) (X := X) m skip) := by
  have hinv : ∀ ψ, decompAllExceptFinset m skip (decompAllExceptFinset m skip ψ) = ψ := fun ψ => by
    ext ⟨a, D⟩
    rw [decompAllExceptFinset_apply]
    simp_rw [decompAllExceptFinset_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep1 : ∀ s : {x : X // x ∉ skip a} → Option (BitVec m),
        (∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
          (∏ u, stdDecompMat m (D u.1) (r u)) *
            ((∏ u, stdDecompMat m (if hx : u.1 ∉ skip a then r ⟨u.1, hx⟩ else D u.1) (s u)) *
              ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else
                if hx' : x ∉ skip a then r ⟨x, hx'⟩ else D x))) =
        (if ∀ u : {x : X // x ∉ skip a}, D u.1 = s u then (1 : ℂ) else 0) *
          ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else D x) := fun s => by
      have hsimp : ∀ r : {x : X // x ∉ skip a} → Option (BitVec m),
          (∏ u, stdDecompMat m (D u.1) (r u)) *
            ((∏ u, stdDecompMat m (if hx : u.1 ∉ skip a then r ⟨u.1, hx⟩ else D u.1) (s u)) *
              ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else
                if hx' : x ∉ skip a then r ⟨x, hx'⟩ else D x)) =
          ((∏ u, stdDecompMat m (D u.1) (r u)) * (∏ u, stdDecompMat m (r u) (s u))) *
            ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else D x) := fun r => by
        have hp : ∏ u : {x : X // x ∉ skip a},
              stdDecompMat m (if hx : u.1 ∉ skip a then r ⟨u.1, hx⟩ else D u.1) (s u) =
            ∏ u, stdDecompMat m (r u) (s u) :=
          Finset.prod_congr rfl fun u _ => by rw [dite_eq_left u.2]
        have ha : (fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else
              if hx' : x ∉ skip a then r ⟨x, hx'⟩ else D x) =
            (fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else D x) :=
          funext fun x => by by_cases hx : x ∉ skip a <;> simp [hx]
        rw [hp, ha]; ring
      simp_rw [hsimp, ← Finset.sum_mul]
      congr 1
      calc ∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
              (∏ u, stdDecompMat m (D u.1) (r u)) * (∏ u, stdDecompMat m (r u) (s u))
          = ∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
              ∏ u, (stdDecompMat m (D u.1) (r u) * stdDecompMat m (r u) (s u)) :=
            Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
        _ = ∏ u : {x : X // x ∉ skip a}, ∑ d : Option (BitVec m),
              stdDecompMat m (D u.1) d * stdDecompMat m d (s u) :=
            (Fintype.prod_sum fun u d => stdDecompMat m (D u.1) d * stdDecompMat m d (s u)).symm
        _ = ∏ u : {x : X // x ∉ skip a}, if D u.1 = s u then (1 : ℂ) else 0 :=
            Finset.prod_congr rfl fun u _ => stdDecompMat_mul_self m (D u.1) (s u)
        _ = if ∀ u : {x : X // x ∉ skip a}, D u.1 = s u then (1 : ℂ) else 0 := by
            by_cases hall : ∀ u : {x : X // x ∉ skip a}, D u.1 = s u
            · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun u _ => ite_eq_left (hall u)
            · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨u₀, hu₀⟩
              exact Finset.prod_eq_zero (Finset.mem_univ u₀) (ite_eq_right hu₀)
    simp_rw [hstep1]
    rw [Finset.sum_eq_single_of_mem (fun u : {x : X // x ∉ skip a} => D u.1) (Finset.mem_univ _)]
    · simp only [implies_true, ↓reduceIte, one_mul]
      exact congrArg ψ (Prod.ext rfl (funext fun x => by simp))
    · intro s _ hne
      have : ¬ ∀ u : {x : X // x ∉ skip a}, D u.1 = s u :=
        fun h => hne (funext fun u => (h u).symm)
      rw [ite_eq_right this, zero_mul]
  have hsa : ∀ ψ φ, ⟪decompAllExceptFinset m skip ψ, φ⟫_ℂ =
      ⟪ψ, decompAllExceptFinset m skip φ⟫_ℂ := fun ψ φ => by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    let S := {x : X // x ∉ skip a}
    let e : DB X m ≃ (S → Option (BitVec m)) × ({x : X // x ∈ skip a} → Option (BitVec m)) :=
      { toFun := fun D => (fun u => D u.1, fun u => D u.1)
        invFun := fun p x => if hx : x ∉ skip a then p.1 ⟨x, hx⟩ else p.2 ⟨x, not_not.mp hx⟩
        left_inv := fun D => funext fun x => by dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨x, hx⟩ => by simp [hx])
          (funext fun ⟨x, hx⟩ => by simp [hx]) }
    have hsymm : ∀ u v : Option (BitVec m), stdDecompMat m u v = stdDecompMat m v u := fun u v => by
      cases u <;> cases v <;> simp [stdDecompMat, eq_comm]
    have hprod_e : ∀ (p1 r : S → Option (BitVec m)) (p2 : {x : X // x ∈ skip a} → Option (BitVec m)),
        (∏ u : S, stdDecompMat m (e.symm (p1, p2) u.1) (r u)) =
        ∏ u : S, stdDecompMat m (p1 u) (r u) := fun p1 r p2 =>
      Finset.prod_congr rfl fun u _ => by simp [e, u.2]
    have harg_e : ∀ (r : S → Option (BitVec m)) (p1 : S → Option (BitVec m))
        (p2 : {x : X // x ∈ skip a} → Option (BitVec m)),
        (fun x => if hx : x ∉ skip a then r ⟨x, hx⟩ else e.symm (p1, p2) x) = e.symm (r, p2) :=
      fun r p1 p2 => funext fun x => by
        by_cases hx : x ∉ skip a
        · simp [e, hx]
        · have hm : x ∈ skip a := not_not.mp hx
          simp [e, hm]
    have hstep : ∀ (χ₁ χ₂ : QState (A × DB X m)),
        ∑ D : DB X m, ⟪decompAllExceptFinset m skip χ₁ (a, D), χ₂ (a, D)⟫_ℂ =
        ∑ p2 : {x : X // x ∈ skip a} → Option (BitVec m),
          ∑ p1 : S → Option (BitVec m), ∑ r : S → Option (BitVec m),
            (∏ u : S, stdDecompMat m (p1 u) (r u)) *
              ⟪χ₁ (a, e.symm (r, p2)), χ₂ (a, e.symm (p1, p2))⟫_ℂ := fun χ₁ χ₂ => by
      rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p1 _ => ?_
      rw [decompAllExceptFinset_apply, sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hprod_e, harg_e]
      change ⟪(∏ u : S, stdDecompMat m (p1 u) (r u)) • χ₁ (a, e.symm (r, p2)),
        χ₂ (a, e.symm (p1, p2))⟫_ℂ = _
      rw [inner_smul_left, map_prod]
      have hreal : ∏ u : S, starRingEnd ℂ (stdDecompMat m (p1 u) (r u)) =
          ∏ u : S, stdDecompMat m (p1 u) (r u) :=
        Finset.prod_congr rfl fun u _ => by
          cases p1 u <;> cases r u <;> simp [stdDecompMat, map_pow, Complex.conj_ofNat]
      rw [hreal]
    rw [hstep ψ φ]
    calc ∑ p2 : {x : X // x ∈ skip a} → Option (BitVec m),
            ∑ p1 : S → Option (BitVec m), ∑ r : S → Option (BitVec m),
              (∏ u : S, stdDecompMat m (p1 u) (r u)) *
                ⟪ψ (a, e.symm (r, p2)), φ (a, e.symm (p1, p2))⟫_ℂ
        = ∑ p2, ∑ r, ∑ p1, (∏ u : S, stdDecompMat m (r u) (p1 u)) *
            ⟪ψ (a, e.symm (r, p2)), φ (a, e.symm (p1, p2))⟫_ℂ :=
          Finset.sum_congr rfl fun _ _ => (Finset.sum_comm).trans
            (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p1 _ =>
              congrArg (· * _) (Finset.prod_congr rfl fun u _ => hsymm (p1 u) (r u)))
      _ = ∑ p2, ∑ r, ⟪ψ (a, e.symm (r, p2)),
            ∑ p1 : S → Option (BitVec m),
              (∏ u : S, stdDecompMat m (r u) (p1 u)) * φ (a, e.symm (p1, p2))⟫_ℂ :=
          Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun r _ => by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            change _ = ⟪ψ (a, e.symm (r, p2)),
              (∏ u : S, stdDecompMat m (r u) (p1 u)) • φ (a, e.symm (p1, p2))⟫_ℂ
            rw [inner_smul_right]
      _ = ∑ D : DB X m, ⟪ψ (a, D), decompAllExceptFinset m skip φ (a, D)⟫_ℂ := by
          rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun r _ => ?_
          rw [decompAllExceptFinset_apply]
          exact congrArg (⟪ψ (a, e.symm (r, p2)), ·⟫_ℂ) (Finset.sum_congr rfl fun p1 _ => by
            rw [hprod_e, harg_e])
  intro ψ φ
  rw [hsa, hinv]

end CompressedFoEngine

/-! ### Milestone 3a: Compressed-`H_FO` live execution (`G1e → G1f_real → G1f_diag → G1g_recorded`) -/

section Milestone3a

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

/-- Abbreviation for the `MixedLiveBasis` specialized to Xiphos with target oracle `.H_FO`. -/
abbrev ImplBasis (T : XiphosTypes) (m qD : ℕ) (W : Type) :=
  MixedLiveBasis (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
    (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) (m := m) .H_FO

/-- Non-DB prefix of `ImplBasis` so `CompressedFoEngine` applies directly. -/
abbrev ImplPref (T : XiphosTypes) (m qD : ℕ) (W : Type) :=
  (T.Msg × T.PkHash) × BitVec m ×
    MixedLiveWS (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
      (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD)

/-- Reassociation equivalence `ImplBasis ≃ ImplPref × DB (T.Msg × T.PkHash) m`. -/
def implBasisEquiv :
    ImplBasis T m qD W ≃ ImplPref T m qD W × DB (T.Msg × T.PkHash) m where
  toFun t := ((t.1, t.2.1, t.2.2.1), t.2.2.2)
  invFun p := (p.1.1, p.1.2.1, p.1.2.2, p.2)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl

section LiftHelpers

variable [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]

abbrev ISt := QState (ImplBasis T m qD W)
abbrev IOp := ISt (T := T) (m := m) (qD := qD) (W := W) →ₗ[ℂ]
  ISt (T := T) (m := m) (qD := qD) (W := W)

/-- Conjugate an operator on `QState (ImplPref × DB)` into `QState ImplBasis`. -/
noncomputable def liftImplOp
    (U : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m)) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  (equivUnitary implBasisEquiv.symm).comp (U.comp (equivUnitary implBasisEquiv))

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem liftImplOp_apply
    (U : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m))
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (a : T.Msg × T.PkHash) (b : BitVec m)
    (ws : MixedLiveWS (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
      (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD))
    (D : DB (T.Msg × T.PkHash) m) :
    liftImplOp U ψ (a, b, ws, D) =
      U (WithLp.toLp 2 fun p => ψ (p.1.1, p.1.2.1, p.1.2.2, p.2)) ((a, b, ws), D) := rfl

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem liftImplOp_isUnitary
    {U : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m)}
    (hU : IsUnitary U) : IsUnitary (liftImplOp U) := fun ψ φ => by
  simp only [liftImplOp, LinearMap.comp_apply]
  rw [equivUnitary_inner, hU, equivUnitary_inner]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg]
  [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem liftImplOp_comp
    (U V : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m)) :
    (liftImplOp U).comp (liftImplOp V) = liftImplOp (U.comp V) := by
  ext ψ t
  change U (equivUnitary implBasisEquiv (equivUnitary implBasisEquiv.symm
    (V (equivUnitary implBasisEquiv ψ)))) (implBasisEquiv t) =
    U (V (equivUnitary implBasisEquiv ψ)) (implBasisEquiv t)
  have h : equivUnitary implBasisEquiv (equivUnitary implBasisEquiv.symm
      (V (equivUnitary implBasisEquiv ψ))) = V (equivUnitary implBasisEquiv ψ) := by
    ext ⟨⟨_, _, _⟩, _⟩; rfl
  rw [h]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem decompAllExceptFinset_isUnitary_impl
    (skip : ImplPref T m qD W → Finset (T.Msg × T.PkHash)) :
    IsUnitary (liftImplOp (decompAllExceptFinset m skip)) :=
  liftImplOp_isUnitary (decompAllExceptFinset_isUnitary m skip)

private theorem decompAllExceptFinset_apply_self_impl {A X : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (skip : A → Finset X) (ψ : QState (A × DB X m)) :
    decompAllExceptFinset m skip (decompAllExceptFinset m skip ψ) = ψ := by
  ext ⟨a, D⟩
  rw [decompAllExceptFinset_apply]
  simp_rw [decompAllExceptFinset_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep1 : ∀ s : {x : X // x ∉ skip a} → Option (BitVec m),
      (∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          ((∏ u, stdDecompMat m (if hx : u.1 ∉ skip a then r ⟨u.1, hx⟩ else D u.1) (s u)) *
            ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else
              if hx' : x ∉ skip a then r ⟨x, hx'⟩ else D x))) =
      (if ∀ u : {x : X // x ∉ skip a}, D u.1 = s u then (1 : ℂ) else 0) *
        ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else D x) := fun s => by
    have hsimp : ∀ r : {x : X // x ∉ skip a} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          ((∏ u, stdDecompMat m (if hx : u.1 ∉ skip a then r ⟨u.1, hx⟩ else D u.1) (s u)) *
            ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else
              if hx' : x ∉ skip a then r ⟨x, hx'⟩ else D x)) =
        ((∏ u, stdDecompMat m (D u.1) (r u)) * (∏ u, stdDecompMat m (r u) (s u))) *
          ψ (a, fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else D x) := fun r => by
      have hp : ∏ u : {x : X // x ∉ skip a},
            stdDecompMat m (if hx : u.1 ∉ skip a then r ⟨u.1, hx⟩ else D u.1) (s u) =
          ∏ u, stdDecompMat m (r u) (s u) :=
        Finset.prod_congr rfl fun u _ => by rw [dite_eq_left u.2]
      have ha : (fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else
            if hx' : x ∉ skip a then r ⟨x, hx'⟩ else D x) =
          (fun x => if hx : x ∉ skip a then s ⟨x, hx⟩ else D x) :=
        funext fun x => by by_cases hx : x ∉ skip a <;> simp [hx]
      rw [hp, ha]; ring
    simp_rw [hsimp, ← Finset.sum_mul]
    congr 1
    calc ∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
            (∏ u, stdDecompMat m (D u.1) (r u)) * (∏ u, stdDecompMat m (r u) (s u))
        = ∑ r : {x : X // x ∉ skip a} → Option (BitVec m),
            ∏ u, (stdDecompMat m (D u.1) (r u) * stdDecompMat m (r u) (s u)) :=
          Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
      _ = ∏ u : {x : X // x ∉ skip a}, ∑ d : Option (BitVec m),
            stdDecompMat m (D u.1) d * stdDecompMat m d (s u) :=
          (Fintype.prod_sum fun u d => stdDecompMat m (D u.1) d * stdDecompMat m d (s u)).symm
      _ = ∏ u : {x : X // x ∉ skip a}, if D u.1 = s u then (1 : ℂ) else 0 :=
          Finset.prod_congr rfl fun u _ => stdDecompMat_mul_self m (D u.1) (s u)
      _ = if ∀ u : {x : X // x ∉ skip a}, D u.1 = s u then (1 : ℂ) else 0 := by
          by_cases hall : ∀ u : {x : X // x ∉ skip a}, D u.1 = s u
          · rw [ite_eq_left hall]; exact Finset.prod_eq_one fun u _ => ite_eq_left (hall u)
          · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨u₀, hu₀⟩
            exact Finset.prod_eq_zero (Finset.mem_univ u₀) (ite_eq_right hu₀)
  simp_rw [hstep1]
  rw [Finset.sum_eq_single_of_mem (fun u : {x : X // x ∉ skip a} => D u.1) (Finset.mem_univ _)]
  · simp only [implies_true, ↓reduceIte, one_mul]
    exact congrArg ψ (Prod.ext rfl (funext fun x => by simp))
  · intro s _ hne
    have : ¬ ∀ u : {x : X // x ∉ skip a}, D u.1 = s u :=
      fun h => hne (funext fun u => (h u).symm)
    rw [ite_eq_right this, zero_mul]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Seed]
  [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `decompExceptLift m xStar` equals `liftImplOp (decompAllExceptFinset m (fun _ => {xStar}))`. -/
private theorem decompExceptLift_eq_liftImplOp (xStar : T.Msg × T.PkHash)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    decompExceptLift m xStar ψ =
      liftImplOp (decompAllExceptFinset m (fun _ : ImplPref T m qD W => ({xStar} : Finset _))) ψ := by
  ext ⟨a, b, ws, D⟩
  rw [decompExceptLift_apply, liftImplOp_apply, decompAllExceptFinset_apply]
  let e : DBRest (T.Msg × T.PkHash) m xStar ≃
      ({x : T.Msg × T.PkHash // x ∉ ({xStar} : Finset _)} → Option (BitVec m)) :=
    { toFun := fun Dr u => Dr ⟨u.1, Finset.notMem_singleton.mp u.2⟩
      invFun := fun r u => r ⟨u.1, Finset.notMem_singleton.mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun Dr => ?_
  congr 1
  · exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun x => Finset.notMem_singleton.symm)
      _ _ fun _ => rfl
  · refine congrArg ψ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun x => ?_))))
    by_cases hx : x = xStar
    · subst hx; simp [dbMerge_self]
    · have hnm : x ∉ ({xStar} : Finset _) := Finset.notMem_singleton.mpr hx
      simp [dbMerge_ne hx, e, hnm]

/-- Projector onto databases where coordinate `coord? a = some x` holds `some v` with `Bad x v`. -/
private noncomputable def badAtOptProj {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    {m : ℕ} (coord? : A → Option X) (Bad : X → BitVec m → Prop) [DecidableRel Bad] :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    match coord? q.1 with
    | none => 0
    | some x => match q.2 x with
      | some v => if Bad x v then ψ q else 0
      | none => 0
  map_add' ψ φ := by
    ext ⟨a, D⟩; simp only [PiLp.add_apply]
    cases h : coord? a with
    | none => simp
    | some x => cases hd : D x with
      | none => simp [hd]
      | some v => by_cases hb : Bad x v <;> simp [hd, hb]
  map_smul' c ψ := by
    ext ⟨a, D⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases h : coord? a with
    | none => simp
    | some x => cases hd : D x with
      | none => simp [hd]
      | some v => by_cases hb : Bad x v <;> simp [hd, hb]

private theorem badAtOptProj_apply {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    {m : ℕ} (coord? : A → Option X) (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m) :
    badAtOptProj coord? Bad ψ (a, D) =
      match coord? a with
      | none => 0
      | some x => match D x with
        | some v => if Bad x v then ψ (a, D) else 0
        | none => 0 := rfl

private theorem norm_badAtOptProj_le_dbHasBadProj {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord? : A → Option X) (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    (ψ : QState (A × DB X m)) :
    ‖badAtOptProj coord? Bad ψ‖ ≤ ‖dbHasBadProj Bad ψ‖ := by
  have hsq : ‖badAtOptProj coord? Bad ψ‖ ^ 2 ≤ ‖dbHasBadProj Bad ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq]
    refine Finset.sum_le_sum fun ⟨a, D⟩ _ => ?_
    rw [badAtOptProj_apply, dbHasBadProj_apply]
    cases coord? a with
    | none => simp
    | some x =>
      dsimp only
      cases hDx : D x with
      | none => simp
      | some v =>
        dsimp only
        by_cases hb : Bad x v
        · rw [ite_eq_left hb, ite_eq_left ⟨x, v, hDx, hb⟩]
        · rw [ite_eq_right hb]; simp
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- `decompAllExceptFinset m skip` commutes exactly with `badAtOptProj coord? Bad` whenever
`coord? a = some x → x ∈ skip a`. -/
private theorem decompAllExceptFinset_comm_badAtOptProj {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (skip : A → Finset X) (coord? : A → Option X)
    (hsub : ∀ a x, coord? a = some x → x ∈ skip a)
    (Bad : X → BitVec m → Prop) [DecidableRel Bad] (ψ : QState (A × DB X m)) :
    decompAllExceptFinset m skip (badAtOptProj coord? Bad ψ) =
      badAtOptProj coord? Bad (decompAllExceptFinset m skip ψ) := by
  ext ⟨a, D⟩
  rw [decompAllExceptFinset_apply, badAtOptProj_apply]
  cases hc : coord? a with
  | none =>
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [badAtOptProj_apply, hc, mul_zero]
  | some x =>
    have hmem : x ∈ skip a := hsub a x hc
    have hval : ∀ r : {x' : X // x' ∉ skip a} → Option (BitVec m),
        (if hx : x ∉ skip a then r ⟨x, hx⟩ else D x) = D x :=
      fun _ => dite_eq_right (not_not.mpr hmem)
    dsimp only
    cases hDx : D x with
    | none =>
      exact Finset.sum_eq_zero fun r _ => by
        simp [badAtOptProj_apply, hc, hmem, hDx]
    | some v =>
      dsimp only
      by_cases hb : Bad x v
      · rw [ite_eq_left hb, decompAllExceptFinset_apply]
        refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
        simp [badAtOptProj_apply, hc, hmem, hDx, hb]
      · rw [ite_eq_right hb]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [badAtOptProj_apply, hc, hmem, hDx, hb]

/-- Single-coordinate commutator bound `‖[decompAtDBOpt, badAtOptProj] ψ‖ ≤ √(2 * δ) * ‖ψ‖`. -/
private theorem norm_comm_decompAtDBOpt_badAtOptProj_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord? : A → Option X) (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ : ∀ x : X, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ δ)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
      badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)‖ ≤ Real.sqrt (2 * δ) * ‖ψ‖ := by
  have hsq : ‖decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
      badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)‖ ^ 2 ≤ 2 * δ * ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    cases hc : coord? a with
    | none =>
      have h0 : ∑ D : DB X m, ‖(decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
          badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)) (a, D)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun D _ => by
          change ‖decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) (a, D) -
            badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ) (a, D)‖ ^ 2 = 0
          rw [decompAtDBOpt_apply_none _ _ _ hc, badAtOptProj_apply, badAtOptProj_apply, hc,
            sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [h0]; exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    | some x =>
      let T_x : Finset (BitVec m) := Finset.univ.filter (Bad x)
      rw [← Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl, Fintype.sum_prod_type,
        ← Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl, Fintype.sum_prod_type,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun Dr _ => ?_
      set φ : QState (Option (BitVec m)) := WithLp.toLp 2 fun d => ψ (a, dbMerge x Dr d)
      have hfib : ∑ d : Option (BitVec m),
          ‖(decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
            badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2 =
          ‖stdDecompLocal m (subsetProj T_x φ) - subsetProj T_x (stdDecompLocal m φ)‖ ^ 2 := by
        rw [QState.norm_sq_eq]; refine Finset.sum_congr rfl fun d _ => congrArg (‖·‖ ^ 2) ?_
        change decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) (a, dbMerge x Dr d) -
          badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ) (a, dbMerge x Dr d) =
          stdDecompLocal m (subsetProj T_x φ) d - subsetProj T_x (stdDecompLocal m φ) d
        congr 1
        · rw [decompAtDBOpt_apply_some _ _ _ hc, stdDecompLocal_apply, dbMerge_self]
          refine Finset.sum_congr rfl fun d' _ => congrArg _ ?_
          rw [update_dbMerge, badAtOptProj_apply, hc]; dsimp only; rw [dbMerge_self]
          cases d' with
          | none => rfl
          | some v =>
            rw [subsetProj, coordProj_apply]
            have hmem : ∀ h : Bad x v, (some v : Option (BitVec m)) ∈
                {d | inSubsetOpt T_x d} := fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            have hnmem : ∀ h : ¬ Bad x v, (some v : Option (BitVec m)) ∉
                {d | inSubsetOpt T_x d} := fun h hm =>
              h (Finset.mem_filter.mp (show v ∈ T_x from hm)).2
            dsimp only
            by_cases hb : Bad x v
            · rw [ite_eq_left hb, ite_eq_left (hmem hb)]
            · rw [ite_eq_right hb, ite_eq_right (hnmem hb)]
        · rw [badAtOptProj_apply, hc]; dsimp only; rw [dbMerge_self]
          cases d with
          | none => rfl
          | some v =>
            change (if Bad x v then decompAtDBOpt m coord? ψ (a, dbMerge x Dr (some v)) else 0) =
              if v ∈ T_x then stdDecompLocal m φ (some v) else 0
            by_cases hb : Bad x v
            · have hm : v ∈ T_x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
              rw [ite_eq_left hb, ite_eq_left hm, decompAtDBOpt_apply_some _ _ _ hc,
                stdDecompLocal_apply, dbMerge_self]
              exact Finset.sum_congr rfl fun d' _ => congrArg _ (by rw [update_dbMerge])
            · have hm : v ∉ T_x := fun h => hb (Finset.mem_filter.mp h).2
              rw [ite_eq_right hb, ite_eq_right hm]
      change (∑ d : Option (BitVec m), ‖(decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
        badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2) ≤
        2 * δ * ∑ d : Option (BitVec m), ‖ψ (a, dbMerge x Dr d)‖ ^ 2
      rw [hfib, ← QState.norm_sq_eq φ]
      exact norm_sq_comm_stdDecompLocal_subsetProj_le T_x (hδ x) φ
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hsq)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Key single-coordinate bound linking `badAtOptProj` in the decompressed basis to
`dbHasBadProj` in the compressed basis:
`‖badAtOptProj coord? Bad (decompAllExceptFinset skip ψ)‖ ≤ ‖dbHasBadProj Bad ψ‖ + √(2 * δ) * ‖ψ‖`. -/
private theorem norm_badAtOptProj_decompAllExcept_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (skip : A → Finset X) (coord? : A → Option X)
    (hfresh : ∀ a x, coord? a = some x → x ∉ skip a)
    (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ : ∀ x : X, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ δ)
    (ψ : QState (A × DB X m)) :
    ‖badAtOptProj coord? Bad (decompAllExceptFinset m skip ψ)‖ ≤
      ‖dbHasBadProj Bad ψ‖ + Real.sqrt (2 * δ) * ‖ψ‖ := by
  let skip' : A → Finset X := fun a =>
    match coord? a with | none => skip a | some x => insert x (skip a)
  rw [decompAllExceptFinset_comp_decompAtDBOpt m skip coord? hfresh ψ,
    ← decompAllExceptFinset_comm_badAtOptProj skip' coord?
      (fun a x hx => by dsimp only [skip']; rw [hx]; exact Finset.mem_insert_self x (skip a)) Bad,
    (decompAllExceptFinset_isUnitary m skip').norm_eq]
  have htri : ‖badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)‖ ≤
      ‖decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ)‖ +
      ‖decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
        badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ)‖ := by
    have := norm_sub_le (decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ))
      (decompAtDBOpt m coord? (badAtOptProj coord? Bad ψ) -
        badAtOptProj coord? Bad (decompAtDBOpt m coord? ψ))
    simpa [sub_sub_cancel] using this
  refine htri.trans ?_
  rw [IsUnitary.norm_eq (decompAtDBOpt_isUnitary m coord?)]
  exact add_le_add (norm_badAtOptProj_le_dbHasBadProj coord? Bad ψ)
    (norm_comm_decompAtDBOpt_badAtOptProj_le coord? Bad hδ_nn hδ ψ)

/-- Dynamic-coordinate optional subset projector on `QState (A × DB X m)`. -/
private noncomputable def subsetOptProj {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    {m : ℕ} (coord? : A → Option X) (Tset : A → Finset (BitVec m)) :
    QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m) where
  toFun ψ := WithLp.toLp 2 fun q =>
    match coord? q.1 with
    | none => 0
    | some x => if inSubsetOpt (Tset q.1) (q.2 x) then ψ q else 0
  map_add' ψ φ := by
    ext ⟨a, D⟩; simp only [PiLp.add_apply]
    cases h : coord? a with
    | none => simp
    | some x => by_cases hi : inSubsetOpt (Tset a) (D x) <;> simp [hi]
  map_smul' c ψ := by
    ext ⟨a, D⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases h : coord? a with
    | none => simp
    | some x => by_cases hi : inSubsetOpt (Tset a) (D x) <;> simp [hi]

private theorem subsetOptProj_apply {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    {m : ℕ} (coord? : A → Option X) (Tset : A → Finset (BitVec m))
    (ψ : QState (A × DB X m)) (a : A) (D : DB X m) :
    subsetOptProj coord? Tset ψ (a, D) =
      match coord? a with
      | none => 0
      | some x => if inSubsetOpt (Tset a) (D x) then ψ (a, D) else 0 := rfl

private theorem norm_comm_decompAtDBOpt_subsetOptProj_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (coord? : A → Option X) (Tset : A → Finset (BitVec m))
    {p : ℝ} (hp_nn : 0 ≤ p) (hp : ∀ a : A, ((Tset a).card : ℝ) / (2 ^ m : ℝ) ≤ p)
    (ψ : QState (A × DB X m)) :
    ‖decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) -
      subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ)‖ ≤ Real.sqrt (2 * p) * ‖ψ‖ := by
  have hsq : ‖decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) -
      subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ)‖ ^ 2 ≤ 2 * p * ‖ψ‖ ^ 2 := by
    rw [QState.norm_sq_eq, QState.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    cases hc : coord? a with
    | none =>
      have h0 : ∑ D : DB X m, ‖(decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) -
          subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ)) (a, D)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun D _ => by
          change ‖decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) (a, D) -
            subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ) (a, D)‖ ^ 2 = 0
          rw [decompAtDBOpt_apply_none _ _ _ hc, subsetOptProj_apply, subsetOptProj_apply, hc,
            sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [h0]; exact mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    | some x =>
      rw [← Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl, Fintype.sum_prod_type,
        ← Fintype.sum_equiv (dbSplitEquiv m x).symm _ _ fun _ => rfl, Fintype.sum_prod_type,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun Dr _ => ?_
      set φ : QState (Option (BitVec m)) := WithLp.toLp 2 fun d => ψ (a, dbMerge x Dr d)
      have hfib : ∑ d : Option (BitVec m),
          ‖(decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) -
            subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2 =
          ‖stdDecompLocal m (subsetProj (Tset a) φ) - subsetProj (Tset a) (stdDecompLocal m φ)‖ ^ 2 := by
        rw [QState.norm_sq_eq]; refine Finset.sum_congr rfl fun d _ => congrArg (‖·‖ ^ 2) ?_
        change decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) (a, dbMerge x Dr d) -
          subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ) (a, dbMerge x Dr d) =
          stdDecompLocal m (subsetProj (Tset a) φ) d - subsetProj (Tset a) (stdDecompLocal m φ) d
        congr 1
        · rw [decompAtDBOpt_apply_some _ _ _ hc, stdDecompLocal_apply, dbMerge_self]
          refine Finset.sum_congr rfl fun d' _ => congrArg _ ?_
          rw [update_dbMerge, subsetOptProj_apply, hc]; dsimp only; rw [dbMerge_self]
          cases d' <;> rfl
        · rw [subsetOptProj_apply, hc]; dsimp only; rw [dbMerge_self]
          by_cases hd : inSubsetOpt (Tset a) d
          · rw [ite_eq_left hd, decompAtDBOpt_apply_some _ _ _ hc, dbMerge_self]
            have hsub_eq : subsetProj (Tset a) (stdDecompLocal m φ) d = stdDecompLocal m φ d := by
              cases d with
              | none => exact False.elim hd
              | some v => change (if v ∈ Tset a then _ else 0) = _
                          rw [ite_eq_left (show v ∈ Tset a from hd)]
            rw [hsub_eq, stdDecompLocal_apply]
            exact Finset.sum_congr rfl fun d' _ => congrArg _ (by rw [update_dbMerge])
          · rw [ite_eq_right hd]
            cases d with
            | none => rfl
            | some v => change 0 = if v ∈ Tset a then _ else 0
                        rw [ite_eq_right (show v ∉ Tset a from hd)]
      change (∑ d : Option (BitVec m), ‖(decompAtDBOpt m coord? (subsetOptProj coord? Tset ψ) -
        subsetOptProj coord? Tset (decompAtDBOpt m coord? ψ)) (a, dbMerge x Dr d)‖ ^ 2) ≤
        2 * p * ∑ d : Option (BitVec m), ‖ψ (a, dbMerge x Dr d)‖ ^ 2
      rw [hfib, ← QState.norm_sq_eq φ]
      exact norm_sq_comm_stdDecompLocal_subsetProj_le (Tset a) (hp a) φ
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hsq)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Growth bound for `‖dbHasBadProj Bad (progCompO m xStar rStar ψ)‖`: increases by at most
`2 * √(2 * δ) * ‖ψ‖` per `.H_FO` query (exact `0` at `xStar`). -/
private theorem norm_dbHasBadProj_progCompO_le {X Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] {m : ℕ} (xStar : X) (rStar : BitVec m)
    (Bad : X → BitVec m → Prop) [DecidableRel Bad] {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ : ∀ x : X, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ δ)
    (ψ : QState (X × BitVec m × Z × DB X m)) :
    let e : (X × BitVec m × Z × DB X m) ≃ (X × BitVec m × Z) × DB X m :=
      { toFun := fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2)
        invFun := fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
    ‖dbHasBadProj Bad (equivUnitary e (progCompO m xStar rStar ψ))‖ ≤
      ‖dbHasBadProj Bad (equivUnitary e ψ)‖ + 2 * Real.sqrt (2 * δ) * ‖ψ‖ := by
  intro e
  let coord? : (X × BitVec m × Z) → Option X := fun a => if a.1 = xStar then none else some a.1
  let D_op := decompAtDBOpt m coord?
  let X_op : QState ((X × BitVec m × Z) × DB X m) →ₗ[ℂ] QState ((X × BitVec m × Z) × DB X m) :=
    involUnitary fun p =>
      if p.1.1 = xStar then ((p.1.1, p.1.2.1 ^^^ rStar, p.1.2.2), p.2)
      else ((p.1.1, p.1.2.1 ^^^ (p.2 p.1.1).getD (0#m), p.1.2.2), p.2)
  have hX_u : IsUnitary X_op := involUnitary_isUnitary_ihq fun ⟨⟨x, y, z⟩, D⟩ => by
    by_cases hx : x = xStar <;> simp [hx, BitVec.xor_assoc]
  have hX_comm : ∀ φ, dbHasBadProj Bad (X_op φ) = X_op (dbHasBadProj Bad φ) := fun φ => by
    ext ⟨⟨x, y, z⟩, D⟩
    change dbHasBadProj Bad (X_op φ) ((x, y, z), D) = X_op (dbHasBadProj Bad φ) ((x, y, z), D)
    rw [dbHasBadProj_apply]
    change (if _ then φ _ else 0) = dbHasBadProj Bad φ _
    rw [dbHasBadProj_apply]
    by_cases hx : x = xStar <;> simp [hx]
  have hfac : equivUnitary e (progCompO m xStar rStar ψ) =
      D_op (X_op (D_op (equivUnitary e ψ))) := by
    ext ⟨⟨x, y, z⟩, D⟩
    change progCompO m xStar rStar ψ (x, y, z, D) =
      D_op (X_op (D_op (equivUnitary e ψ))) ((x, y, z), D)
    by_cases hx : x = xStar
    · subst hx
      have hnone : ∀ y', coord? (x, y', z) = none := fun _ => by simp [coord?]
      rw [progCompO_apply_self, decompAtDBOpt_apply_none _ _ _ (hnone y)]
      have hX_eq : X_op (D_op (equivUnitary e ψ)) ((x, y, z), D) =
          D_op (equivUnitary e ψ) ((x, y ^^^ rStar, z), D) := by simp [X_op]
      rw [hX_eq, decompAtDBOpt_apply_none _ _ _ (hnone (y ^^^ rStar))]; rfl
    · rw [progCompO_apply_ne m hx]
      have hhc : ∀ y', coord? (x, y', z) = some x := fun _ => by simp [coord?, hx]
      have hX_ne : ∀ φ y' D', X_op φ ((x, y', z), D') = φ ((x, y' ^^^ (D' x).getD (0#m), z), D') :=
        fun φ y' D' => by simp [X_op, hx]
      change compOLocal m (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2)) (y, D x) =
        D_op (X_op (D_op (equivUnitary e ψ))) ((x, y, z), D)
      rw [decompAtDBOpt_apply_some _ _ _ (hhc y)]
      change (decompLocalPair m (xorLocal m (decompLocalPair m
        (WithLp.toLp 2 fun p => ψ (x, p.1, z, Function.update D x p.2))))) (y, D x) = _
      rw [decompLocalPair_apply]
      refine Finset.sum_congr rfl fun d' _ => congrArg _ ?_
      rw [hX_ne, Function.update_self, decompAtDBOpt_apply_some _ _ _ (hhc (y ^^^ d'.getD (0#m)))]
      cases d' with
      | none =>
        simp only [xorLocal, LinearMap.coe_mk, AddHom.coe_mk, Option.getD_none, BitVec.xor_zero,
          decompLocalPair_apply, Function.update_self, Function.update_idem, equivUnitary_apply, e]
        rfl
      | some v =>
        simp only [xorLocal, LinearMap.coe_mk, AddHom.coe_mk, Option.getD_some,
          decompLocalPair_apply, Function.update_self, Function.update_idem, equivUnitary_apply, e]
        rfl
  -- Commute `dbHasBadProj Bad` past `D_op`, `X_op`, `D_op`.
  have hcomm_D : ∀ φ, ‖dbHasBadProj Bad (D_op φ) - D_op (dbHasBadProj Bad φ)‖ ≤
      Real.sqrt (2 * δ) * ‖φ‖ := fun φ => by
    rw [norm_sub_rev]; exact norm_comm_decompAtDBOpt_dbHasBadProj_le coord? Bad hδ_nn hδ φ
  have hstep1 : ∀ φ, ‖dbHasBadProj Bad (D_op φ)‖ ≤
      ‖dbHasBadProj Bad φ‖ + Real.sqrt (2 * δ) * ‖φ‖ := fun φ => by
    have := norm_sub_le (D_op (dbHasBadProj Bad φ))
      (D_op (dbHasBadProj Bad φ) - dbHasBadProj Bad (D_op φ))
    have htri : ‖dbHasBadProj Bad (D_op φ)‖ ≤
        ‖D_op (dbHasBadProj Bad φ)‖ + ‖dbHasBadProj Bad (D_op φ) - D_op (dbHasBadProj Bad φ)‖ := by
      rw [norm_sub_rev]; simpa [sub_sub_cancel] using this
    refine htri.trans ?_
    rw [IsUnitary.norm_eq (decompAtDBOpt_isUnitary m coord?)]
    exact add_le_add_right (hcomm_D φ) _ |> fun h => by linarith
  rw [hfac]
  calc ‖dbHasBadProj Bad (D_op (X_op (D_op (equivUnitary e ψ))))‖
      ≤ ‖dbHasBadProj Bad (X_op (D_op (equivUnitary e ψ)))‖ +
          Real.sqrt (2 * δ) * ‖X_op (D_op (equivUnitary e ψ))‖ := hstep1 _
    _ = ‖dbHasBadProj Bad (D_op (equivUnitary e ψ))‖ +
          Real.sqrt (2 * δ) * ‖equivUnitary e ψ‖ := by
          rw [hX_comm, IsUnitary.norm_eq hX_u, IsUnitary.norm_eq hX_u, IsUnitary.norm_eq (decompAtDBOpt_isUnitary m coord?)]
    _ ≤ (‖dbHasBadProj Bad (equivUnitary e ψ)‖ +
          Real.sqrt (2 * δ) * ‖equivUnitary e ψ‖) +
          Real.sqrt (2 * δ) * ‖equivUnitary e ψ‖ := by linarith [hstep1 (equivUnitary e ψ)]
    _ = ‖dbHasBadProj Bad (equivUnitary e ψ)‖ + 2 * Real.sqrt (2 * δ) * ‖ψ‖ := by
          rw [equivUnitary_norm_eq e ψ]; ring

/-- Fold a list of optional coordinate decompression operators into one unitary operator. -/
noncomputable def decompOptList {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : ℕ) : List (A → Option X) → QState (A × DB X m) →ₗ[ℂ] QState (A × DB X m)
  | [] => LinearMap.id
  | c :: cs => (decompAtDBOpt m c).comp (decompOptList m cs)

private theorem decompOptList_isUnitary {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : ℕ) : ∀ cs : List (A → Option X), IsUnitary (decompOptList m cs)
  | [] => IsUnitary.id
  | c :: cs => (decompAtDBOpt_isUnitary m c).comp (decompOptList_isUnitary m cs)

private theorem decompOptList_apply_self {A X : Type*} [Fintype A] [Fintype X] [DecidableEq X]
    (m : ℕ) (cs : List (A → Option X))
    (hcomm : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, ∀ φ,
      decompAtDBOpt m c₁ (decompAtDBOpt m c₂ φ) = decompAtDBOpt m c₂ (decompAtDBOpt m c₁ φ)) :
    ∀ ψ, decompOptList m cs (decompOptList m cs ψ) = ψ := by
  induction cs with
  | nil => intro ψ; rfl
  | cons c cs ih =>
    intro ψ
    have hpush : ∀ (ds : List (A → Option X)), (∀ d ∈ ds, ∀ φ,
          decompAtDBOpt m c (decompAtDBOpt m d φ) = decompAtDBOpt m d (decompAtDBOpt m c φ)) →
        ∀ φ, decompAtDBOpt m c (decompOptList m ds φ) = decompOptList m ds (decompAtDBOpt m c φ) := by
      intro ds; induction ds with
      | nil => intro _ _; rfl
      | cons d ds ihd =>
        intro hc φ; simp only [decompOptList, LinearMap.comp_apply]
        rw [hc d (List.mem_cons_self ..), ihd (fun d' hd' => hc d' (List.mem_cons_of_mem _ hd'))]
    simp only [decompOptList, LinearMap.comp_apply]
    rw [hpush cs (fun d hd => hcomm c (List.mem_cons_self ..) d (List.mem_cons_of_mem _ hd)),
      decompAtDBOpt_apply_self]
    exact ih (fun c₁ h₁ c₂ h₂ => hcomm c₁ (List.mem_cons_of_mem _ h₁) c₂ (List.mem_cons_of_mem _ h₂)) ψ

private theorem norm_dbHasBadProj_decompOptList_le {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] {m : ℕ} (Bad : X → BitVec m → Prop) [DecidableRel Bad]
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hδ : ∀ x : X, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ δ) :
    ∀ (cs : List (A → Option X)) (ψ : QState (A × DB X m)),
      ‖dbHasBadProj Bad (decompOptList m cs ψ)‖ ≤
        ‖dbHasBadProj Bad ψ‖ + (cs.length : ℝ) * Real.sqrt (2 * δ) * ‖ψ‖
  | [], ψ => by simp [decompOptList]
  | c :: cs, ψ => by
    simp only [decompOptList, LinearMap.comp_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : ‖dbHasBadProj Bad (decompAtDBOpt m c (decompOptList m cs ψ))‖ ≤
        ‖dbHasBadProj Bad (decompOptList m cs ψ)‖ +
          Real.sqrt (2 * δ) * ‖decompOptList m cs ψ‖ := by
      have htri := norm_sub_le (decompAtDBOpt m c (dbHasBadProj Bad (decompOptList m cs ψ)))
        (decompAtDBOpt m c (dbHasBadProj Bad (decompOptList m cs ψ)) -
          dbHasBadProj Bad (decompAtDBOpt m c (decompOptList m cs ψ)))
      have : ‖dbHasBadProj Bad (decompAtDBOpt m c (decompOptList m cs ψ))‖ ≤
          ‖decompAtDBOpt m c (dbHasBadProj Bad (decompOptList m cs ψ))‖ +
          ‖decompAtDBOpt m c (dbHasBadProj Bad (decompOptList m cs ψ)) -
            dbHasBadProj Bad (decompAtDBOpt m c (decompOptList m cs ψ))‖ := by
        simpa [sub_sub_cancel] using htri
      refine this.trans ?_
      have hnu := IsUnitary.norm_eq (decompAtDBOpt_isUnitary m c)
        (dbHasBadProj Bad (decompOptList m cs ψ))
      have hcm := norm_comm_decompAtDBOpt_dbHasBadProj_le c Bad hδ_nn hδ (decompOptList m cs ψ)
      rw [hnu]; linarith
    have h2 := norm_dbHasBadProj_decompOptList_le Bad hδ_nn hδ cs ψ
    rw [IsUnitary.norm_eq (decompOptList_isUnitary m cs)] at h1
    linarith

/-- Two `decompAtDBOpt` operators commute whenever their chosen coordinates are disjoint on every
state `a`. -/
private theorem decompAtDBOpt_comm_of_disjoint {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] (m : ℕ) (c₁ c₂ : A → Option X)
    (hdisj : ∀ a x₁ x₂, c₁ a = some x₁ → c₂ a = some x₂ → x₁ ≠ x₂)
    (ψ : QState (A × DB X m)) :
    decompAtDBOpt m c₁ (decompAtDBOpt m c₂ ψ) = decompAtDBOpt m c₂ (decompAtDBOpt m c₁ ψ) := by
  ext ⟨a, D⟩
  cases h1 : c₁ a with
  | none =>
    cases h2 : c₂ a with
    | none => simp [decompAtDBOpt_apply_none _ _ _ h1, decompAtDBOpt_apply_none _ _ _ h2]
    | some x₂ =>
      rw [decompAtDBOpt_apply_none _ _ _ h1, decompAtDBOpt_apply_some _ _ _ h2,
        decompAtDBOpt_apply_some _ _ _ h2]
      exact Finset.sum_congr rfl fun _ _ => congrArg _ (decompAtDBOpt_apply_none _ _ _ h1 _).symm
  | some x₁ =>
    cases h2 : c₂ a with
    | none =>
      rw [decompAtDBOpt_apply_some _ _ _ h1, decompAtDBOpt_apply_none _ _ _ h2,
        decompAtDBOpt_apply_some _ _ _ h1]
      exact Finset.sum_congr rfl fun _ _ => congrArg _ (decompAtDBOpt_apply_none _ _ _ h2 _)
    | some x₂ =>
      have hne : x₁ ≠ x₂ := hdisj a x₁ x₂ h1 h2
      rw [decompAtDBOpt_apply_some _ _ _ h1, decompAtDBOpt_apply_some _ _ _ h2]
      simp_rw [decompAtDBOpt_apply_some _ _ _ h2, decompAtDBOpt_apply_some _ _ _ h1,
        Function.update_of_ne hne.symm, Function.update_of_ne hne, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Function.update_comm hne]; ring

/-- Peel a list of fresh, pairwise-disjoint optional coordinates off `decompAllExceptFinset`. -/
private theorem decompAllExceptFinset_comp_decompOptList {A X : Type*} [Fintype A] [Fintype X]
    [DecidableEq X] (m : ℕ) (skip : A → Finset X) :
    ∀ (cs : List (A → Option X))
      (_hfresh : ∀ c ∈ cs, ∀ a x, c a = some x → x ∉ skip a)
      (_hdisj : cs.Pairwise fun c₁ c₂ => ∀ a x₁ x₂, c₁ a = some x₁ → c₂ a = some x₂ → x₁ ≠ x₂)
      (ψ : QState (A × DB X m)),
      decompAllExceptFinset m skip ψ =
        decompAllExceptFinset m
          (cs.foldr (fun c sk a => match c a with | none => sk a | some x => insert x (sk a)) skip)
          (decompOptList m cs ψ)
  | [], _, _, ψ => rfl
  | c :: cs, hfresh, hdisj, ψ => by
    have hmem := List.pairwise_cons.mp hdisj
    have ih := decompAllExceptFinset_comp_decompOptList m skip cs
      (fun c' hc' => hfresh c' (List.mem_cons_of_mem _ hc')) hmem.2 ψ
    rw [ih]
    let sk := cs.foldr (fun c' sk' a => match c' a with | none => sk' a | some x => insert x (sk' a)) skip
    have hnot : ∀ a x, c a = some x → x ∉ sk a := by
      have hfold : ∀ (ds : List (A → Option X)),
          (∀ d ∈ ds, ∀ a x₁ x₂, c a = some x₁ → d a = some x₂ → x₁ ≠ x₂) →
          ∀ a x, c a = some x → x ∉ skip a →
            x ∉ ds.foldr (fun d sk' a => match d a with | none => sk' a | some y => insert y (sk' a)) skip a := by
        intro ds; induction ds with
        | nil => intro _ _ _ _ h; exact h
        | cons d ds ihd =>
          intro hds a x hcx hxs
          have hd := ihd (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) a x hcx hxs
          dsimp only [List.foldr_cons]
          cases hda : d a with
          | none => exact hd
          | some y =>
            intro hm; rcases Finset.mem_insert.mp hm with rfl | h2
            · exact hds d (List.mem_cons_self ..) a x x hcx hda rfl
            · exact hd h2
      intro a x hcx
      exact hfold cs hmem.1 a x hcx (hfresh c (List.mem_cons_self ..) a x hcx)
    exact decompAllExceptFinset_comp_decompAtDBOpt m sk c hnot (decompOptList m cs ψ)

end LiftHelpers

/-! ### Generic two-oracle compressed-`H_FO` execution engine -/

section Mixed2Engine

variable [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]
  (cfg : HonestQromConfig T M m) (A : InteractiveXiphosQAdv T M m qD W)

/-- Single oracle step routing `.H_FO` to `foOp`, `.H_ss` to `hssOp`, and the remaining five
oracles to `H_rest`. -/
def mixedOracleStep2 (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (j : XiphosOracleId) : IOp (T := T) (m := m) (qD := qD) (W := W) :=
  if hj : j = .H_FO then
    let rU := liftAdvOp (m := m)
      (routeTargetMixed (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
        (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar)
    rU.comp (foOp.comp rU)
  else if j = .H_ss then hssOp
  else liftAdvOp (m := m) (liftRight2 (liftLeft (multiXorOracle j (H_rest ⟨j, hj⟩))))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem routeFo_isUnitary (xStar : T.Msg × T.PkHash) :
    IsUnitary (liftAdvOp (m := m)
      (routeTargetMixed (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
        (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar)) :=
  involUnitary_isUnitary_ihq fun ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem mixedOracleStep2_isUnitary (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp) (j : XiphosOracleId) :
    IsUnitary (mixedOracleStep2 (T := T) (m := m) (qD := qD) (W := W)
      xStar H_rest foOp hssOp j) := by
  unfold mixedOracleStep2
  split_ifs with hj hs
  · have hr := routeFo_isUnitary (T := T) (m := m) (qD := qD) (W := W) xStar
    exact hr.comp (hfo.comp hr)
  · exact hhss
  · exact involUnitary_isUnitary_ihq fun ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ => by
      simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]

/-- Block evolution operator for `mixedOracleStep2`. -/
def mixedBlockOpAux2 (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (r : Fin (qD + 1)) : (n : ℕ) → n ≤ ((A.toInteractiveQAlg pv).sched r).length →
    IOp (T := T) (m := m) (qD := qD) (W := W)
  | 0, _ => liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r ⟨0, Nat.zero_lt_succ _⟩))
  | n + 1, hn =>
    (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) r ⟨n + 1, Nat.lt_succ_of_le hn⟩))).comp
      ((mixedOracleStep2 xStar H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]).comp
        (mixedBlockOpAux2 pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn)))

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem mixedBlockOpAux2_isUnitary (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp) (r : Fin (qD + 1)) :
    ∀ (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length),
      IsUnitary (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn)
  | 0, _ => liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _))
  | n + 1, hn =>
    (liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _))).comp
      ((mixedOracleStep2_isUnitary xStar H_rest hfo hhss _).comp
        (mixedBlockOpAux2_isUnitary pv xStar H_rest hfo hhss r n (Nat.le_of_succ_le hn)))

/-- Round-by-round state recursion for `mixedOracleStep2`. -/
def mixedStateAtAux2 (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    (r : ℕ) → r ≤ qD → ISt (T := T) (m := m) (qD := qD) (W := W)
  | 0, _ => mixedBlockOpAux2 A pv xStar H_rest foOp hssOp ⟨0, Nat.zero_lt_succ qD⟩
      ((A.toInteractiveQAlg pv).sched ⟨0, Nat.zero_lt_succ qD⟩).length (le_refl _) init
  | r + 1, hr => mixedBlockOpAux2 A pv xStar H_rest foOp hssOp ⟨r + 1, Nat.lt_succ_of_le hr⟩
      ((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).length (le_refl _)
      (recOp ⟨r, hr⟩ (mixedStateAtAux2 pv xStar H_rest foOp hssOp recOp init r (Nat.le_of_succ_le hr)))

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Running `mixedStateAtAux2` with unitary `foOp`, `hssOp`, and `recOp` preserves state norm. -/
theorem mixedStateAtAux2_norm (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    {recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp) (hrec : ∀ r, IsUnitary (recOp r))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      ‖mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init r hr‖ = ‖init‖
  | 0, _ => IsUnitary.norm_eq (mixedBlockOpAux2_isUnitary A pv xStar H_rest hfo hhss _ _ _) _
  | r + 1, hr => by
    dsimp only [mixedStateAtAux2]
    rw [IsUnitary.norm_eq (mixedBlockOpAux2_isUnitary A pv xStar H_rest hfo hhss _ _ _),
      IsUnitary.norm_eq (hrec ⟨r, hr⟩),
      mixedStateAtAux2_norm pv xStar H_rest hfo hhss hrec init r (Nat.le_of_succ_le hr)]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Exact telescoping bound for `mixedStateAtAux2`**: swaps `hssOp` and `recOp` simultaneously
(keeping `foOp` fixed), bounding the final state distance by the sum of per-step operator
differences on the intermediate states of the first execution. -/
private theorem mixedStateAtAux2_diff_norm_le (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hss₁ hss₂ : IOp (T := T) (m := m) (qD := qD) (W := W)}
    {rec₁ rec₂ : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hh₂ : IsUnitary hss₂) (hr₂ : ∀ r, IsUnitary (rec₂ r))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    {εHss εRec : ℝ} (_hεH_nn : 0 ≤ εHss) (_hεR_nn : 0 ≤ εRec)
    (dhss : ∀ r (hr : r ≤ qD) (n : ℕ) (hn : n < ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).length),
      ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] = .H_ss →
      let ψprev := match r with
        | 0 => init
        | k + 1 => rec₁ ⟨k, Nat.lt_of_succ_le hr⟩
            (mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init k (Nat.le_of_succ_le hr))
      let φ := mixedBlockOpAux2 A pv xStar H_rest foOp hss₁ ⟨r, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_lt hn) ψprev
      ‖hss₁ φ - hss₂ φ‖ ≤ εHss)
    (drec : ∀ (r : Fin qD),
      let φ := mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r.val (Nat.le_of_lt r.isLt)
      ‖rec₁ r φ - rec₂ r φ‖ ≤ εRec) :
    ∀ (r : ℕ) (hr : r ≤ qD),
      ‖mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r hr -
        mixedStateAtAux2 A pv xStar H_rest foOp hss₂ rec₂ init r hr‖ ≤
        ((∑ k : Fin (r + 1), (((A.toInteractiveQAlg pv).sched ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)⟩).count .H_ss)) : ℕ) * εHss +
          (r : ℝ) * εRec := by
  have hblk : ∀ (r : ℕ) (hr : r ≤ qD) (ψ₁ ψ₂ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ (n : ℕ) (hn : n < ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).length),
        ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] = .H_ss →
        let φ := mixedBlockOpAux2 A pv xStar H_rest foOp hss₁ ⟨r, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_lt hn) ψ₁
        ‖hss₁ φ - hss₂ φ‖ ≤ εHss) →
      ∀ (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).length),
        ‖mixedBlockOpAux2 A pv xStar H_rest foOp hss₁ ⟨r, Nat.lt_succ_of_le hr⟩ n hn ψ₁ -
          mixedBlockOpAux2 A pv xStar H_rest foOp hss₂ ⟨r, Nat.lt_succ_of_le hr⟩ n hn ψ₂‖ ≤
          ‖ψ₁ - ψ₂‖ +
            ((((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).take n).count .H_ss : ℕ) * εHss := by
    intro r hr ψ₁ ψ₂ dh n; induction n with
    | zero =>
      intro _; simp only [mixedBlockOpAux2, List.take_zero, List.count_nil, Nat.cast_zero,
        zero_mul, add_zero, ← map_sub]
      rw [IsUnitary.norm_eq (liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _)))]
    | succ n ih =>
      intro hn
      simp only [mixedBlockOpAux2, LinearMap.comp_apply, ← map_sub]
      rw [IsUnitary.norm_eq (liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _)))]
      set φ₁ := mixedBlockOpAux2 A pv xStar H_rest foOp hss₁ ⟨r, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_succ_le hn) ψ₁
      set φ₂ := mixedBlockOpAux2 A pv xStar H_rest foOp hss₂ ⟨r, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_succ_le hn) ψ₂
      have htri : ‖mixedOracleStep2 xStar H_rest foOp hss₁ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁ -
          mixedOracleStep2 xStar H_rest foOp hss₂ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₂‖ ≤
          ‖mixedOracleStep2 xStar H_rest foOp hss₁ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁ -
            mixedOracleStep2 xStar H_rest foOp hss₂ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁‖ +
          ‖φ₁ - φ₂‖ := by
        set O₁ := mixedOracleStep2 xStar H_rest foOp hss₁ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n]
        set O₂ := mixedOracleStep2 xStar H_rest foOp hss₂ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n]
        have hstep : ‖O₂ φ₁ - O₂ φ₂‖ = ‖φ₁ - φ₂‖ := by
          rw [← map_sub, IsUnitary.norm_eq (mixedOracleStep2_isUnitary xStar H_rest hfo hh₂ _)]
        calc ‖O₁ φ₁ - O₂ φ₂‖ = ‖(O₁ φ₁ - O₂ φ₁) + (O₂ φ₁ - O₂ φ₂)‖ := by abel_nf
          _ ≤ ‖O₁ φ₁ - O₂ φ₁‖ + ‖O₂ φ₁ - O₂ φ₂‖ := norm_add_le _ _
          _ = ‖O₁ φ₁ - O₂ φ₁‖ + ‖φ₁ - φ₂‖ := by rw [hstep]
      have htake : ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).take (n + 1) =
          ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).take n ++
            [((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n]] :=
        List.take_succ_eq_append_getElem hn
      have hih := ih (Nat.le_of_succ_le hn)
      rw [htake, List.count_append, Nat.cast_add]
      by_cases hss : ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] = .H_ss
      · have hdiff : ‖mixedOracleStep2 xStar H_rest foOp hss₁ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁ -
            mixedOracleStep2 xStar H_rest foOp hss₂ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁‖ ≤ εHss := by
          rw [hss]; change ‖hss₁ φ₁ - hss₂ φ₁‖ ≤ εHss; exact dh n hn hss
        rw [hss] at htri hdiff
        rw [hss, List.count_singleton_self, Nat.cast_one]
        nlinarith [htri, hdiff, hih]
      · have hdiff : mixedOracleStep2 xStar H_rest foOp hss₁ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁ =
            mixedOracleStep2 xStar H_rest foOp hss₂ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] φ₁ := by
          cases he : ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n] with
          | H_ss => exact absurd he hss
          | _ => simp only [mixedOracleStep2, reduceCtorEq, ↓reduceDIte, ↓reduceIte]
        rw [hdiff, sub_self, norm_zero, zero_add] at htri
        have hc0 : ([((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩)[n]]).count .H_ss = 0 := by
          rw [List.count_singleton, ite_eq_right (by simpa [beq_iff_eq] using hss)]
        rw [hc0, Nat.cast_zero, add_zero]
        rw [hdiff]; linarith
  intro r; induction r with
  | zero =>
    intro hr
    have h := hblk 0 hr init init (fun n hn hs => dhss 0 hr n hn hs) _ (le_refl _)
    simp only [mixedStateAtAux2, List.take_length,
      Nat.cast_zero, zero_mul, add_zero] at h ⊢
    rw [sub_self, norm_zero, zero_add] at h
    exact h
  | succ r ih =>
    intro hr
    have hrec_le : ‖rec₁ ⟨r, hr⟩ (mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r (Nat.le_of_succ_le hr)) -
        rec₂ ⟨r, hr⟩ (mixedStateAtAux2 A pv xStar H_rest foOp hss₂ rec₂ init r (Nat.le_of_succ_le hr))‖ ≤
        εRec + ‖mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r (Nat.le_of_succ_le hr) -
          mixedStateAtAux2 A pv xStar H_rest foOp hss₂ rec₂ init r (Nat.le_of_succ_le hr)‖ := by
      set χ₁ := mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r (Nat.le_of_succ_le hr)
      set χ₂ := mixedStateAtAux2 A pv xStar H_rest foOp hss₂ rec₂ init r (Nat.le_of_succ_le hr)
      have h1 : ‖rec₁ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₁‖ ≤ εRec := drec ⟨r, hr⟩
      have h2 : ‖rec₂ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₂‖ = ‖χ₁ - χ₂‖ := by
        rw [← map_sub, IsUnitary.norm_eq (hr₂ ⟨r, hr⟩)]
      calc ‖rec₁ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₂‖
          = ‖(rec₁ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₁) + (rec₂ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₂)‖ := by abel_nf
        _ ≤ ‖rec₁ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₁‖ + ‖rec₂ ⟨r, hr⟩ χ₁ - rec₂ ⟨r, hr⟩ χ₂‖ := norm_add_le _ _
        _ ≤ εRec + ‖χ₁ - χ₂‖ := by linarith
    have h := hblk (r + 1) hr
      (rec₁ ⟨r, hr⟩ (mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r (Nat.le_of_succ_le hr)))
      (rec₂ ⟨r, hr⟩ (mixedStateAtAux2 A pv xStar H_rest foOp hss₂ rec₂ init r (Nat.le_of_succ_le hr)))
      (fun n hn hs => dhss (r + 1) hr n hn hs) _ (le_refl _)
    rw [List.take_length] at h
    have hprev := ih (Nat.le_of_succ_le hr)
    rw [Fin.sum_univ_castSucc]
    dsimp only [mixedStateAtAux2] at h ⊢
    have hcast : ((∑ x : Fin (r + 1), ((A.toInteractiveQAlg pv).sched ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.succ_le_succ (Nat.le_of_succ_le hr))⟩).count .H_ss +
        ((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ss : ℕ) : ℝ) =
        ((∑ x : Fin (r + 1), ((A.toInteractiveQAlg pv).sched ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.succ_le_succ (Nat.le_of_succ_le hr))⟩).count .H_ss : ℕ) : ℝ) +
        (((A.toInteractiveQAlg pv).sched ⟨r + 1, Nat.lt_succ_of_le hr⟩).count .H_ss : ℝ) := by
      push_cast; rfl
    rw [Nat.cast_add] at hcast ⊢
    dsimp only [Fin.val_castSucc, Fin.val_last] at hcast ⊢
    push_cast at hcast hprev h ⊢; linarith

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Exact factor-1 guarded-oracle bound on `MixedLiveBasis`:** if `rec₁` and `rec₂` record the
same query `q` and agree whenever `¬ Bad q`, and `rec₂` is unitary, then the difference in final
output probability is at most `‖hitProj Bad ψ₂‖ ^ 2`. -/
private theorem abs_measProb_mixed_sub_guarded_le_hitProb (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp)
    (hfo_rec : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P] ψ,
      foOp (WithLp.toLp 2 fun t => if P t.2.2.1.2 then ψ t else 0) =
        WithLp.toLp 2 fun t => if P t.2.2.1.2 then foOp ψ t else 0)
    (hhss_rec : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P] ψ,
      hssOp (WithLp.toLp 2 fun t => if P t.2.2.1.2 then ψ t else 0) =
        WithLp.toLp 2 fun t => if P t.2.2.1.2 then hssOp ψ t else 0)
    (Bad : DecapQuery T → Prop) [DecidablePred Bad]
    (resp₁ resp₂ : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    (hagree : ∀ q D, ¬ Bad q → resp₁ q D = resp₂ q D)
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hinit_empty : ∀ a b s rec D, rec ≠ (fun _ => none) → init (a, b, (s, rec), D) = 0)
    (hinit_norm : ‖init‖ = 1) :
    let recOp (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) (r : Fin qD) :
        IOp (T := T) (m := m) (qD := qD) (W := W) :=
      involUnitary fun ⟨a, b, (s, rec), D⟩ =>
        let q := (A.toInteractiveQAlg pv).queryExtract r s
        (a, b, (s, Function.update rec r (swapVal none (some (q, resp q D)) (rec r))), D)
    let ψ₁ := mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp₁) init qD (le_refl qD)
    let ψ₂ := mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp₂) init qD (le_refl qD)
    let M_out := liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj (A.toInteractiveQAlg pv)))
    let hitP : IOp (T := T) (m := m) (qD := qD) (W := W) :=
      { toFun := fun ψ => WithLp.toLp 2 fun t =>
          if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 then ψ t else 0
        map_add' := fun _ _ => by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun _ _ => by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    |measProb M_out ψ₁ - measProb M_out ψ₂| ≤ measProb hitP ψ₂ := by
  intro recOp ψ₁ ψ₂ M_out hitP
  let recPredOp (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
      [DecidablePred P] : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    { toFun := fun ψ => WithLp.toLp 2 fun t => if P t.2.2.1.2 then ψ t else 0
      map_add' := fun _ _ => by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  let recNoHit (k : ℕ) (rec : Fin qD → Option (DecapQuery T × U12Outcome T.Note)) : Prop :=
    ∀ r : Fin qD, r.val < k → ∀ p, rec r = some p → ¬ Bad p.1
  -- Any `ctrlFiberOp f` commutes with `recPredOp P`.
  have hcf_comm : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
      (f : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) →
        QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W)) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      recPredOp P (liftAdvOp (m := m) (liftRight2 (ctrlFiberOp f)) ψ) =
        liftAdvOp (m := m) (liftRight2 (ctrlFiberOp f)) (recPredOp P ψ) := fun P _ f ψ => by
    ext ⟨a, b, ⟨s, rc⟩, D⟩
    change (if P rc then (f rc (WithLp.toLp 2 fun t => ψ (a, b, (t, rc), D))) s else 0) =
      (f rc (WithLp.toLp 2 fun t => if P rc then ψ (a, b, (t, rc), D) else 0)) s
    by_cases h : P rc
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hz : (WithLp.toLp 2 fun _ : MultiReg (xiphosQDom T) (fun _ => m) W => (0 : ℂ)) = 0 := rfl
      rw [hz, map_zero]; rfl
  -- `mixedBlockOpAux2` commutes with `recPredOp P` for every predicate `P` on `rec`.
  have hblk_comm : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
      [DecidablePred P] (r : Fin (qD + 1)) (n : ℕ)
      (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length) ψ,
      recPredOp P (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn ψ) =
        mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn (recPredOp P ψ) := by
    intro P _ r n; induction n with
    | zero => intro _ ψ; exact hcf_comm P _ ψ
    | succ n ih =>
      intro hn ψ
      have hstep : ∀ φ, recPredOp P (mixedOracleStep2 xStar H_rest foOp hssOp
            ((A.toInteractiveQAlg pv).sched r)[n] φ) =
          mixedOracleStep2 xStar H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
            (recPredOp P φ) := fun φ => by
        unfold mixedOracleStep2
        split_ifs with hj hs
        · simp only [LinearMap.comp_apply]
          have hrt_comm : ∀ χ, recPredOp P (liftAdvOp (m := m) (routeTargetMixed
              (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
              (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar) χ) =
              liftAdvOp (m := m) (routeTargetMixed
                (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
                (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar)
                (recPredOp P χ) :=
            fun _ => by ext ⟨_, _, ⟨_, _⟩, _⟩; rfl
          rw [hrt_comm, show recPredOp P (foOp _) = foOp (recPredOp P _) from (hfo_rec P _).symm,
            ← hrt_comm]
        · exact (hhss_rec P φ).symm
        · ext ⟨a, b, ⟨s, rc⟩, D⟩
          change (if P rc then (multiXorOracle _ _ (WithLp.toLp 2 fun t => φ (a, b, (t, rc), D))) s else 0) =
            (multiXorOracle _ _ (WithLp.toLp 2 fun t => if P rc then φ (a, b, (t, rc), D) else 0)) s
          by_cases h : P rc
          · simp [h]
          · simp only [h, ↓reduceIte]
            have hz : (WithLp.toLp 2 fun _ : MultiReg (xiphosQDom T) (fun _ => m) W => (0 : ℂ)) = 0 := rfl
            rw [hz, map_zero]; rfl
      simp only [mixedBlockOpAux2, mixedCtrlBlockUnitary, LinearMap.comp_apply]
      rw [hcf_comm P, hstep, ih (Nat.le_of_succ_le hn)]
  -- By induction, every slot `r ≥ k` is `none` on the support of state `k`.
  have hsup : ∀ resp (k : ℕ) (hk : k ≤ qD) a b s rec D,
      (∃ r : Fin qD, k ≤ r.val ∧ rec r ≠ none) →
      mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp) init k hk (a, b, (s, rec), D) = 0 := by
    intro resp k; induction k with
    | zero =>
      intro hk a b s rec D hex
      have hcomm := congrArg (fun f : ISt => f (a, b, (s, rec), D))
        (hblk_comm (fun rc => ∃ r : Fin qD, 0 ≤ r.val ∧ rc r ≠ none)
          ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) init)
      have hzero : recPredOp (fun rc => ∃ r : Fin qD, 0 ≤ r.val ∧ rc r ≠ none) init = 0 := by
        ext ⟨_, _, ⟨_, rc⟩, _⟩
        simp only [recPredOp, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs with h
        · rcases h with ⟨r, _, hr⟩; exact hinit_empty _ _ _ _ _ (fun e => hr (by simp [e]))
        · rfl
      rw [hzero, map_zero] at hcomm
      have hite : (if ∃ r : Fin qD, 0 ≤ r.val ∧ rec r ≠ none then
          mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp) init 0 hk (a, b, (s, rec), D) else 0) = 0 := hcomm
      rwa [ite_eq_left hex] at hite
    | succ k ih =>
      intro hk a b s rec D hex
      have hklt : k < qD := Nat.lt_of_succ_le hk
      let P (rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note)) : Prop :=
        ∃ r : Fin qD, k + 1 ≤ r.val ∧ rc r ≠ none
      have hcomm := congrArg (fun f : ISt => f (a, b, (s, rec), D))
        (hblk_comm P ⟨k + 1, Nat.lt_succ_of_le hk⟩ _ (le_refl _)
          (recOp resp ⟨k, hklt⟩ (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp) init k (Nat.le_of_succ_le hk))))
      have hzero : recPredOp P (recOp resp ⟨k, hklt⟩
          (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp) init k (Nat.le_of_succ_le hk))) = 0 := by
        ext ⟨a', b', ⟨s', rc⟩, D'⟩
        change (if P rc then _ else 0) = 0
        split_ifs with hp
        · rcases hp with ⟨r, hrk, hrne⟩
          have hne : r ≠ ⟨k, hklt⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
          exact ih (Nat.le_of_succ_le hk) a' b' s' _ D'
            ⟨r, by omega, by simpa [Function.update_of_ne hne] using hrne⟩
        · rfl
      rw [hzero, map_zero] at hcomm
      change (if P rec then _ else 0) = 0 at hcomm
      rwa [ite_eq_left hex] at hcomm
  -- By induction, `recPredOp (recNoHit k)` gives identical states for `resp₁` and `resp₂`.
  have hagree_k : ∀ (k : ℕ) (hk : k ≤ qD),
      recPredOp (recNoHit k) (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp₁) init k hk) =
      recPredOp (recNoHit k) (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp₂) init k hk) := by
    intro k; induction k with
    | zero =>
      intro hk
      have htrue : recPredOp (recNoHit 0) = LinearMap.id := by
        ext ψ ⟨_, _, ⟨_, rc⟩, _⟩; change (if recNoHit 0 rc then _ else 0) = _
        simp [recNoHit]
      simp [htrue, mixedStateAtAux2]
    | succ k ih =>
      intro hk
      have hklt : k < qD := Nat.lt_of_succ_le hk
      dsimp only [mixedStateAtAux2]
      rw [hblk_comm (recNoHit (k + 1)), hblk_comm (recNoHit (k + 1))]
      congr 1; ext ⟨a, b, ⟨s, rc⟩, D⟩
      change (if recNoHit (k + 1) rc then _ else 0) = (if recNoHit (k + 1) rc then _ else 0)
      by_cases hnh : recNoHit (k + 1) rc
      · rw [ite_eq_left hnh, ite_eq_left hnh]
        set q := (A.toInteractiveQAlg pv).queryExtract ⟨k, hklt⟩ s
        have hnhk : recNoHit k (Function.update rc ⟨k, hklt⟩ none) := fun r hr p hp => by
          have hne : r ≠ ⟨k, hklt⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
          rw [Function.update_of_ne hne] at hp; exact hnh r (by omega) p hp
        change (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp₁) init k (Nat.le_of_succ_le hk))
            (a, b, (s, Function.update rc ⟨k, hklt⟩ (swapVal none (some (q, resp₁ q D)) (rc ⟨k, hklt⟩))), D) =
          (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (recOp resp₂) init k (Nat.le_of_succ_le hk))
            (a, b, (s, Function.update rc ⟨k, hklt⟩ (swapVal none (some (q, resp₂ q D)) (rc ⟨k, hklt⟩))), D)
        cases hrc : rc ⟨k, hklt⟩ with
        | none =>
          have h1 := hsup resp₁ k (Nat.le_of_succ_le hk) a b s
            (Function.update rc ⟨k, hklt⟩ (some (q, resp₁ q D))) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
          have h2 := hsup resp₂ k (Nat.le_of_succ_le hk) a b s
            (Function.update rc ⟨k, hklt⟩ (some (q, resp₂ q D))) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
          simp only [swapVal_left]; exact h1.trans h2.symm
        | some p =>
          by_cases h1 : p = (q, resp₁ q D)
          · have hnb : ¬ Bad q := by have := hnh ⟨k, hklt⟩ (Nat.lt_succ_self k) p hrc; rwa [h1] at this
            have h2 : p = (q, resp₂ q D) := h1.trans (by rw [hagree q D hnb])
            have hprev := congrArg (fun f : ISt => f (a, b, (s, Function.update rc ⟨k, hklt⟩ none), D))
              (ih (Nat.le_of_succ_le hk))
            simp only [recPredOp, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_left hnhk] at hprev
            rw [h1, swapVal_right, ← hagree q D hnb, swapVal_right]; exact hprev
          · have hne2 : p ≠ (q, resp₂ q D) := fun e => by
              have hnb : ¬ Bad q := by have := hnh ⟨k, hklt⟩ (Nat.lt_succ_self k) p hrc; rwa [e] at this
              exact h1 (e.trans (by rw [← hagree q D hnb]))
            have hsw1 : swapVal none (some (q, resp₁ q D)) (some p) = some p :=
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h1)
            have hsw2 : swapVal none (some (q, resp₂ q D)) (some p) = some p :=
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne2)
            rw [hsw1, hsw2]
            have hz1 := hsup resp₁ k (Nat.le_of_succ_le hk) a b s
              (Function.update rc ⟨k, hklt⟩ (some p)) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
            have hz2 := hsup resp₂ k (Nat.le_of_succ_le hk) a b s
              (Function.update rc ⟨k, hklt⟩ (some p)) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
            exact hz1.trans hz2.symm
      · rw [ite_eq_right hnh, ite_eq_right hnh]
  -- Conclude using orthogonal decomposition `I = recPredOp (recNoHit qD) + hitP`.
  have hrec_u : ∀ resp r, IsUnitary (recOp resp r) := fun resp r =>
    involUnitary_isUnitary_ihq fun ⟨_, _, ⟨_, _⟩, _⟩ => by
      simp [Function.update_self, Function.update_idem, swapVal_involutive]
  have hnorm1 : ‖ψ₁‖ = 1 :=
    (mixedStateAtAux2_norm A pv xStar H_rest hfo hhss (hrec_u resp₁) init qD (le_refl qD)).trans hinit_norm
  have hnorm2 : ‖ψ₂‖ = 1 :=
    (mixedStateAtAux2_norm A pv xStar H_rest hfo hhss (hrec_u resp₂) init qD (le_refl qD)).trans hinit_norm
  have horth : ∀ t : ImplBasis T m qD W, (∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1) ↔ ¬ recNoHit qD t.2.2.1.2 := by
    intro t; constructor
    · rintro ⟨r, p, hr, hb⟩ hn; exact hn r r.isLt p hr hb
    · intro hn; unfold recNoHit at hn; push Not at hn; rcases hn with ⟨r, _, p, hr, hb⟩
      exact ⟨r, p, hr, hb⟩
  have hsplit : ∀ ψ : ISt (T := T) (m := m) (qD := qD) (W := W), measProb M_out ψ =
      measProb M_out (recPredOp (recNoHit qD) ψ) + measProb M_out (hitP ψ) := fun ψ => by
    have hhit_eq : hitP ψ = recPredOp (fun r => ¬ recNoHit qD r) ψ := by
      ext t
      show (if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 then ψ t else 0) =
        (if ¬ recNoHit qD t.2.2.1.2 then ψ t else 0)
      by_cases h : recNoHit qD t.2.2.1.2
      · rw [ite_eq_right (fun hx => (horth t).mp hx h), ite_eq_right (not_not.mpr h)]
      · rw [ite_eq_left ((horth t).mpr h), ite_eq_left h]
    rw [hhit_eq, measProb, measProb, measProb, QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases t with ⟨a, b, ⟨s, rc⟩, D⟩
    have hc1 : M_out (recPredOp (recNoHit qD) ψ) (a, b, (s, rc), D) =
        if recNoHit qD rc then M_out ψ (a, b, (s, rc), D) else 0 :=
      (congrArg (fun f : ISt => f (a, b, (s, rc), D)) (hcf_comm (recNoHit qD) _ ψ)).symm
    have hc2 : M_out (recPredOp (fun r => ¬ recNoHit qD r) ψ) (a, b, (s, rc), D) =
        if ¬ recNoHit qD rc then M_out ψ (a, b, (s, rc), D) else 0 :=
      (congrArg (fun f : ISt => f (a, b, (s, rc), D)) (hcf_comm (fun r => ¬ recNoHit qD r) _ ψ)).symm
    rw [hc1, hc2]
    by_cases h : recNoHit qD rc
    · simp [h]
    · simp [h]
  have hpyth : ∀ ψ : ISt (T := T) (m := m) (qD := qD) (W := W),
      ‖ψ‖ ^ 2 = ‖recPredOp (recNoHit qD) ψ‖ ^ 2 + measProb hitP ψ := fun ψ => by
    rw [measProb, QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    change ‖ψ t‖ ^ 2 = ‖(if recNoHit qD t.2.2.1.2 then ψ t else 0)‖ ^ 2 +
      ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 then ψ t else 0)‖ ^ 2
    by_cases h : recNoHit qD t.2.2.1.2
    · rw [ite_eq_left h, ite_eq_right (fun hx => (horth t).mp hx h)]; simp
    · rw [ite_eq_right h, ite_eq_left ((horth t).mpr h)]; simp
  have hhit_eq : measProb hitP ψ₁ = measProb hitP ψ₂ := by
    have h1 := hpyth ψ₁; have h2 := hpyth ψ₂
    rw [hnorm1, one_pow] at h1; rw [hnorm2, one_pow] at h2
    rw [hagree_k qD (le_refl qD)] at h1; linarith
  have hM_proj : IsProj M_out :=
    liftAdvOp_isProj (m := m) (liftRight2_isProj (mixedPurifiedOutProj_isProj _))
  have hb1 : measProb M_out (hitP ψ₁) ≤ measProb hitP ψ₁ := by
    unfold measProb; exact pow_le_pow_left₀ (norm_nonneg _) (hM_proj.norm_le _) 2
  have hb2 : measProb M_out (hitP ψ₂) ≤ measProb hitP ψ₂ := by
    unfold measProb; exact pow_le_pow_left₀ (norm_nonneg _) (hM_proj.norm_le _) 2
  rw [hsplit ψ₁, hsplit ψ₂, hagree_k qD (le_refl qD)]
  rw [show (measProb M_out (recPredOp (recNoHit qD) ψ₂) + measProb M_out (hitP ψ₁)) -
      (measProb M_out (recPredOp (recNoHit qD) ψ₂) + measProb M_out (hitP ψ₂)) =
      measProb M_out (hitP ψ₁) - measProb M_out (hitP ψ₂) by ring]
  exact abs_sub_le_iff.mpr
    ⟨by linarith [measProb_nonneg M_out (hitP ψ₂), hhit_eq],
     by linarith [measProb_nonneg M_out (hitP ψ₁)]⟩

end Mixed2Engine

/-! ### Concrete Xiphos two-oracle compressed-`H_FO` simulation (`G1e → G1g_recorded`) -/

/-- Secret-free published-index lookup skipping `ctStar`. -/
def firstPublishedIdxNotCtStar (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (msg : T.Msg) (cth : T.CtHash) : Option (Fin M) :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.CtHash := T.decEqCtHash
  (List.finRange M).find? fun j =>
    let ctJ := pubCtAt cfg pubKeys hPk hFO j msg
    decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = cth)

/-- Secret-free implicit-`H_q` shared-secret table skipping `ctStar` (never reads `hQ ctStar`). -/
def hSsOfQNoDecryptSkip (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m)
    (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m) : LiveSsTbl T m :=
  fun p => match firstPublishedIdxNotCtStar cfg pubKeys ctStar hCt hPk hFO p.1 p.2 with
    | some j => hQ (pubCtAt cfg pubKeys hPk hFO j p.1)
    | none => hSs p

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] in
/-- `hSsOfQNoDecryptSkip` never depends on `hQ ctStar`. -/
private theorem hSsOfQNoDecryptSkip_congr_hQ_ctStar (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (hSs : LiveSsTbl T m) (hQ₁ hQ₂ : T.Ct → BitVec m)
    (h : ∀ ct, ct ≠ ctStar → hQ₁ ct = hQ₂ ct) :
    hSsOfQNoDecryptSkip cfg pubKeys ctStar hCt hPk hFO hSs hQ₁ =
      hSsOfQNoDecryptSkip cfg pubKeys ctStar hCt hPk hFO hSs hQ₂ := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  funext p; dsimp only [hSsOfQNoDecryptSkip]
  cases hf : firstPublishedIdxNotCtStar cfg pubKeys ctStar hCt hPk hFO p.1 p.2 with
  | none => rfl
  | some j =>
    unfold firstPublishedIdxNotCtStar at hf
    have hspec : pubCtAt cfg pubKeys hPk hFO j p.1 ≠ ctStar ∧
        cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg pubKeys hPk hFO j p.1)) = p.2 :=
      of_decide_eq_true (List.find?_some (p := fun j =>
        let ctJ := pubCtAt cfg pubKeys hPk hFO j p.1
        decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) hf)
    exact h _ hspec.1

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] in
/-- Agreement of `hSsOfQ` and `hSsOfQNoDecryptSkip` when `pkeDecrypt s ct* = m*`, `(msg, cth)` is
not the challenge key, and no published `H_FO` entry at `msg` fails decryption. -/
private theorem hSsOfQ_eq_noDecryptSkip_of_good (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hFO : LiveFoTbl T m) (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    {msg : T.Msg} {cth : T.CtHash}
    (hne : (msg, cth) ≠ smp.challengeSsKey cfg hCt)
    (hgood : ∀ j : Fin M,
      cfg.alg.pkeDecrypt smp.secretVec
        (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg) = msg) :
    hSsOfQ cfg smp hCt hPk hFO hSs hQ (msg, cth) =
      hSsOfQNoDecryptSkip cfg (fun i => (smp.pubKeys cfg i).2) (smp.challengeCt cfg)
        hCt hPk hFO hSs hQ (msg, cth) := by
  let _ : DecidableEq T.Ct := T.decEqCt
  let _ : DecidableEq T.CtHash := T.decEqCtHash
  have hpred : ∀ j : Fin M,
      (decide (cfg.alg.pkeDecrypt smp.secretVec
          (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg) = msg ∧
        cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg)) = cth)) =
      (decide (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg ≠ smp.challengeCt cfg ∧
        cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk hFO j msg)) = cth)) := by
    intro j; refine decide_eq_decide.mpr ⟨fun ⟨hdec, hcth⟩ => ⟨fun he => ?_, hcth⟩, fun ⟨_, hcth⟩ => ⟨hgood j, hcth⟩⟩
    have hm : msg = smp.mStar := by rw [← hdec, he, hcorr]
    have hch : cth = cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg)) := by rw [← hcth, he]
    exact hne (Prod.ext hm hch)
  have hidx : firstGoodPublishedIdx cfg smp hCt hPk hFO msg cth =
      firstPublishedIdxNotCtStar cfg (fun i => (smp.pubKeys cfg i).2) (smp.challengeCt cfg)
        hCt hPk hFO msg cth := by
    unfold firstGoodPublishedIdx firstPublishedIdxNotCtStar
    exact congrArg (fun p => (List.finRange M).find? p) (funext hpred)
  dsimp only [hSsOfQNoDecryptSkip]
  cases hf : firstGoodPublishedIdx cfg smp hCt hPk hFO msg cth with
  | none => rw [hSsOfQ_of_none _ _ _ _ _ _ _ hf, ← hidx, hf]
  | some j => rw [hSsOfQ_of_some _ _ _ _ _ _ _ hf, ← hidx, hf]

/-- Variant of `decapU12CtStarValidOracle` that rejects any non-challenge query whose `(msg, pkh_j)`
hits `xStar` (eliminating the last `hFO xStar` dependency before compressing `H_FO`). -/
def decapU12CtStarValidNoXStarOracle (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (hQ : T.Ct → BitVec m)
    (hPk : T.Pk → BitVec m) (hFO : LiveFoTbl T m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  if q.ctX = qStar.ctX then
    decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) hKdf q
  else
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let ssX := cfg.codec.toSharedSecretEquiv (hQ q.ctX)
    let kEnc := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => .botStage1
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => .botStage1
      | some j =>
        let pkD := (smp.pubKeys cfg j).2
        let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkD))
        if foKey = smp.challengeFoKey cfg hPk then .botStage1
        else if q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv (hFO foKey)) pkD msg then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1

/-- Implicit-`H_q` Game 1e' (never reads `hFO xStar` in `O_dec`). -/
noncomputable def probImplG1eNoXStar (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestFullAvg cfg fun smp hCt hPk hFO =>
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
            hQ hPk hFO (smp.programHKdf cfg))) /
        (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0

/-- **Hop G1e → G1e':** dropping non-challenge queries hitting `xStar` costs at most
`qD * εSpread`. -/
theorem impl_game1e_to_noXStar_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) {εSpread : ℝ}
    (hspread : PublishedKeySpreadBound cfg εSpread) :
    |probImplG1e cfg A b - probImplG1eNoXStar cfg A b| ≤ (qD : ℝ) * εSpread := by
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Nonempty T.Seed := T.nonemptySeed
  let _ : Fintype T.Msg := T.fintypeMsg; let _ : Nonempty T.Msg := T.nonemptyMsg
  let _ : Fintype T.FoRand := T.fintypeFoRand; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.PkHash := T.fintypePkHash
  let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : DecidableEq T.Ct := T.decEqCt; let _ : DecidableEq T.Msg := T.decEqMsg
  let _ : DecidableEq T.PkHash := T.decEqPkHash; let _ : DecidableEq T.Div := T.decEqDiv
  let _ : DecidableEq T.Epk := T.decEqEpk
  have hεnn : 0 ≤ εSpread := hspread.1
  have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
  have hspread_bv : ∀ (s : T.SecretVec) (rho : T.Seed) (j : Fin M) (msg : T.Msg) (ct : T.Ct),
      ((Finset.univ.filter fun rB : BitVec m =>
          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (cfg.alg.derivePk s rho) msg = ct).card : ℝ) /
        (2 ^ m : ℝ) ≤ εSpread := fun s rho j msg ct => by
    have hc : (Finset.univ.filter fun rB : BitVec m =>
        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (cfg.alg.derivePk s rho) msg = ct).card =
        (Finset.univ.filter fun r : T.FoRand =>
          cfg.alg.pkeEncrypt r (cfg.alg.derivePk s rho) msg = ct).card :=
      Finset.card_bij (fun rB _ => cfg.codec.toFoRandEquiv rB)
        (fun rB hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
        (fun r hr => ⟨cfg.codec.toFoRandEquiv.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
    rw [hc, show (2 ^ m : ℝ) = (Fintype.card T.FoRand : ℝ) by rw [hcard_fo]; norm_cast]
    exact hspread.2 s rho j msg ct
  let F1 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
            hQ hPk hFO (smp.programHKdf cfg))) / (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  let F2 (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hFO : LiveFoTbl T m) : ℝ :=
    if pkHashNoColl cfg smp hPk then
      (∑ hQ : T.Ct → BitVec m,
        interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
          (implG1cTables cfg smp hCt hPk hFO hQ)
          (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
            hQ hPk hFO (smp.programHKdf cfg))) / (Fintype.card (T.Ct → BitVec m) : ℝ)
    else 0
  have hF1 : ∀ smp hCt hPk hFO, 0 ≤ F1 smp hCt hPk hFO ∧ F1 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F1]; split_ifs; exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ smp hCt hPk hFO, 0 ≤ F2 smp hCt hPk hFO ∧ F2 smp hCt hPk hFO ≤ 1 :=
    fun _ _ _ _ => by dsimp only [F2]; split_ifs; exact avg_mem_Icc_ihq _ fun _ => ⟨interactiveProb_nonneg _ _ _, interactiveProb_le_one _ _ _⟩; exact ⟨le_rfl, zero_le_one⟩
  have hsumm : ∀ G : HonestSample T m → ℝ, (∀ smp, 0 ≤ G smp ∧ G smp ≤ 1) →
      Summable fun smp => (honestSampleDist cfg smp).toReal * G smp := fun G hG =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hG smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr fun smp => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG smp).1]
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    have h := ENNReal.tsum_toReal_eq fun smp =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (honestSampleDist cfg) smp)
    rw [← h, (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  refine abs_pmf_tsum_sub_le_ihq (honestSampleDist cfg) _ _ ((qD : ℝ) * εSpread)
    (fun smp => avgCtPkFo_mem_Icc_ihq _ fun hCt hPk hFO => hF1 smp hCt hPk hFO)
    (fun smp => avgCtPkFo_mem_Icc_ihq _ fun hCt hPk hFO => hF2 smp hCt hPk hFO)
    fun smp => ?_
  unfold avgCtPkFo
  have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
  have hFOpos : (0 : ℝ) < Fintype.card (LiveFoTbl T m) := Nat.cast_pos.mpr Fintype.card_pos
  have hbv : (Fintype.card (BitVec m) : ℝ) = (2 ^ m : ℝ) := by rw [card_bitVec]; norm_cast
  calc |((∑ hCt, ∑ hPk, ∑ hFO, F1 smp hCt hPk hFO) /
            ((Fintype.card (T.Ct → BitVec m) : ℝ) * Fintype.card (T.Pk → BitVec m) * Fintype.card (LiveFoTbl T m))) -
          ((∑ hCt, ∑ hPk, ∑ hFO, F2 smp hCt hPk hFO) /
            ((Fintype.card (T.Ct → BitVec m) : ℝ) * Fintype.card (T.Pk → BitVec m) * Fintype.card (LiveFoTbl T m)))|
      = |(∑ hCt, ∑ hPk, (∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) /
            (Fintype.card (LiveFoTbl T m) : ℝ)) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * Fintype.card (T.Pk → BitVec m))| := by
          simp_rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_div, div_div]
          congr 2; ring
    _ ≤ (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          |(∑ hFO, (F1 smp hCt hPk hFO - F2 smp hCt hPk hFO)) / (Fintype.card (LiveFoTbl T m) : ℝ)|) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * Fintype.card (T.Pk → BitVec m)) := by
          rw [abs_div, abs_of_pos (mul_pos hCtpos hPkpos)]
          exact div_le_div_of_nonneg_right
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
            (mul_pos hCtpos hPkpos).le
    _ ≤ (∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m, (qD : ℝ) * εSpread) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * Fintype.card (T.Pk → BitVec m)) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ => ?_)
          (mul_pos hCtpos hPkpos).le
        by_cases hnc : pkHashNoColl cfg smp hPk
        · have hsub_fo : ∀ hFO, F1 smp hCt hPk hFO - F2 smp hCt hPk hFO =
              (∑ hQ, (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)))) /
                (Fintype.card (T.Ct → BitVec m) : ℝ) := fun _ => by
            simp only [F1, F2, hnc, ↓reduceIte, ← sub_div, ← Finset.sum_sub_distrib]
          simp_rw [hsub_fo, ← Finset.sum_div]; rw [div_right_comm, Finset.sum_comm]
          rw [show (∑ hQ : T.Ct → BitVec m, ∑ hFO : LiveFoTbl T m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)))) /
                (Fintype.card (LiveFoTbl T m) : ℝ) / (Fintype.card (T.Ct → BitVec m) : ℝ) =
              (∑ hQ : T.Ct → BitVec m, (∑ hFO : LiveFoTbl T m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)))) /
                (Fintype.card (LiveFoTbl T m) : ℝ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) by
            rw [Finset.sum_div]]
          refine abs_avg_le_of_forall_abs_le _ ((qD : ℝ) * εSpread) fun hQ => ?_
          let xStar := smp.challengeFoKey cfg hPk
          let e := tableSplitAt xStar (0#m)
          have havg_split :
              (∑ hFO : LiveFoTbl T m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)))) /
                (Fintype.card (LiveFoTbl T m) : ℝ) =
              (∑ hB : {H : LiveFoTbl T m // H xStar = 0#m},
                (∑ u : BitVec m,
                  (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hB.1 hQ)
                      (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                        hQ hPk (programAt xStar u hB.1) (smp.programHKdf cfg)) -
                    interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hB.1 hQ)
                      (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                        hQ hPk hB.1 (smp.programHKdf cfg)))) / (2 ^ m : ℝ)) /
                (Fintype.card {H : LiveFoTbl T m // H xStar = 0#m} : ℝ) := by
            have hsum_eq : (∑ hFO : LiveFoTbl T m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)) -
                  interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hFO hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hFO (smp.programHKdf cfg)))) =
              ∑ p : {H : LiveFoTbl T m // H xStar = 0#m} × BitVec m,
                (interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                  (implG1cTables cfg smp hCt hPk p.1.1 hQ)
                  (fun _ => decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                    hQ hPk (programAt xStar p.2 p.1.1) (smp.programHKdf cfg)) -
                interactiveProb (A.toInteractiveQAlg (honestView cfg smp b))
                  (implG1cTables cfg smp hCt hPk p.1.1 hQ)
                  (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                    hQ hPk p.1.1 (smp.programHKdf cfg))) :=
              Fintype.sum_equiv e _ _ fun hFO => by
                have htbl : implG1cTables cfg smp hCt hPk hFO hQ =
                    implG1cTables cfg smp hCt hPk (programAt xStar (0#m) hFO) hQ := by
                  funext i; cases i <;> simp [implG1cTables, HonestSample.programHFO]
                  · exact congrArg (programAt _ _) (congrArg (fun f => hSsOfQ cfg smp hCt hPk f smp.hSs hQ)
                      (by funext x; by_cases hx : x = xStar
                          · rw [hx, programAt_self, programAt_self]
                          · rw [programAt_ne hx, programAt_ne hx, programAt_ne hx]))
                  · funext x; by_cases hx : x = xStar
                    · rw [hx, programAt_self, programAt_self]
                    · rw [programAt_ne hx, programAt_ne hx, programAt_ne hx]
                have hnox : decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                    hQ hPk hFO (smp.programHKdf cfg) =
                    decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                    hQ hPk (programAt xStar (0#m) hFO) (smp.programHKdf cfg) := by
                  funext q; dsimp only [decapU12CtStarValidNoXStarOracle]
                  split_ifs; · rfl
                  cases cfg.alg.aeadDecrypt _ q.aeadCt with
                  | none => rfl
                  | some pt =>
                    dsimp only
                    cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                    | none => rfl
                    | some j =>
                      dsimp only
                      by_cases hk : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                          cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
                      · rw [ite_eq_left hk, ite_eq_left hk]
                      · rw [ite_eq_right hk, ite_eq_right hk, programAt_ne hk]
                have hesymm : programAt xStar (hFO xStar) (programAt xStar 0#m hFO) = hFO := by
                  funext x; by_cases hx : x = xStar <;> simp [hx]
                dsimp only [e, tableSplitAt, Equiv.coe_fn_mk]
                rw [htbl, hnox, hesymm]
            rw [hsum_eq, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, hbv]
            simp_rw [← Finset.sum_div, div_div, mul_comm]
          have : Nonempty {H : LiveFoTbl T m // H xStar = 0#m} := ⟨⟨fun _ => 0#m, rfl⟩⟩
          rw [havg_split]
          refine abs_avg_le_of_forall_abs_le _ ((qD : ℝ) * εSpread) fun hB => ?_
          have h2pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
          have hagree_u : ∀ (u : BitVec m) (q : DecapQuery T),
              ¬ (q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                (smp.challengePk cfg) smp.mStar) →
              decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                hQ hPk (programAt xStar u hB.1) (smp.programHKdf cfg) q =
              decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                hQ hPk hB.1 (smp.programHKdf cfg) q := fun u q hnb => by
            dsimp only [decapU12CtStarValidOracle, decapU12CtStarValidNoXStarOracle]
            by_cases hct : q.ctX = (smp.challengeQuery cfg b).ctX
            · rw [ite_eq_left hct, ite_eq_left hct]
            · rw [ite_eq_right hct, ite_eq_right hct]
              dsimp only [decapU12ValidHqOracle]
              have hqs : q ≠ smp.challengeQuery cfg b := fun he => hct (by rw [he])
              rw [ite_eq_right hqs]
              have hct_eq : (smp.challengeQuery cfg b).ctX = smp.challengeCt cfg := rfl
              rw [hct_eq]
              have hct' : q.ctX ≠ smp.challengeCt cfg := by rwa [← hct_eq]
              rw [programAt_ne hct']
              cases cfg.alg.aeadDecrypt
                  (cfg.codec.toAeadKeyEquiv (smp.programHKdf cfg
                    (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
                      cfg.codec.toSharedSecretEquiv (hQ q.ctX)))) q.aeadCt with
              | none => rfl
              | some pt =>
                dsimp only
                cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
                | none => rfl
                | some j =>
                  dsimp only
                  by_cases hkey : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                      cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
                  · have hm : cfg.alg.pkeDecrypt smp.secretVec q.ctX = smp.mStar :=
                      congrArg Prod.fst hkey
                    have hjeq : j = cfg.challengeIdx := hnc (congrArg Prod.snd hkey)
                    subst hjeq
                    have hnb' : ¬ q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                        (smp.pubKeys cfg cfg.challengeIdx).2 smp.mStar := hnb
                    rw [ite_eq_left hkey, show (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                        cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2)) = xStar
                        from hkey, programAt_self, hm, ite_eq_right hnb']
                  · rw [ite_eq_right hkey, programAt_ne hkey]
          rw [abs_div, abs_of_pos h2pos]
          calc _ ≤ (∑ u : BitVec m,
                  transcriptHitProb (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hB.1 hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hB.1 (smp.programHKdf cfg))
                    (fun q => q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                      (smp.challengePk cfg) smp.mStar)) / (2 ^ m : ℝ) :=
                div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun u _ =>
                    interactiveProb_sub_guarded_le_transcriptHitProb
                      (A.toInteractiveQAlg (honestView cfg smp b))
                      (implG1cTables cfg smp hCt hPk hB.1 hQ)
                      (decapU12CtStarValidOracle cfg smp (smp.challengeQuery cfg b)
                        hQ hPk (programAt xStar u hB.1) (smp.programHKdf cfg))
                      (decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                        hQ hPk hB.1 (smp.programHKdf cfg))
                      (fun q => q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                        (smp.challengePk cfg) smp.mStar)
                      (hagree_u u))) h2pos.le
            _ = (∑ qs : Fin qD → DecapQuery T,
                  ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hB.1 hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hB.1 (smp.programHKdf cfg)) qD (le_refl qD) qs‖ ^ 2 *
                  ((∑ u : BitVec m, if ∃ r : Fin qD, (qs r).ctX =
                      cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u) (smp.challengePk cfg) smp.mStar
                    then (1 : ℝ) else 0) / (2 ^ m : ℝ))) := by
                unfold transcriptHitProb; rw [Finset.sum_comm, Finset.sum_div]
                refine Finset.sum_congr rfl fun qs _ => ?_
                rw [← mul_div_assoc, Finset.mul_sum]
                refine congrArg (· / _) (Finset.sum_congr rfl fun u _ => by dsimp only; split_ifs <;> ring)
            _ ≤ (∑ qs : Fin qD → DecapQuery T,
                  ‖branchStateAux (A.toInteractiveQAlg (honestView cfg smp b))
                    (implG1cTables cfg smp hCt hPk hB.1 hQ)
                    (fun _ => decapU12CtStarValidNoXStarOracle cfg smp (smp.challengeQuery cfg b)
                      hQ hPk hB.1 (smp.programHKdf cfg)) qD (le_refl qD) qs‖ ^ 2 *
                  ((qD : ℝ) * εSpread)) :=
                Finset.sum_le_sum fun qs _ => mul_le_mul_of_nonneg_left (by
                  have hun : ∑ u : BitVec m, (if ∃ r : Fin qD, (qs r).ctX =
                        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u) (smp.challengePk cfg) smp.mStar
                      then (1 : ℝ) else 0) ≤
                      ∑ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                          (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ) := by
                    have : ∀ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                            (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ) =
                        ∑ u : BitVec m, if cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                            (smp.challengePk cfg) smp.mStar = (qs r).ctX then (1 : ℝ) else 0 :=
                      fun _ => by simp
                    simp_rw [this]; rw [Finset.sum_comm]
                    refine Finset.sum_le_sum fun u _ => ?_
                    by_cases hex : ∃ r : Fin qD, (qs r).ctX =
                        cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u) (smp.challengePk cfg) smp.mStar
                    · rcases hex with ⟨r₀, hr₀⟩
                      rw [ite_eq_left ⟨r₀, hr₀⟩]
                      have hle := Finset.single_le_sum
                        (f := fun r : Fin qD => if cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                            (smp.challengePk cfg) smp.mStar = (qs r).ctX then (1 : ℝ) else 0)
                        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ r₀)
                      simpa only [hr₀.symm, ↓reduceIte] using hle
                    · rw [ite_eq_right hex]
                      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                  calc _ ≤ (∑ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                            (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ)) / (2 ^ m : ℝ) :=
                        div_le_div_of_nonneg_right hun (by positivity)
                    _ = ∑ r : Fin qD, ((Finset.univ.filter fun u : BitVec m =>
                          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv u)
                            (smp.challengePk cfg) smp.mStar = (qs r).ctX).card : ℝ) / (2 ^ m : ℝ) :=
                        Finset.sum_div _ _ _
                    _ ≤ ∑ _r : Fin qD, εSpread :=
                        Finset.sum_le_sum fun r _ =>
                          hspread_bv smp.secretVec (smp.rhoOf (cfg.diversifiers cfg.challengeIdx))
                            cfg.challengeIdx smp.mStar (qs r).ctX
                    _ = (qD : ℝ) * εSpread := by simp [Finset.sum_const, nsmul_eq_mul]) (sq_nonneg _)
            _ = (qD : ℝ) * εSpread := by
                rw [← Finset.sum_mul, sum_norm_sq_branchStateAux, one_mul]
        · simp only [F1, F2, hnc, ↓reduceIte, sub_self, Finset.sum_const_zero, zero_div, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) hεnn
    _ = (qD : ℝ) * εSpread := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hCtpos.ne', hPkpos.ne']

/-! ### Concrete compressed-`H_FO` `.H_ss` and decap operators -/

section ConcreteMixed

variable [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]

/-- Database view with optional override `xStar? ↦ rStar` and default `0#m` elsewhere. -/
def tableOfOpt (xStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m)
    (D : DB (T.Msg × T.PkHash) m) : LiveFoTbl T m :=
  fun x => if some x = xStar? then rStar else (D x).getD (0#m)

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed]
  [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem tableOfOpt_some (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (D : DB (T.Msg × T.PkHash) m) :
    tableOfOpt (some xStar) rStar D = progTableOfDB xStar rStar D := by
  funext x; simp [tableOfOpt, progTableOfDB]

/-- Coordinate map selecting the `j`-th published `H_FO` input for the current `.H_ss` query,
returning `none` when it matches `skipStar?`. -/
def pubCoordFn (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) (j : Fin M)
    (a : ImplPref T m qD W) : Option (T.Msg × T.PkHash) :=
  let x := ((a.2.2.1.1 .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (pubKeys j)))
  if some x = skipStar? then none else some x

/-- List of the `M` published-key `H_FO` coordinate maps for `.H_ss`. -/
def pubCoordList (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) :
    List (ImplPref T m qD W → Option (T.Msg × T.PkHash)) :=
  (List.finRange M).map (pubCoordFn cfg pubKeys hPk skipStar?)

/-- Unitary decompression across all `M` published-key `H_FO` coordinates (skipping `skipStar?`). -/
noncomputable def decompPubOp (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  liftImplOp (decompOptList m (pubCoordList cfg pubKeys hPk skipStar?))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem decompPubOp_isUnitary (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) :
    IsUnitary (decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk skipStar?) :=
  liftImplOp_isUnitary (decompOptList_isUnitary m _)

/-- Standard `.H_ss` XOR involution reading `D_FO` via `tableOfOpt skipStar? rStar`. -/
def stdHssXorOp (ssFn : LiveFoTbl T m → LiveSsTbl T m)
    (skipStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  involUnitary fun ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ =>
    let p := (reg .H_ss).1
    let y := (reg .H_ss).2
    (a, b, ((Function.update reg .H_ss (p, y ^^^ ssFn (tableOfOpt skipStar? rStar D) p), w), rc), D)

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem stdHssXorOp_isUnitary (ssFn : LiveFoTbl T m → LiveSsTbl T m)
    (skipStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m) :
    IsUnitary (stdHssXorOp (T := T) (qD := qD) (W := W) ssFn skipStar? rStar) :=
  involUnitary_isUnitary_ihq fun ⟨_, _, ⟨⟨_, _⟩, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]

/-- Compressed-`H_FO` `.H_ss` oracle step: decompress the `M` published coords, apply `stdHssXorOp`,
and recompress. -/
noncomputable def implCompHssStep (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m)
    (ssFn : LiveFoTbl T m → LiveSsTbl T m) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  (decompPubOp cfg pubKeys hPk skipStar?).comp
    ((stdHssXorOp ssFn skipStar? rStar).comp (decompPubOp cfg pubKeys hPk skipStar?))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem implCompHssStep_isUnitary (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m)
    (ssFn : LiveFoTbl T m → LiveSsTbl T m) :
    IsUnitary (implCompHssStep (T := T) (qD := qD) (W := W) cfg pubKeys hPk skipStar? rStar ssFn) :=
  (decompPubOp_isUnitary cfg pubKeys hPk skipStar?).comp
    ((stdHssXorOp_isUnitary ssFn skipStar? rStar).comp
      (decompPubOp_isUnitary cfg pubKeys hPk skipStar?))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem implCompHssStep_rec_comm (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m)
    (ssFn : LiveFoTbl T m → LiveSsTbl T m)
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    let rp : IOp (T := T) (m := m) (qD := qD) (W := W) :=
      { toFun := fun φ => WithLp.toLp 2 fun t => if P t.2.2.1.2 then φ t else 0
        map_add' := fun _ _ => by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun _ _ => by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    implCompHssStep cfg pubKeys hPk skipStar? rStar ssFn (rp ψ) =
      rp (implCompHssStep cfg pubKeys hPk skipStar? rStar ssFn ψ) := by
  intro rp
  have hdp_comm : ∀ (cs : List (ImplPref T m qD W → Option (T.Msg × T.PkHash)))
      (hc : ∀ c ∈ cs, ∀ a b s rc, c (a, b, (s, rc)) = c (a, b, (s, fun _ => none)))
      (φ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      liftImplOp (decompOptList m cs) (rp φ) = rp (liftImplOp (decompOptList m cs) φ) := by
    intro cs; induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro hc φ
      have h1 : ∀ χ : ISt (T := T) (m := m) (qD := qD) (W := W),
          liftImplOp (decompAtDBOpt m c) (rp χ) = rp (liftImplOp (decompAtDBOpt m c) χ) := fun χ => by
        ext ⟨a, b, ⟨s, rc⟩, D⟩
        rw [liftImplOp_apply]
        change (decompAtDBOpt m c (WithLp.toLp 2 fun p =>
          if P p.1.2.2.2 then χ (p.1.1, p.1.2.1, p.1.2.2, p.2) else 0)) ((a, b, (s, rc)), D) =
          if P rc then (decompAtDBOpt m c (WithLp.toLp 2 fun p =>
            χ (p.1.1, p.1.2.1, p.1.2.2, p.2))) ((a, b, (s, rc)), D) else 0
        cases hca : c (a, b, (s, rc)) with
        | none => rw [decompAtDBOpt_apply_none _ _ _ hca, decompAtDBOpt_apply_none _ _ _ hca]
        | some x =>
          rw [decompAtDBOpt_apply_some _ _ _ hca, decompAtDBOpt_apply_some _ _ _ hca]
          by_cases hp : P rc <;> simp [hp]
      rw [show liftImplOp (decompOptList m (c :: cs)) =
          (liftImplOp (decompAtDBOpt m c)).comp (liftImplOp (decompOptList m cs)) from
          (liftImplOp_comp _ _).symm, LinearMap.comp_apply, LinearMap.comp_apply,
        ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')), h1]
  have hpub : ∀ φ, decompPubOp cfg pubKeys hPk skipStar? (rp φ) =
      rp (decompPubOp cfg pubKeys hPk skipStar? φ) :=
    hdp_comm _ fun c hc a b s rc => by
      rcases List.mem_map.mp hc with ⟨j, _, rfl⟩; rfl
  have hxor : ∀ φ, stdHssXorOp ssFn skipStar? rStar (rp φ) =
      rp (stdHssXorOp ssFn skipStar? rStar φ) := fun φ => by
    ext ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
    change (if P rc then φ _ else 0) = if P rc then φ _ else 0
    rfl
  dsimp only [implCompHssStep, LinearMap.comp_apply]
  rw [hpub, hxor, hpub]

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W] [Fintype T.Msg] [Fintype T.PkHash]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem pubCoordList_disjoint (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) (hnc : pkHashNoColl cfg smp hPk)
    (skipStar? : Option (T.Msg × T.PkHash)) :
    (pubCoordList (T := T) (qD := qD) (W := W) cfg (fun j => (smp.pubKeys cfg j).2) hPk skipStar?).Pairwise
      fun c₁ c₂ => ∀ a x₁ x₂, c₁ a = some x₁ → c₂ a = some x₂ → x₁ ≠ x₂ := by
  unfold pubCoordList
  rw [List.pairwise_map]
  exact (List.nodup_finRange M).imp fun {j₁ j₂} hne a x₁ x₂ h1 h2 heq => by
    dsimp only [pubCoordFn] at h1 h2
    split_ifs at h1 h2
    have e1 := Option.some.inj h1; have e2 := Option.some.inj h2
    have hsnd := congrArg Prod.snd (e1.trans (heq.trans e2.symm))
    exact hne (hnc hsnd)

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
/-- Exact `dbEmptyAt xStar` preservation for `implCompHssStep` when `skipStar? = some xStar`. -/
private theorem dbEmptyAt_implCompHssStep (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (ssFn : LiveFoTbl T m → LiveSsTbl T m)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (implCompHssStep cfg pubKeys hPk (some xStar) rStar ssFn ψ) := by
  have hdp : ∀ (cs : List (ImplPref T m qD W → Option (T.Msg × T.PkHash)))
      (hns : ∀ c ∈ cs, ∀ a x, c a = some x → x ≠ xStar)
      {φ : ISt (T := T) (m := m) (qD := qD) (W := W)}, dbEmptyAt xStar φ →
      dbEmptyAt xStar (liftImplOp (decompOptList m cs) φ) := by
    intro cs; induction cs with
    | nil => intro _ _ h; exact h
    | cons c cs ih =>
      intro hns φ hφ a b ws D hsome
      have h1 := ih (fun c' hc' => hns c' (List.mem_cons_of_mem _ hc')) hφ
      rw [show liftImplOp (decompOptList m (c :: cs)) =
          (liftImplOp (decompAtDBOpt m c)).comp (liftImplOp (decompOptList m cs)) from
          (liftImplOp_comp _ _).symm, LinearMap.comp_apply, liftImplOp_apply]
      cases hc : c (a, b, ws) with
      | none => rw [decompAtDBOpt_apply_none _ _ _ hc]; exact h1 a b ws D hsome
      | some x =>
        have hne : x ≠ xStar := hns c (List.mem_cons_self ..) (a, b, ws) x hc
        rw [decompAtDBOpt_apply_some _ _ _ hc]
        exact Finset.sum_eq_zero fun d' _ => by
          have hz : (liftImplOp (decompOptList m cs) φ) (a, b, ws, Function.update D x d') = 0 :=
            h1 a b ws (Function.update D x d') (by rwa [Function.update_of_ne hne.symm])
          show stdDecompMat m (D x) d' * (liftImplOp (decompOptList m cs) φ) (a, b, ws, Function.update D x d') = 0
          rw [hz, mul_zero]
  have hns : ∀ c ∈ pubCoordList (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar),
      ∀ a x, c a = some x → x ≠ xStar := by
    intro c hc a x hcx heq; rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
    dsimp only [pubCoordFn] at hcx; split_ifs at hcx with hs
    exact hs (congrArg some ((Option.some.inj hcx).trans heq))
  dsimp only [implCompHssStep, LinearMap.comp_apply]
  refine hdp _ hns (fun a b ws D hsome => ?_)
  exact hdp _ hns hψ _ _ _ D hsome

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
/-- Exact intertwining of `implCompHssStep` with `stdHssXorOp` under `decompExceptLift m xStar`. -/
private theorem decompExceptLift_implCompHssStep (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hnc : pkHashNoColl cfg smp hPk)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (ssFn : LiveFoTbl T m → LiveSsTbl T m)
    (hdep : ∀ (D D' : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash),
      (∀ j : Fin M,
        D' (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
        D (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))) →
      ssFn (tableOfOpt (some xStar) rStar D') p = ssFn (tableOfOpt (some xStar) rStar D) p)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    decompExceptLift m xStar
        (implCompHssStep cfg (fun j => (smp.pubKeys cfg j).2) hPk (some xStar) rStar ssFn ψ) =
      stdHssXorOp ssFn (some xStar) rStar (decompExceptLift m xStar ψ) := by
  let cs := pubCoordList (T := T) (qD := qD) (W := W) cfg (fun j => (smp.pubKeys cfg j).2) hPk (some xStar)
  let sk0 : ImplPref T m qD W → Finset (T.Msg × T.PkHash) := fun _ => {xStar}
  let sk1 : ImplPref T m qD W → Finset (T.Msg × T.PkHash) :=
    cs.foldr (fun c sk a => match c a with | none => sk a | some x => insert x (sk a)) sk0
  have hfresh : ∀ c ∈ cs, ∀ a x, c a = some x → x ∉ sk0 a := fun c hc a x hcx hm => by
    rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
    dsimp only [pubCoordFn] at hcx; split_ifs at hcx with hs
    exact hs (congrArg some ((Option.some.inj hcx).trans (Finset.mem_singleton.mp hm)))
  have hdisj := pubCoordList_disjoint (T := T) (qD := qD) (W := W) cfg smp hPk hnc (some xStar)
  have hmem_sk1 : ∀ (a : ImplPref T m qD W) (j : Fin M),
      let x := ((a.2.2.1.1 .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))
      x ∈ sk1 a := by
    intro a j x
    by_cases hx : x = xStar
    · have hsub : ∀ (ds : List (ImplPref T m qD W → Option (T.Msg × T.PkHash))) (y : T.Msg × T.PkHash),
          y ∈ sk0 a → y ∈ ds.foldr (fun c sk a' => match c a' with | none => sk a' | some z => insert z (sk a')) sk0 a := by
        intro ds y hy; induction ds with
        | nil => exact hy
        | cons d ds ihd => dsimp only [List.foldr_cons]; cases d a with
          | none => exact ihd
          | some z => exact Finset.mem_insert_of_mem ihd
      exact hsub cs x (Finset.mem_singleton.mpr hx)
    · have hmem_c : pubCoordFn cfg (fun i => (smp.pubKeys cfg i).2) hPk (some xStar) j ∈ cs :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hfold_mem : ∀ (ds : List (ImplPref T m qD W → Option (T.Msg × T.PkHash)))
          (c : ImplPref T m qD W → Option (T.Msg × T.PkHash)), c ∈ ds → c a = some x →
          x ∈ ds.foldr (fun d sk a' => match d a' with | none => sk a' | some z => insert z (sk a')) sk0 a := by
        intro ds c hc hca; induction ds with
        | nil => cases hc
        | cons d ds ihd =>
          dsimp only [List.foldr_cons]
          rcases List.mem_cons.mp hc with rfl | h2
          · rw [hca]; exact Finset.mem_insert_self x _
          · cases d a with
            | none => exact ihd h2
            | some z => exact Finset.mem_insert_of_mem (ihd h2)
      exact hfold_mem cs _ hmem_c (by dsimp only [pubCoordFn]; simp [x, hx])
  have hcomm_xor : ∀ φ : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m),
      decompAllExceptFinset m sk1 (equivUnitary implBasisEquiv
        (stdHssXorOp ssFn (some xStar) rStar (equivUnitary implBasisEquiv.symm φ))) =
      equivUnitary implBasisEquiv
        (stdHssXorOp ssFn (some xStar) rStar (equivUnitary implBasisEquiv.symm
          (decompAllExceptFinset m sk1 φ))) := fun φ => by
    let f : ImplPref T m qD W × DB (T.Msg × T.PkHash) m →
        ImplPref T m qD W × DB (T.Msg × T.PkHash) m :=
      fun p => ((p.1.1, p.1.2.1, ((Function.update p.1.2.2.1.1 .H_ss
        ((p.1.2.2.1.1 .H_ss).1, (p.1.2.2.1.1 .H_ss).2 ^^^ ssFn (tableOfOpt (some xStar) rStar p.2)
          (p.1.2.2.1.1 .H_ss).1), p.1.2.2.1.2), p.1.2.2.2)), p.2)
    -- `stdHssXorOp` leaves `D` fixed and reads `D` only at `x_j ∈ sk1 a` (and `a.1` / `msg` fixed).
    ext ⟨a, D⟩
    rw [decompAllExceptFinset_apply]
    have hsk_eq : sk1 (f (a, D)).1 = sk1 a := by
      have hmsg : ((f (a, D)).1.2.2.1.1 .H_ss).1.1 = (a.2.2.1.1 .H_ss).1.1 := by
        simp [f, Function.update_self]
      have hfold_eq : ∀ (ds : List (ImplPref T m qD W → Option (T.Msg × T.PkHash))),
          (∀ c ∈ ds, c (f (a, D)).1 = c a) →
          ds.foldr (fun c sk a' => match c a' with | none => sk a' | some z => insert z (sk a')) sk0 (f (a, D)).1 =
          ds.foldr (fun c sk a' => match c a' with | none => sk a' | some z => insert z (sk a')) sk0 a := by
        intro ds hds; induction ds with
        | nil => rfl
        | cons d ds ihd =>
          dsimp only [List.foldr_cons]
          rw [hds d (List.mem_cons_self ..), ihd (fun c hc => hds c (List.mem_cons_of_mem _ hc))]
      exact hfold_eq cs fun c hc => by
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        simp [pubCoordFn, hmsg]
    have hval_eq : ∀ r : {x : T.Msg × T.PkHash // x ∉ sk1 a} → Option (BitVec m),
        ssFn (tableOfOpt (some xStar) rStar (fun x => if hx : x ∉ sk1 a then r ⟨x, hx⟩ else D x))
          (a.2.2.1.1 .H_ss).1 =
        ssFn (tableOfOpt (some xStar) rStar D) (a.2.2.1.1 .H_ss).1 := fun r =>
      hdep D _ _ fun j => dite_eq_right (not_not.mpr (hmem_sk1 a j))
    change (∑ r : {x : T.Msg × T.PkHash // x ∉ sk1 a} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          φ ((f (a, fun x => if hx : x ∉ sk1 a then r ⟨x, hx⟩ else D x)).1,
            fun x => if hx : x ∉ sk1 a then r ⟨x, hx⟩ else D x)) =
      ∑ r : {x : T.Msg × T.PkHash // x ∉ sk1 (f (a, D)).1} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          φ ((f (a, D)).1, fun x => if hx : x ∉ sk1 (f (a, D)).1 then r ⟨x, hx⟩ else D x)
    rw [hsk_eq]
    refine Finset.sum_congr rfl fun r _ => congrArg _ (congrArg φ (Prod.ext ?_ rfl))
    simp only [f, hval_eq r]
  have hcomm_pairs : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, ∀ φ,
      decompAtDBOpt m c₁ (decompAtDBOpt m c₂ φ) = decompAtDBOpt m c₂ (decompAtDBOpt m c₁ φ) :=
    fun c₁ hc₁ c₂ hc₂ φ => by
      by_cases he : c₁ = c₂
      · subst he; rfl
      · have hpw : ∀ a x₁ x₂, c₁ a = some x₁ → c₂ a = some x₂ → x₁ ≠ x₂ := by
          have := List.pairwise_iff_getElem.mp hdisj
          rcases List.getElem_of_mem hc₁ with ⟨i₁, hi₁, rfl⟩
          rcases List.getElem_of_mem hc₂ with ⟨i₂, hi₂, rfl⟩
          by_cases hlt : i₁ < i₂
          · exact this i₁ i₂ hi₁ hi₂ hlt
          · have hgt : i₂ < i₁ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              (fun h => he (by subst h; rfl))
            exact fun a x₁ x₂ h1 h2 e => this i₂ i₁ hi₂ hi₁ hgt a x₂ x₁ h2 h1 e.symm
        exact decompAtDBOpt_comm_of_disjoint m c₁ c₂ hpw φ
  rw [decompExceptLift_eq_liftImplOp, decompExceptLift_eq_liftImplOp]
  dsimp only [implCompHssStep, decompPubOp, LinearMap.comp_apply]
  have hdeq : ∀ {f₁ f₂ : ImplPref T m qD W → Finset (T.Msg × T.PkHash)},
      (∀ a x, x ∈ f₁ a ↔ x ∈ f₂ a) →
      ∀ χ, decompAllExceptFinset m f₁ χ = decompAllExceptFinset m f₂ χ :=
    fun {f₁ f₂} h χ => by
      rw [show f₁ = f₂ from funext fun a => Finset.ext fun x => h a x]
  have hpeel : ∀ φ, liftImplOp (decompAllExceptFinset m sk0) (liftImplOp (decompOptList m cs) φ) =
      liftImplOp (decompAllExceptFinset m sk1) φ := fun φ => by
    rw [← LinearMap.comp_apply, liftImplOp_comp]
    refine congrFun (congrArg DFunLike.coe (congrArg liftImplOp (LinearMap.ext fun χ => ?_))) φ
    rw [LinearMap.comp_apply]
    have h1 := decompAllExceptFinset_comp_decompOptList m sk0 cs hfresh hdisj (decompOptList m cs χ)
    rw [decompOptList_apply_self m cs hcomm_pairs χ] at h1
    rw [h1]
    refine hdeq (fun a x => ?_) χ
    dsimp only [sk1]
    clear h1 hdeq hfresh hdisj hmem_sk1 hcomm_xor hcomm_pairs
    induction cs with
    | nil => exact Iff.rfl
    | cons c ds ih =>
      dsimp only [List.foldr_cons]
      cases c a with | none => exact ih | some y => simp only [Finset.mem_insert, ih]
  rw [hpeel]
  have hmid : liftImplOp (decompAllExceptFinset m sk1)
      (stdHssXorOp ssFn (some xStar) rStar (liftImplOp (decompOptList m cs) ψ)) =
      stdHssXorOp ssFn (some xStar) rStar
        (liftImplOp (decompAllExceptFinset m sk1) (liftImplOp (decompOptList m cs) ψ)) := by
    ext t
    have hc := congrArg (fun g => g (implBasisEquiv t))
      (hcomm_xor (equivUnitary implBasisEquiv (liftImplOp (decompOptList m cs) ψ)))
    simpa [liftImplOp, LinearMap.comp_apply, equivUnitary_apply] using hc
  rw [hmid]
  congr 1
  rw [← LinearMap.comp_apply, liftImplOp_comp]
  refine congrFun (congrArg DFunLike.coe (congrArg liftImplOp (LinearMap.ext fun χ => ?_))) ψ
  rw [LinearMap.comp_apply]
  have h1 := (decompAllExceptFinset_comp_decompOptList m sk0 cs hfresh hdisj χ).symm
  refine (hdeq (fun a x => ?_) (decompOptList m cs χ)).trans h1
  dsimp only [sk1]
  clear h1 hpeel hdeq hfresh hdisj hmem_sk1 hcomm_xor hcomm_pairs
  induction cs with
  | nil => exact Iff.rfl
  | cons c ds ih =>
    dsimp only [List.foldr_cons]
    cases c a with | none => exact ih | some y => simp only [Finset.mem_insert, ih]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
/-- Growth bound for `‖dbHasBadProj Bad (implCompHssStep ψ)‖`: increases by at most
`2 * M * √(2 * εDfr) * ‖ψ‖` per `.H_ss` query. -/
private theorem norm_dbHasBadProj_implCompHssStep_le (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (rStar : BitVec m)
    (ssFn : LiveFoTbl T m → LiveSsTbl T m)
    (Bad : (T.Msg × T.PkHash) → BitVec m → Prop) [DecidableRel Bad]
    {εDfr : ℝ} (hε_nn : 0 ≤ εDfr)
    (hε : ∀ x, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ εDfr)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
        (implCompHssStep cfg pubKeys hPk skipStar? rStar ssFn ψ))‖ ≤
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ +
        2 * (M : ℝ) * Real.sqrt (2 * εDfr) * ‖ψ‖ := by
  let cs := pubCoordList (T := T) (qD := qD) (W := W) cfg pubKeys hPk skipStar?
  have hlen : (cs.length : ℝ) = (M : ℝ) := by simp [cs, pubCoordList]
  let Dp := decompOptList m cs
  let Xop : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) :=
    (equivUnitary implBasisEquiv).comp
      ((stdHssXorOp ssFn skipStar? rStar).comp (equivUnitary implBasisEquiv.symm))
  have hX_u : IsUnitary Xop := fun φ₁ φ₂ => by
    simp only [Xop, LinearMap.comp_apply]
    rw [equivUnitary_inner, stdHssXorOp_isUnitary, equivUnitary_inner]
  have hX_comm : ∀ φ, dbHasBadProj Bad (Xop φ) = Xop (dbHasBadProj Bad φ) := fun φ => by
    ext ⟨⟨a1, b1, ⟨⟨reg, w⟩, rc⟩⟩, D⟩
    simp only [Xop, LinearMap.comp_apply, stdHssXorOp, equivUnitary_apply, involUnitary_apply,
      implBasisEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      dbHasBadProj_apply]
  have hfac : equivUnitary implBasisEquiv (implCompHssStep cfg pubKeys hPk skipStar? rStar ssFn ψ) =
      Dp (Xop (Dp (equivUnitary implBasisEquiv ψ))) := by
    ext ⟨a, D⟩; rfl
  rw [hfac]
  have h1 := norm_dbHasBadProj_decompOptList_le Bad hε_nn hε cs (Xop (Dp (equivUnitary implBasisEquiv ψ)))
  have h2 := norm_dbHasBadProj_decompOptList_le Bad hε_nn hε cs (equivUnitary implBasisEquiv ψ)
  rw [hlen, IsUnitary.norm_eq hX_u, IsUnitary.norm_eq (decompOptList_isUnitary m cs),
    equivUnitary_norm_eq implBasisEquiv ψ] at h1
  rw [hlen, equivUnitary_norm_eq implBasisEquiv ψ] at h2
  rw [hX_comm, IsUnitary.norm_eq hX_u] at h1
  linarith

/-- Non-challenge decryption metadata `(pt, j)` (independent of `H_FO` and `secretVec`). -/
private def nonCtStarInfo (cfg : HonestQromConfig T M m) (qStar : DecapQuery T)
    (hQ : T.Ct → BitVec m) (hKdf : LiveKdfTbl T m) (q : DecapQuery T) :
    Option (T.Plaintext × Fin M) :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = qStar.ctX then none
  else
    let ssX := cfg.codec.toSharedSecretEquiv (hQ q.ctX)
    let kEnc := cfg.codec.toAeadKeyEquiv (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ssX))
    match cfg.alg.aeadDecrypt kEnc q.aeadCt with
    | none => none
    | some pt =>
      match findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
      | none => none
      | some j => some (pt, j)

/-- Target `H_FO` coordinate for the `r`-th decap query in the real/diag modes (returns `none`
when `q.ctX = ctStar`, AEAD/div fails, or `foKey = xStar`). -/
private def decapCoordOpt (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hKdf : LiveKdfTbl T m) (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (r : Fin qD) (a : ImplPref T m qD W) : Option (T.Msg × T.PkHash) :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  let q := (A.toInteractiveQAlg pv).queryExtract r a.2.2.1
  match nonCtStarInfo cfg qStar hQ hKdf q with
  | none => none
  | some (_, j) =>
    let foKey := (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
      cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))
    if foKey = smp.challengeFoKey cfg hPk then none else some foKey

/-- Good randomness set for `decapCoordOpt` (density `≤ εSpread` under `PublishedKeySpreadBound`). -/
private def decapGoodSet (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (hQ : T.Ct → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (r : Fin qD) (a : ImplPref T m qD W) : Finset (BitVec m) :=
  letI : DecidableEq T.Ct := T.decEqCt
  let q := (A.toInteractiveQAlg pv).queryExtract r a.2.2.1
  match nonCtStarInfo cfg qStar hQ hKdf q with
  | none => ∅
  | some (_, j) =>
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    Finset.univ.filter fun rB : BitVec m =>
      cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg j).2 msg = q.ctX

/-- Response function in the real (decompressed-`H_FO`) mode. -/
private def decapRespReal (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  if q.ctX = qStar.ctX then ctStarDecap q
  else match nonCtStarInfo cfg qStar hQ hKdf q with
  | none => .botStage1
  | some (pt, j) =>
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let pkD := (smp.pubKeys cfg j).2
    let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkD))
    if foKey = smp.challengeFoKey cfg hPk then .botStage1
    else match D foKey with
    | none => .botStage1
    | some rB =>
      if q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg then
        match cfg.alg.checkNote cfg.ivkC q.epk pt with
        | none => .botStage2
        | some n => .note n
      else .botStage1

/-- Response function in the diag mode (reads `D foKey` directly, rejecting `none`). -/
private def decapRespDiag (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  if q.ctX = qStar.ctX then ctStarDecap q
  else match nonCtStarInfo cfg qStar hQ hKdf q with
  | none => .botStage1
  | some (pt, j) =>
    let msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
    let pkD := (smp.pubKeys cfg j).2
    let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkD))
    if foKey = smp.challengeFoKey cfg hPk then .botStage1
    else match D foKey with
    | none => .botStage1
    | some rB =>
      if q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg then
        match cfg.alg.checkNote cfg.ivkC q.epk pt with
        | none => .botStage2
        | some n => .note n
      else .botStage1

/-- Response function in the secret-free recorded-`D_FO` mode (`implicitHqRecordedOracle`). -/
noncomputable def decapRespRec (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m) : U12Outcome T.Note :=
  letI : DecidableEq T.Ct := T.decEqCt
  if q.ctX = qStar.ctX then ctStarDecap q
  else implicitHqRecordedOracle cfg pubKeys qStar hQ hPk hKdf D q

/-- Generic classical decap recorder unitary on `ImplBasis`. -/
def implRecUnitary (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) (r : Fin qD) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  involUnitary fun ⟨a, b, ⟨s, rc⟩, D⟩ =>
    let q := (A.toInteractiveQAlg pv).queryExtract r s
    (a, b, (s, Function.update rc r (swapVal none (some (q, resp q D)) (rc r))), D)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Recording a classical decryption query and its outcome into slot `r` is unitary. -/
theorem implRecUnitary_isUnitary (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) (r : Fin qD) :
    IsUnitary (implRecUnitary (T := T) (m := m) (qD := qD) (W := W) A pv resp r) :=
  involUnitary_isUnitary_ihq fun ⟨_, _, ⟨_, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]

/-- Real compressed-`H_FO` decap operator (decompresses `decapCoordOpt`, records, recompresses). -/
private noncomputable def implDecapRealOp (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (r : Fin qD) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  let D_op := liftImplOp (decompAtDBOpt m (decapCoordOpt cfg smp qStar hQ hPk hKdf A pv r))
  D_op.comp ((implRecUnitary A pv (decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf) r).comp D_op)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implDecapRealOp_isUnitary (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (r : Fin qD) :
    IsUnitary (implDecapRealOp cfg smp qStar ctStarDecap hQ hPk hKdf A pv r) :=
  (liftImplOp_isUnitary (decompAtDBOpt_isUnitary m _)).comp
    ((implRecUnitary_isUnitary A pv _ r).comp
      (liftImplOp_isUnitary (decompAtDBOpt_isUnitary m _)))

omit [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
/-- Exact `dbEmptyAt xStar` preservation for `implDecapRealOp`. -/
private theorem dbEmptyAt_implDecapRealOp (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (r : Fin qD)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)}
    (hψ : dbEmptyAt (smp.challengeFoKey cfg hPk) ψ) :
    dbEmptyAt (smp.challengeFoKey cfg hPk)
      (implDecapRealOp cfg smp qStar ctStarDecap hQ hPk hKdf A pv r ψ) := by
  let xStar := smp.challengeFoKey cfg hPk
  let c := decapCoordOpt cfg smp qStar hQ hPk hKdf A pv r
  have hD : ∀ {φ : ISt (T := T) (m := m) (qD := qD) (W := W)}, dbEmptyAt xStar φ →
      dbEmptyAt xStar (liftImplOp (decompAtDBOpt m c) φ) := fun {φ} hφ a b ws D hsome => by
    rw [liftImplOp_apply]
    cases hc : c (a, b, ws) with
    | none => rw [decompAtDBOpt_apply_none _ _ _ hc]; exact hφ a b ws D hsome
    | some x =>
      have hne : x ≠ xStar := by
        dsimp only [c, decapCoordOpt] at hc
        cases hni : nonCtStarInfo cfg qStar hQ hKdf _ with
        | none => rw [hni] at hc; cases hc
        | some p => rw [hni] at hc; dsimp only at hc; split_ifs at hc with heq
                    exact fun h => heq ((Option.some.inj hc).trans h)
      rw [decompAtDBOpt_apply_some _ _ _ hc]
      exact Finset.sum_eq_zero fun d' _ => by
        change stdDecompMat m (D x) d' * φ (a, b, ws, Function.update D x d') = 0
        rw [hφ a b ws (Function.update D x d') (by rwa [Function.update_of_ne hne.symm]), mul_zero]
  exact hD (fun a b ws D hsome => hD hψ _ _ _ D hsome)

omit [Fintype T.Seed] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Real-vs-diag decap norm bound: `‖implDecapRealOp ψ - implRecUnitary decapRespDiag ψ‖ ≤ 2√(2ε) ‖ψ‖`. -/
private theorem norm_implDecapRealOp_sub_diag_le (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (r : Fin qD)
    {εSpread : ℝ} (hspread : PublishedKeySpreadBound cfg εSpread)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    ‖implDecapRealOp cfg smp qStar ctStarDecap hQ hPk hKdf A pv r ψ -
      implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf) r ψ‖ ≤
      2 * Real.sqrt (2 * εSpread) * ‖ψ‖ := by
  have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
  let c := decapCoordOpt cfg smp qStar hQ hPk hKdf A pv r
  let Tset := decapGoodSet cfg smp qStar hQ hKdf A pv r
  have hp : ∀ a, ((Tset a).card : ℝ) / (2 ^ m : ℝ) ≤ εSpread := fun a => by
    dsimp only [Tset, decapGoodSet]
    cases nonCtStarInfo cfg qStar hQ hKdf _ with
    | none => simp [hspread.1]
    | some p =>
      dsimp only
      have hc : (Finset.univ.filter fun rB : BitVec m =>
          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg p.2).2
            (cfg.alg.pkeDecrypt smp.secretVec ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX) =
          ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX).card =
          (Finset.univ.filter fun r0 : T.FoRand =>
          cfg.alg.pkeEncrypt r0 (smp.pubKeys cfg p.2).2
            (cfg.alg.pkeDecrypt smp.secretVec ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX) =
          ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX).card :=
        Finset.card_bij (fun rB _ => cfg.codec.toFoRandEquiv rB)
          (fun rB hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
          (fun r0 hr => ⟨cfg.codec.toFoRandEquiv.symm r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hr).2⟩, by simp⟩)
      have hle := hspread.2 smp.secretVec (smp.rhoOf (cfg.diversifiers p.2)) p.2
        (cfg.alg.pkeDecrypt smp.secretVec ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX)
        ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX
      have hcard_eq : (Finset.univ.filter fun rB : BitVec m =>
          cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg p.2).2
            (cfg.alg.pkeDecrypt smp.secretVec ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX) =
          ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX).card =
          (@Finset.filter T.FoRand
            (fun r0 => cfg.alg.pkeEncrypt r0
              (cfg.alg.derivePk smp.secretVec (smp.rhoOf (cfg.diversifiers p.2)))
              (cfg.alg.pkeDecrypt smp.secretVec ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX) =
              ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1).ctX)
            (fun _ => T.decEqCt _ _) (@Finset.univ T.FoRand T.fintypeFoRand)).card := by
        rw [hc]
        refine Finset.card_bij (fun r0 _ => r0) (fun r0 hr => ?_) (fun _ _ _ _ h => h) (fun r0 hr => ?_)
        · exact (@Finset.mem_filter _ _ (fun _ => T.decEqCt _ _) _ _).mpr
            ⟨@Finset.mem_univ _ T.fintypeFoRand _, (Finset.mem_filter.mp hr).2⟩
        · exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((@Finset.mem_filter _ _ (fun _ => T.decEqCt _ _) _ _).mp hr).2⟩, rfl⟩
      have hden_eq : (2 ^ m : ℝ) = (@Fintype.card T.FoRand T.fintypeFoRand : ℝ) := by
        rw [show @Fintype.card T.FoRand T.fintypeFoRand = Fintype.card T.FoRand from
          congrArg (fun ft => @Fintype.card T.FoRand ft) (Subsingleton.elim _ _), hcard_fo]
        norm_cast
      refine (le_of_eq ?_).trans hle
      rw [hden_eq]; congr 1; congr 1
      refine Finset.card_bij (fun rB _ => cfg.codec.toFoRandEquiv rB)
        (fun rB hr => ?_) (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
        (fun r0 hr => ?_)
      · exact (@Finset.mem_filter _ _ (fun _ => T.decEqCt _ _) _ _).mpr
          ⟨@Finset.mem_univ _ T.fintypeFoRand _,
            ((@Finset.mem_filter _ _ (fun _ => T.decEqCt _ _) _ _).mp hr).2⟩
      · exact ⟨cfg.codec.toFoRandEquiv.symm r0,
          (@Finset.mem_filter _ _ (fun _ => T.decEqCt _ _) _ _).mpr ⟨Finset.mem_univ _, by
            have h := ((@Finset.mem_filter _ _ (fun _ => T.decEqCt _ _) _ _).mp hr).2
            simpa [HonestSample.pubKeys] using h⟩, by simp⟩
  let accResp (q : DecapQuery T) : U12Outcome T.Note :=
    match nonCtStarInfo cfg qStar hQ hKdf q with
    | none => .botStage1
    | some (pt, _) => match cfg.alg.checkNote cfg.ivkC q.epk pt with
      | none => .botStage2
      | some n => .note n
  let rejResp (q : DecapQuery T) : U12Outcome T.Note :=
    if q.ctX = qStar.ctX then ctStarDecap q else .botStage1
  let V₀ : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) :=
    involUnitary fun ⟨a, D⟩ =>
      let q := (A.toInteractiveQAlg pv).queryExtract r a.2.2.1
      ((a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r (swapVal none (some (q, rejResp q)) (a.2.2.2 r)))), D)
  let V₁ : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) :=
    involUnitary fun ⟨a, D⟩ =>
      let q := (A.toInteractiveQAlg pv).queryExtract r a.2.2.1
      ((a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r (swapVal none (some (q, accResp q)) (a.2.2.2 r)))), D)
  have hV₀_u : IsUnitary V₀ := involUnitary_isUnitary_ihq fun ⟨⟨_, _, _, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]
  have hV₁_u : IsUnitary V₁ := involUnitary_isUnitary_ihq fun ⟨⟨_, _, _, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, swapVal_involutive]
  have hLV₀ : ∀ φ, decompAtDBOpt m c (V₀ φ) = V₀ (decompAtDBOpt m c φ) := fun φ => by
    ext ⟨a, D⟩
    set a' : ImplPref T m qD W :=
      (a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r
        (swapVal none (some ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1,
          rejResp ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1))) (a.2.2.2 r))))
    cases hc : c a with
    | none =>
      have hc' : c a' = none := hc
      rw [decompAtDBOpt_apply_none _ _ _ hc]
      change φ (a', D) = (decompAtDBOpt m c φ) (a', D)
      rw [decompAtDBOpt_apply_none _ _ _ hc']
    | some x =>
      have hc' : c a' = some x := hc
      rw [decompAtDBOpt_apply_some _ _ _ hc, involUnitary_apply,
        decompAtDBOpt_apply_some _ _ _ hc']
      rfl
  have hLV₁ : ∀ φ, decompAtDBOpt m c (V₁ φ) = V₁ (decompAtDBOpt m c φ) := fun φ => by
    ext ⟨a, D⟩
    set a' : ImplPref T m qD W :=
      (a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r
        (swapVal none (some ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1,
          accResp ((A.toInteractiveQAlg pv).queryExtract r a.2.2.1))) (a.2.2.2 r))))
    cases hc : c a with
    | none =>
      have hc' : c a' = none := hc
      rw [decompAtDBOpt_apply_none _ _ _ hc]
      change φ (a', D) = (decompAtDBOpt m c φ) (a', D)
      rw [decompAtDBOpt_apply_none _ _ _ hc']
    | some x =>
      have hc' : c a' = some x := hc
      rw [decompAtDBOpt_apply_some _ _ _ hc, involUnitary_apply,
        decompAtDBOpt_apply_some _ _ _ hc']
      rfl
  let P := subsetOptProj c Tset
  let φ := equivUnitary implBasisEquiv ψ
  have hreal_eq : equivUnitary implBasisEquiv
      (implDecapRealOp cfg smp qStar ctStarDecap hQ hPk hKdf A pv r ψ) =
      realBranchOp (decompAtDBOpt m c) V₀ V₁ P φ := by
    have hmid : ∀ χ : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m),
        equivUnitary implBasisEquiv
          (implRecUnitary A pv (decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf) r
            (equivUnitary implBasisEquiv.symm χ)) =
        V₀ (χ - P χ) + V₁ (P χ) := fun χ => by
      ext ⟨a, D⟩
      simp only [PiLp.add_apply, PiLp.sub_apply, V₀, V₁, involUnitary_apply, P]
      set q := (A.toInteractiveQAlg pv).queryExtract r a.2.2.1
      set aRej : ImplPref T m qD W :=
        (a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r (swapVal none (some (q, rejResp q)) (a.2.2.2 r))))
      set aAcc : ImplPref T m qD W :=
        (a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r (swapVal none (some (q, accResp q)) (a.2.2.2 r))))
      have hcRej : c aRej = c a := rfl
      have hcAcc : c aAcc = c a := rfl
      have hTRej : Tset aRej = Tset a := rfl
      have hTAcc : Tset aAcc = Tset a := rfl
      change χ ((a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r
          (swapVal none (some (q, decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf q D)) (a.2.2.2 r)))), D) =
        (χ (aRej, D) - subsetOptProj c Tset χ (aRej, D)) + subsetOptProj c Tset χ (aAcc, D)
      rw [subsetOptProj_apply, subsetOptProj_apply, hcRej, hcAcc, hTRej, hTAcc]
      cases hc : c a with
      | none =>
        simp only [sub_zero, add_zero]
        have hr : decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf q D = rejResp q := by
          dsimp only [decapRespReal, rejResp]; dsimp only [c, decapCoordOpt] at hc
          by_cases hct : q.ctX = qStar.ctX
          · simp [hct]
          · rw [ite_eq_right hct, ite_eq_right hct]
            cases hi : nonCtStarInfo cfg qStar hQ hKdf q with
            | none => rfl
            | some p =>
              rw [hi] at hc; dsimp only at hc
              split_ifs at hc with hfo
              dsimp only
              split_ifs <;> rfl
        simp only [hr, aRej]
      | some x =>
        dsimp only [c, decapCoordOpt] at hc
        cases hi : nonCtStarInfo cfg qStar hQ hKdf q with
        | none => rw [hi] at hc; cases hc
        | some p =>
          rw [hi] at hc; dsimp only at hc
          split_ifs at hc with hfo
          have hx : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg p.2).2)) = x := Option.some.inj hc
          have hct : ¬ q.ctX = qStar.ctX := fun e => by
            dsimp only [nonCtStarInfo] at hi; rw [ite_eq_left e] at hi; cases hi
          dsimp only
          by_cases hin : inSubsetOpt (Tset a) (D x)
          · rw [ite_eq_left hin, ite_eq_left hin, sub_self, zero_add]
            have hrb : ∃ rB, D x = some rB ∧
                cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg p.2).2
                  (cfg.alg.pkeDecrypt smp.secretVec q.ctX) = q.ctX := by
              cases hDx : D x with
              | none => rw [hDx] at hin; exact False.elim hin
              | some rB =>
                rw [hDx] at hin
                change rB ∈ Tset a at hin
                dsimp only [Tset, decapGoodSet] at hin
                rw [show (A.toInteractiveQAlg pv).queryExtract r a.2.2.1 = q from rfl, hi] at hin
                exact ⟨rB, rfl, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hin⟩
            rcases hrb with ⟨rB, hDx, hEnc⟩
            have hr : decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf q D = accResp q := by
              dsimp only [decapRespReal, accResp]
              rw [ite_eq_right hct, hi]; dsimp only
              rw [ite_eq_right (by simpa [q] using hfo), hx, hDx]; dsimp only
              rw [ite_eq_left hEnc.symm]
            simp only [hr, aAcc]
          · rw [ite_eq_right hin, ite_eq_right hin, sub_zero, add_zero]
            have hr : decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf q D = rejResp q := by
              dsimp only [decapRespReal, rejResp]
              rw [ite_eq_right hct, ite_eq_right hct, hi]; dsimp only
              rw [ite_eq_right (by simpa [q] using hfo), hx]
              cases hDx : D x with
              | none => rfl
              | some rB =>
                have hne : q.ctX ≠ cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB)
                    (smp.pubKeys cfg p.2).2 (cfg.alg.pkeDecrypt smp.secretVec q.ctX) := fun e => by
                  apply hin
                  rw [hDx]; change rB ∈ Tset a
                  dsimp only [Tset, decapGoodSet]
                  rw [show (A.toInteractiveQAlg pv).queryExtract r a.2.2.1 = q from rfl, hi]
                  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using e.symm
                simp [hne]
            simp only [hr, aRej]
    ext ⟨a, D⟩
    change (decompAtDBOpt m c (equivUnitary implBasisEquiv
      (implRecUnitary A pv (decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf) r
        (equivUnitary implBasisEquiv.symm (decompAtDBOpt m c φ))))) (a, D) = _
    rw [hmid, realBranchOp_apply]
  have hdiag_eq : equivUnitary implBasisEquiv
      (implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf) r ψ) =
      diagBranchOp V₀ V₁ P φ := by
    ext ⟨a, D⟩
    rw [diagBranchOp_apply]
    simp only [PiLp.add_apply, PiLp.sub_apply, V₀, V₁, involUnitary_apply, P]
    set q := (A.toInteractiveQAlg pv).queryExtract r a.2.2.1
    set aRej : ImplPref T m qD W :=
      (a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r (swapVal none (some (q, rejResp q)) (a.2.2.2 r))))
    set aAcc : ImplPref T m qD W :=
      (a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r (swapVal none (some (q, accResp q)) (a.2.2.2 r))))
    have hcRej : c aRej = c a := rfl
    have hcAcc : c aAcc = c a := rfl
    have hTRej : Tset aRej = Tset a := rfl
    have hTAcc : Tset aAcc = Tset a := rfl
    change φ ((a.1, a.2.1, (a.2.2.1, Function.update a.2.2.2 r
        (swapVal none (some (q, decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf q D)) (a.2.2.2 r)))), D) =
      (φ (aRej, D) - subsetOptProj c Tset φ (aRej, D)) + subsetOptProj c Tset φ (aAcc, D)
    rw [subsetOptProj_apply, subsetOptProj_apply, hcRej, hcAcc, hTRej, hTAcc]
    cases hc : c a with
    | none =>
      simp only [sub_zero, add_zero]
      have hr : decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf q D = rejResp q := by
        dsimp only [decapRespDiag, rejResp]; dsimp only [c, decapCoordOpt] at hc
        by_cases hct : q.ctX = qStar.ctX
        · simp [hct]
        · rw [ite_eq_right hct, ite_eq_right hct]
          cases hi : nonCtStarInfo cfg qStar hQ hKdf q with
          | none => rfl
          | some p =>
            rw [hi] at hc; dsimp only at hc
            split_ifs at hc with hfo
            dsimp only
            split_ifs <;> rfl
      simp only [hr, aRej]
    | some x =>
      dsimp only [c, decapCoordOpt] at hc
      cases hi : nonCtStarInfo cfg qStar hQ hKdf q with
      | none => rw [hi] at hc; cases hc
      | some p =>
        rw [hi] at hc; dsimp only at hc
        split_ifs at hc with hfo
        have hx : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
            cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg p.2).2)) = x := Option.some.inj hc
        have hct : ¬ q.ctX = qStar.ctX := fun e => by
          dsimp only [nonCtStarInfo] at hi; rw [ite_eq_left e] at hi; cases hi
        dsimp only
        by_cases hin : inSubsetOpt (Tset a) (D x)
        · rw [ite_eq_left hin, ite_eq_left hin, sub_self, zero_add]
          cases hDx : D x with
          | none => rw [hDx] at hin; exact False.elim hin
          | some rB =>
            rw [hDx] at hin
            change rB ∈ Tset a at hin
            dsimp only [Tset, decapGoodSet] at hin
            rw [show (A.toInteractiveQAlg pv).queryExtract r a.2.2.1 = q from rfl, hi] at hin
            have hEnc : cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg p.2).2
                (cfg.alg.pkeDecrypt smp.secretVec q.ctX) = q.ctX := by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hin
            have hr : decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf q D = accResp q := by
              dsimp only [decapRespDiag, accResp]
              rw [ite_eq_right hct, hi]; dsimp only
              rw [ite_eq_right (by simpa [q] using hfo), hx, hDx]; dsimp only
              rw [ite_eq_left hEnc.symm]
            simp only [hr, aAcc]
        · rw [ite_eq_right hin, ite_eq_right hin, sub_zero, add_zero]
          have hr : decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf q D = rejResp q := by
            dsimp only [decapRespDiag, rejResp]
            rw [ite_eq_right hct, ite_eq_right hct, hi]; dsimp only
            rw [ite_eq_right (by simpa [q] using hfo), hx]
            cases hDx : D x with
            | none => rfl
            | some rB =>
              have hne : q.ctX ≠ cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB)
                  (smp.pubKeys cfg p.2).2 (cfg.alg.pkeDecrypt smp.secretVec q.ctX) := fun e => by
                apply hin
                rw [hDx]; change rB ∈ Tset a
                dsimp only [Tset, decapGoodSet]
                rw [show (A.toInteractiveQAlg pv).queryExtract r a.2.2.1 = q from rfl, hi]
                simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using e.symm
              simp [hne]
          simp only [hr, aRej]
  rw [← equivUnitary_norm_eq implBasisEquiv, map_sub, hreal_eq, hdiag_eq]
  have h := norm_realBranchOp_sub_diagBranchOp_le
    (decompAtDBOpt_isUnitary m c) (decompAtDBOpt_apply_self m c)
    hV₀_u hV₁_u hLV₀ hLV₁ (norm_comm_decompAtDBOpt_subsetOptProj_le c Tset hspread.1 hp) φ
  rwa [equivUnitary_norm_eq implBasisEquiv ψ] at h

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Diag-vs-recorded decap norm bound: agrees identically on `¬ dbHasBad D ∧ D xStar = none`,
yielding `‖decapDiagOp ψ - decapRecOp ψ‖ ≤ 2 * ‖dbHasBadProj Bad ψ‖`. -/
private theorem norm_implDecapDiag_sub_rec_le (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (r : Fin qD)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)}
    (hEmpty : dbEmptyAt (smp.challengeFoKey cfg hPk) ψ)
    [DecidableRel (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk)] :
    ‖implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf) r ψ -
      implRecUnitary A pv (decapRespRec cfg (fun j => (smp.pubKeys cfg j).2) qStar
        ctStarDecap hQ hPk hKdf) r ψ‖ ≤
      2 * ‖dbHasBadProj (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk)
        (equivUnitary implBasisEquiv ψ)‖ := by
  let Bad := BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk
  have hagree : ∀ (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m),
      D (smp.challengeFoKey cfg hPk) = none →
      (¬ ∃ x v, D x = some v ∧ Bad x v) →
      decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf q D =
        decapRespRec cfg (fun j => (smp.pubKeys cfg j).2) qStar ctStarDecap hQ hPk hKdf q D := by
    intro q D hDstar hnb
    dsimp only [decapRespDiag, decapRespRec]
    by_cases hct : q.ctX = qStar.ctX
    · rw [ite_eq_left hct, ite_eq_left hct]
    · rw [ite_eq_right hct, ite_eq_right hct]
      dsimp only [implicitHqRecordedOracle, nonCtStarInfo]
      rw [ite_eq_right hct, ite_eq_right hct]
      cases cfg.alg.aeadDecrypt _ q.aeadCt with
      | none => rfl
      | some pt =>
        dsimp only
        cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
        | none => rfl
        | some j =>
          dsimp only
          set pkD := (smp.pubKeys cfg j).2
          set pkh := cfg.codec.toPkHashEquiv (hPk pkD)
          set msg := cfg.alg.pkeDecrypt smp.secretVec q.ctX
          have hiff : (¬ (msg, pkh) = smp.challengeFoKey cfg hPk ∧
              ∃ rB, D (msg, pkh) = some rB ∧
                q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg) ↔
              ∃ msg' rB, D (msg', pkh) = some rB ∧
                cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg' = q.ctX := by
            constructor
            · rintro ⟨_, rB, hDr, hEnc⟩; exact ⟨msg, rB, hDr, hEnc.symm⟩
            · rintro ⟨msg', rB, hDr, hEnc⟩
              have hdec : cfg.alg.pkeDecrypt smp.secretVec q.ctX = msg' := by
                by_contra hne
                exact hnb ⟨(msg', pkh), rB, hDr, j, rfl, by rwa [hEnc]⟩
              have hm : msg' = msg := hdec.symm
              subst hm
              exact ⟨(fun h => by rw [h, hDstar] at hDr; cases hDr), rB, hDr, hEnc.symm⟩
          by_cases hl : ¬ (msg, pkh) = smp.challengeFoKey cfg hPk ∧
              ∃ rB, D (msg, pkh) = some rB ∧
                q.ctX = cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg
          · rcases hl with ⟨hne, rB, hDr, hEnc⟩
            rw [ite_eq_right hne, hDr]; dsimp only
            rw [ite_eq_left hEnc, ite_eq_left (hiff.mp ⟨hne, rB, hDr, hEnc⟩)]
          · rw [ite_eq_right (fun hr => hl (hiff.mpr hr))]
            by_cases hstar : (msg, pkh) = smp.challengeFoKey cfg hPk
            · rw [ite_eq_left hstar]
            · rw [ite_eq_right hstar]
              cases hDr : D (msg, pkh) with
              | none => rfl
              | some rB =>
                dsimp only
                have hne : q.ctX ≠ cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkD msg :=
                  fun hEnc => hl ⟨hstar, rB, hDr, hEnc⟩
                rw [ite_eq_right hne]
  have hsq : ‖implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf) r ψ -
      implRecUnitary A pv (decapRespRec cfg (fun j => (smp.pubKeys cfg j).2) qStar
        ctStarDecap hQ hPk hKdf) r ψ‖ ^ 2 ≤
      4 * ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ ^ 2 := by
    let U₁ := implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarDecap hQ hPk hKdf) r
    let U₂ := implRecUnitary A pv (decapRespRec cfg (fun j => (smp.pubKeys cfg j).2) qStar
      ctStarDecap hQ hPk hKdf) r
    have hsplit : ∀ t : ImplBasis T m qD W,
        (¬ ∃ x v, t.2.2.2 x = some v ∧ Bad x v) → (U₁ ψ - U₂ ψ) t = 0 := by
      rintro ⟨a, b, ⟨s, rc⟩, D⟩ hnb
      show U₁ ψ (a, b, (s, rc), D) - U₂ ψ (a, b, (s, rc), D) = 0
      cases hDs : D (smp.challengeFoKey cfg hPk) with
      | some v =>
        dsimp only [U₁, U₂, implRecUnitary, involUnitary_apply]
        rw [hEmpty _ _ _ D (by simp [hDs]), hEmpty _ _ _ D (by simp [hDs]), sub_self]
      | none =>
        have hr := hagree ((A.toInteractiveQAlg pv).queryExtract r s) D hDs hnb
        simp [U₁, U₂, implRecUnitary, involUnitary_apply, hr]
    let Pb : IOp (T := T) (m := m) (qD := qD) (W := W) :=
      (equivUnitary (implBasisEquiv (T := T) (m := m) (qD := qD) (W := W)).symm).comp
        ((dbHasBadProj Bad).comp (equivUnitary implBasisEquiv))
    have hPb_eq : U₁ ψ - U₂ ψ = U₁ (Pb ψ) - U₂ (Pb ψ) := by
      ext ⟨a, b, ⟨s, rc⟩, D⟩
      by_cases hb : ∃ x v, D x = some v ∧ Bad x v
      · show ψ _ - ψ _ = (if ∃ x v, D x = some v ∧ Bad x v then ψ _ else 0) -
          (if ∃ x v, D x = some v ∧ Bad x v then ψ _ else 0)
        simp [hb]
      · show (U₁ ψ - U₂ ψ) (a, b, (s, rc), D) =
          (if ∃ x v, D x = some v ∧ Bad x v then ψ _ else 0) -
          (if ∃ x v, D x = some v ∧ Bad x v then ψ _ else 0)
        rw [hsplit _ hb]; simp [hb]
    have htri : ‖U₁ ψ - U₂ ψ‖ ≤ 2 * ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ := by
      rw [hPb_eq]
      calc ‖U₁ (Pb ψ) - U₂ (Pb ψ)‖ ≤ ‖U₁ (Pb ψ)‖ + ‖U₂ (Pb ψ)‖ := norm_sub_le _ _
        _ = 2 * ‖Pb ψ‖ := by
            rw [IsUnitary.norm_eq (implRecUnitary_isUnitary A pv _ r),
              IsUnitary.norm_eq (implRecUnitary_isUnitary A pv _ r)]; ring
        _ = 2 * ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ := by
            simp only [Pb, LinearMap.comp_apply, equivUnitary_norm_eq]
    nlinarith [norm_nonneg (U₁ ψ - U₂ ψ), norm_nonneg (dbHasBadProj Bad (equivUnitary implBasisEquiv ψ))]
  exact le_of_sq_le_sq (by linarith) (by positivity)

end ConcreteMixed

/-! ### `DB`-native compressed-`H_FO` `.H_ss` step and Milestone 3a closing hops (`G1e' = G1f_real → G1f_diag → G1g_recorded`) -/

section ConcreteMixedOpt

variable [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]

/-- `DB`-native first good published index for `.H_ss`: skips `foKey = xStar` and `D foKey = none`,
and checks `pkeDecrypt s ct_j = msg ∧ toCtHash (hCt ct_j) = cth`. -/
def firstGoodPublishedIdxOpt (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (xStar : T.Msg × T.PkHash)
    (D : DB (T.Msg × T.PkHash) m) (msg : T.Msg) (cth : T.CtHash) : Option (Fin M) :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : DecidableEq T.CtHash := T.decEqCtHash
  (List.finRange M).find? fun j =>
    let pkJ := (smp.pubKeys cfg j).2
    let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
    if foKey = xStar then false
    else match D foKey with
    | none => false
    | some rB =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg
      decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = msg ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = cth)

/-- Secret-free `DB`-native published index lookup skipping `ct_j = ctStar`, optional `skipStar?`,
and any unrecorded `D foKey = none`. -/
def firstPublishedIdxNotCtStarOpt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (ctStar : T.Ct) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (D : DB (T.Msg × T.PkHash) m)
    (msg : T.Msg) (cth : T.CtHash) : Option (Fin M) :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.PkHash := T.decEqPkHash
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.CtHash := T.decEqCtHash
  (List.finRange M).find? fun j =>
    let pkJ := pubKeys j
    let foKey := (msg, cfg.codec.toPkHashEquiv (hPk pkJ))
    if some foKey = skipStar? then false
    else match D foKey with
    | none => false
    | some rB =>
      let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ msg
      decide (ctJ ≠ ctStar ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = cth)

/-- `DB`-native real `.H_ss` response table (programs `challengeSsKey ↦ ssStarBits`, then runs
`firstGoodPublishedIdxOpt`). -/
def ssFnRealOpt (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (D : DB (T.Msg × T.PkHash) m) : LiveSsTbl T m :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.CtHash := T.decEqCtHash
  fun p =>
    if p = smp.challengeSsKey cfg hCt then smp.ssStarBits
    else match firstGoodPublishedIdxOpt cfg smp hCt hPk (smp.challengeFoKey cfg hPk) D p.1 p.2 with
    | none => smp.hSs p
    | some j =>
      let pkJ := (smp.pubKeys cfg j).2
      match D (p.1, cfg.codec.toPkHashEquiv (hPk pkJ)) with
      | none => smp.hSs p
      | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1)

/-- Secret-free `DB`-native recorded `.H_ss` response table (optionally programs `ssStarKey?`,
then runs `firstPublishedIdxNotCtStarOpt`). -/
def ssFnRecOpt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk) (ctStar : T.Ct)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hSs : LiveSsTbl T m) (hQ : T.Ct → BitVec m)
    (skipStar? : Option (T.Msg × T.PkHash)) (ssStar? : Option ((T.Msg × T.CtHash) × BitVec m))
    (D : DB (T.Msg × T.PkHash) m) : LiveSsTbl T m :=
  letI : DecidableEq T.Msg := T.decEqMsg
  letI : DecidableEq T.CtHash := T.decEqCtHash
  fun p =>
    if (match ssStar? with | none => false | some (k, _) => decide (p = k)) then
      match ssStar? with | none => hSs p | some (_, v) => v
    else match firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk skipStar? D p.1 p.2 with
    | none => hSs p
    | some j =>
      let pkJ := pubKeys j
      match D (p.1, cfg.codec.toPkHashEquiv (hPk pkJ)) with
      | none => hSs p
      | some rB => hQ (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1)

/-- Standard `DB`-native `.H_ss` XOR involution. -/
def stdHssXorOpOpt (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  involUnitary fun ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩ =>
    let p := (reg .H_ss).1
    let y := (reg .H_ss).2
    (a, b, ((Function.update reg .H_ss (p, y ^^^ ssFn D p), w), rc), D)

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem stdHssXorOpOpt_isUnitary (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m) :
    IsUnitary (stdHssXorOpOpt (T := T) (qD := qD) (W := W) ssFn) :=
  involUnitary_isUnitary_ihq fun ⟨_, _, ⟨⟨_, _⟩, _⟩, _⟩ => by
    simp [Function.update_self, Function.update_idem, BitVec.xor_assoc]

/-- Compressed-`H_FO` `DB`-native `.H_ss` oracle step. -/
noncomputable def implCompHssStepOpt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  (decompPubOp cfg pubKeys hPk skipStar?).comp
    ((stdHssXorOpOpt ssFn).comp (decompPubOp cfg pubKeys hPk skipStar?))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
/-- The optimized compressed `H_ss` oracle step `implCompHssStepOpt` is unitary. -/
theorem implCompHssStepOpt_isUnitary (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m) :
    IsUnitary (implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg pubKeys hPk skipStar? ssFn) :=
  (decompPubOp_isUnitary cfg pubKeys hPk skipStar?).comp
    ((stdHssXorOpOpt_isUnitary ssFn).comp (decompPubOp_isUnitary cfg pubKeys hPk skipStar?))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem implCompHssStepOpt_rec_comm (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn
        (WithLp.toLp 2 fun t => if P t.2.2.1.2 then ψ t else 0) =
      WithLp.toLp 2 fun t => if P t.2.2.1.2 then
        implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ t else 0 := by
  let rp : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    { toFun := fun φ => WithLp.toLp 2 fun t => if P t.2.2.1.2 then φ t else 0
      map_add' := fun _ _ => by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hdp_comm : ∀ (cs : List (ImplPref T m qD W → Option (T.Msg × T.PkHash)))
      (hc : ∀ c ∈ cs, ∀ a b s rc, c (a, b, (s, rc)) = c (a, b, (s, fun _ => none)))
      (φ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      liftImplOp (decompOptList m cs) (rp φ) = rp (liftImplOp (decompOptList m cs) φ) := by
    intro cs; induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro hc φ
      have h1 : ∀ χ : ISt (T := T) (m := m) (qD := qD) (W := W),
          liftImplOp (decompAtDBOpt m c) (rp χ) = rp (liftImplOp (decompAtDBOpt m c) χ) := fun χ => by
        ext ⟨a, b, ⟨s, rc⟩, D⟩
        rw [liftImplOp_apply]
        change (decompAtDBOpt m c (WithLp.toLp 2 fun p =>
          if P p.1.2.2.2 then χ (p.1.1, p.1.2.1, p.1.2.2, p.2) else 0)) ((a, b, (s, rc)), D) =
          if P rc then (decompAtDBOpt m c (WithLp.toLp 2 fun p =>
            χ (p.1.1, p.1.2.1, p.1.2.2, p.2))) ((a, b, (s, rc)), D) else 0
        cases hca : c (a, b, (s, rc)) with
        | none => rw [decompAtDBOpt_apply_none _ _ _ hca, decompAtDBOpt_apply_none _ _ _ hca]
        | some x =>
          rw [decompAtDBOpt_apply_some _ _ _ hca, decompAtDBOpt_apply_some _ _ _ hca]
          by_cases hp : P rc <;> simp [hp]
      rw [show liftImplOp (decompOptList m (c :: cs)) =
          (liftImplOp (decompAtDBOpt m c)).comp (liftImplOp (decompOptList m cs)) from
          (liftImplOp_comp _ _).symm, LinearMap.comp_apply, LinearMap.comp_apply,
        ih (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')), h1]
  have hpub : ∀ φ, decompPubOp cfg pubKeys hPk skipStar? (rp φ) =
      rp (decompPubOp cfg pubKeys hPk skipStar? φ) :=
    hdp_comm _ fun c hc a b s rc => by rcases List.mem_map.mp hc with ⟨j, _, rfl⟩; rfl
  have hxor : ∀ φ, stdHssXorOpOpt ssFn (rp φ) = rp (stdHssXorOpOpt ssFn φ) := fun φ => by
    ext ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
    change (if P rc then φ _ else 0) = if P rc then φ _ else 0; rfl
  change implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn (rp ψ) =
    rp (implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ)
  dsimp only [implCompHssStepOpt, LinearMap.comp_apply]
  rw [hpub, hxor, hpub]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem dbEmptyAt_decompPubOp (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (xStar : T.Msg × T.PkHash)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (decompPubOp cfg pubKeys hPk (some xStar) ψ) := by
  have hdp : ∀ (cs : List (ImplPref T m qD W → Option (T.Msg × T.PkHash)))
      (hns : ∀ c ∈ cs, ∀ a x, c a = some x → x ≠ xStar)
      {φ : ISt (T := T) (m := m) (qD := qD) (W := W)}, dbEmptyAt xStar φ →
      dbEmptyAt xStar (liftImplOp (decompOptList m cs) φ) := by
    intro cs; induction cs with
    | nil => intro _ _ h; exact h
    | cons c cs ih =>
      intro hns φ hφ a b ws D hsome
      have h1 := ih (fun c' hc' => hns c' (List.mem_cons_of_mem _ hc')) hφ
      rw [show liftImplOp (decompOptList m (c :: cs)) =
          (liftImplOp (decompAtDBOpt m c)).comp (liftImplOp (decompOptList m cs)) from
          (liftImplOp_comp _ _).symm, LinearMap.comp_apply, liftImplOp_apply]
      cases hc : c (a, b, ws) with
      | none => rw [decompAtDBOpt_apply_none _ _ _ hc]; exact h1 a b ws D hsome
      | some x =>
        have hne : x ≠ xStar := hns c (List.mem_cons_self ..) (a, b, ws) x hc
        rw [decompAtDBOpt_apply_some _ _ _ hc]
        exact Finset.sum_eq_zero fun d' _ => by
          have hz : (liftImplOp (decompOptList m cs) φ) (a, b, ws, Function.update D x d') = 0 :=
            h1 a b ws (Function.update D x d') (by rwa [Function.update_of_ne hne.symm])
          show stdDecompMat m (D x) d' * (liftImplOp (decompOptList m cs) φ) (a, b, ws, Function.update D x d') = 0
          rw [hz, mul_zero]
  exact hdp _ (fun c hc a x hcx heq => by
    rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
    dsimp only [pubCoordFn] at hcx; split_ifs at hcx with hs
    exact hs (congrArg some ((Option.some.inj hcx).trans heq))) hψ

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem dbEmptyAt_implCompHssStepOpt (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (xStar : T.Msg × T.PkHash)
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hψ : dbEmptyAt xStar ψ) :
    dbEmptyAt xStar (implCompHssStepOpt cfg pubKeys hPk (some xStar) ssFn ψ) :=
  dbEmptyAt_decompPubOp cfg pubKeys hPk xStar fun _ _ _ D hsome =>
    dbEmptyAt_decompPubOp cfg pubKeys hPk xStar hψ _ _ _ D hsome

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
/-- Exact intertwining of `implCompHssStepOpt` with `stdHssXorOpOpt` under `decompExceptLift m xStar`. -/
private theorem decompExceptLift_implCompHssStepOpt (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hPk : T.Pk → BitVec m) (hnc : pkHashNoColl cfg smp hPk)
    (xStar : T.Msg × T.PkHash) (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (hdep : ∀ (D D' : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash),
      (∀ j : Fin M,
        D' (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
        D (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))) →
      ssFn D' p = ssFn D p)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    decompExceptLift m xStar
        (implCompHssStepOpt cfg (fun j => (smp.pubKeys cfg j).2) hPk (some xStar) ssFn ψ) =
      stdHssXorOpOpt ssFn (decompExceptLift m xStar ψ) := by
  let cs := pubCoordList (T := T) (qD := qD) (W := W) cfg (fun j => (smp.pubKeys cfg j).2) hPk (some xStar)
  let sk0 : ImplPref T m qD W → Finset (T.Msg × T.PkHash) := fun _ => {xStar}
  let sk1 : ImplPref T m qD W → Finset (T.Msg × T.PkHash) :=
    cs.foldr (fun c sk a => match c a with | none => sk a | some x => insert x (sk a)) sk0
  have hfresh : ∀ c ∈ cs, ∀ a x, c a = some x → x ∉ sk0 a := fun c hc a x hcx hm => by
    rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
    dsimp only [pubCoordFn] at hcx; split_ifs at hcx with hs
    exact hs (congrArg some ((Option.some.inj hcx).trans (Finset.mem_singleton.mp hm)))
  have hdisj := pubCoordList_disjoint (T := T) (qD := qD) (W := W) cfg smp hPk hnc (some xStar)
  have hmem_sk1 : ∀ (a : ImplPref T m qD W) (j : Fin M),
      ((a.2.2.1.1 .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) ∈ sk1 a := by
    intro a j
    by_cases hx : ((a.2.2.1.1 .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
    · have hsub : ∀ (ds : List (ImplPref T m qD W → Option (T.Msg × T.PkHash))) (y : T.Msg × T.PkHash),
          y ∈ sk0 a → y ∈ ds.foldr (fun c sk a' => match c a' with | none => sk a' | some z => insert z (sk a')) sk0 a := by
        intro ds y hy; induction ds with
        | nil => exact hy
        | cons d ds ihd => dsimp only [List.foldr_cons]; cases d a with
          | none => exact ihd
          | some z => exact Finset.mem_insert_of_mem ihd
      exact hsub cs _ (Finset.mem_singleton.mpr hx)
    · have hmem_c : pubCoordFn cfg (fun i => (smp.pubKeys cfg i).2) hPk (some xStar) j ∈ cs :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hfold_mem : ∀ (ds : List (ImplPref T m qD W → Option (T.Msg × T.PkHash)))
          (c : ImplPref T m qD W → Option (T.Msg × T.PkHash)), c ∈ ds →
          ∀ y, c a = some y →
          y ∈ ds.foldr (fun d sk a' => match d a' with | none => sk a' | some z => insert z (sk a')) sk0 a := by
        intro ds c hc y hca; induction ds with
        | nil => cases hc
        | cons d ds ihd =>
          dsimp only [List.foldr_cons]
          rcases List.mem_cons.mp hc with rfl | h2
          · rw [hca]; exact Finset.mem_insert_self y _
          · cases d a with
            | none => exact ihd h2
            | some z => exact Finset.mem_insert_of_mem (ihd h2)
      exact hfold_mem cs _ hmem_c _ (by dsimp only [pubCoordFn]; simp [hx])
  have hcomm_xor : ∀ φ : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m),
      decompAllExceptFinset m sk1 (equivUnitary implBasisEquiv
        (stdHssXorOpOpt ssFn (equivUnitary implBasisEquiv.symm φ))) =
      equivUnitary implBasisEquiv
        (stdHssXorOpOpt ssFn (equivUnitary implBasisEquiv.symm (decompAllExceptFinset m sk1 φ))) := fun φ => by
    let f : ImplPref T m qD W × DB (T.Msg × T.PkHash) m →
        ImplPref T m qD W × DB (T.Msg × T.PkHash) m :=
      fun p => ((p.1.1, p.1.2.1, ((Function.update p.1.2.2.1.1 .H_ss
        ((p.1.2.2.1.1 .H_ss).1, (p.1.2.2.1.1 .H_ss).2 ^^^ ssFn p.2 (p.1.2.2.1.1 .H_ss).1),
        p.1.2.2.1.2), p.1.2.2.2)), p.2)
    ext ⟨a, D⟩
    rw [decompAllExceptFinset_apply]
    have hsk_eq : sk1 (f (a, D)).1 = sk1 a := by
      have hmsg : ((f (a, D)).1.2.2.1.1 .H_ss).1.1 = (a.2.2.1.1 .H_ss).1.1 := by
        simp [f, Function.update_self]
      have hfold_eq : ∀ (ds : List (ImplPref T m qD W → Option (T.Msg × T.PkHash))),
          (∀ c ∈ ds, c (f (a, D)).1 = c a) →
          ds.foldr (fun c sk a' => match c a' with | none => sk a' | some z => insert z (sk a')) sk0 (f (a, D)).1 =
          ds.foldr (fun c sk a' => match c a' with | none => sk a' | some z => insert z (sk a')) sk0 a := by
        intro ds hds; induction ds with
        | nil => rfl
        | cons d ds ihd =>
          dsimp only [List.foldr_cons]
          rw [hds d (List.mem_cons_self ..), ihd (fun c hc => hds c (List.mem_cons_of_mem _ hc))]
      exact hfold_eq cs fun c hc => by
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩; simp [pubCoordFn, hmsg]
    have hval_eq : ∀ r : {x : T.Msg × T.PkHash // x ∉ sk1 a} → Option (BitVec m),
        ssFn (fun x => if hx : x ∉ sk1 a then r ⟨x, hx⟩ else D x) (a.2.2.1.1 .H_ss).1 =
        ssFn D (a.2.2.1.1 .H_ss).1 := fun r =>
      hdep D _ _ fun j => dite_eq_right (not_not.mpr (hmem_sk1 a j))
    change (∑ r : {x : T.Msg × T.PkHash // x ∉ sk1 a} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          φ ((f (a, fun x => if hx : x ∉ sk1 a then r ⟨x, hx⟩ else D x)).1,
            fun x => if hx : x ∉ sk1 a then r ⟨x, hx⟩ else D x)) =
      ∑ r : {x : T.Msg × T.PkHash // x ∉ sk1 (f (a, D)).1} → Option (BitVec m),
        (∏ u, stdDecompMat m (D u.1) (r u)) *
          φ ((f (a, D)).1, fun x => if hx : x ∉ sk1 (f (a, D)).1 then r ⟨x, hx⟩ else D x)
    rw [hsk_eq]
    refine Finset.sum_congr rfl fun r _ => congrArg _ (congrArg φ (Prod.ext ?_ rfl))
    simp only [f, hval_eq r]
  have hcomm_pairs : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, ∀ φ,
      decompAtDBOpt m c₁ (decompAtDBOpt m c₂ φ) = decompAtDBOpt m c₂ (decompAtDBOpt m c₁ φ) :=
    fun c₁ hc₁ c₂ hc₂ φ => by
      by_cases he : c₁ = c₂
      · subst he; rfl
      · have hpw : ∀ a x₁ x₂, c₁ a = some x₁ → c₂ a = some x₂ → x₁ ≠ x₂ := by
          have := List.pairwise_iff_getElem.mp hdisj
          rcases List.getElem_of_mem hc₁ with ⟨i₁, hi₁, rfl⟩
          rcases List.getElem_of_mem hc₂ with ⟨i₂, hi₂, rfl⟩
          by_cases hlt : i₁ < i₂
          · exact this i₁ i₂ hi₁ hi₂ hlt
          · have hgt : i₂ < i₁ := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
              (fun h => he (by subst h; rfl))
            exact fun a x₁ x₂ h1 h2 e => this i₂ i₁ hi₂ hi₁ hgt a x₂ x₁ h2 h1 e.symm
        exact decompAtDBOpt_comm_of_disjoint m c₁ c₂ hpw φ
  have hdeq : ∀ {f₁ f₂ : ImplPref T m qD W → Finset (T.Msg × T.PkHash)},
      (∀ a x, x ∈ f₁ a ↔ x ∈ f₂ a) →
      ∀ χ, decompAllExceptFinset m f₁ χ = decompAllExceptFinset m f₂ χ :=
    fun {f₁ f₂} h χ => by rw [show f₁ = f₂ from funext fun a => Finset.ext fun x => h a x]
  rw [decompExceptLift_eq_liftImplOp, decompExceptLift_eq_liftImplOp]
  dsimp only [implCompHssStepOpt, decompPubOp, LinearMap.comp_apply]
  have hpeel : ∀ φ, liftImplOp (decompAllExceptFinset m sk0) (liftImplOp (decompOptList m cs) φ) =
      liftImplOp (decompAllExceptFinset m sk1) φ := fun φ => by
    rw [← LinearMap.comp_apply, liftImplOp_comp]
    refine congrFun (congrArg DFunLike.coe (congrArg liftImplOp (LinearMap.ext fun χ => ?_))) φ
    rw [LinearMap.comp_apply]
    have h1 := decompAllExceptFinset_comp_decompOptList m sk0 cs hfresh hdisj (decompOptList m cs χ)
    rw [decompOptList_apply_self m cs hcomm_pairs χ] at h1
    rw [h1]
    refine hdeq (fun a x => ?_) χ
    dsimp only [sk1]
    clear h1 hdeq hfresh hdisj hmem_sk1 hcomm_xor hcomm_pairs
    induction cs with
    | nil => exact Iff.rfl
    | cons c ds ih =>
      dsimp only [List.foldr_cons]
      cases c a with | none => exact ih | some y => simp only [Finset.mem_insert, ih]
  rw [hpeel]
  have hmid : liftImplOp (decompAllExceptFinset m sk1)
      (stdHssXorOpOpt ssFn (liftImplOp (decompOptList m cs) ψ)) =
      stdHssXorOpOpt ssFn
        (liftImplOp (decompAllExceptFinset m sk1) (liftImplOp (decompOptList m cs) ψ)) := by
    ext t
    have hc := congrArg (fun g => g (implBasisEquiv t))
      (hcomm_xor (equivUnitary implBasisEquiv (liftImplOp (decompOptList m cs) ψ)))
    simpa [liftImplOp, LinearMap.comp_apply, equivUnitary_apply] using hc
  rw [hmid]
  congr 1
  rw [← LinearMap.comp_apply, liftImplOp_comp]
  refine congrFun (congrArg DFunLike.coe (congrArg liftImplOp (LinearMap.ext fun χ => ?_))) ψ
  rw [LinearMap.comp_apply]
  have h1 := (decompAllExceptFinset_comp_decompOptList m sk0 cs hfresh hdisj χ).symm
  refine (hdeq (fun a x => ?_) (decompOptList m cs χ)).trans h1
  dsimp only [sk1]
  clear h1 hpeel hdeq hfresh hdisj hmem_sk1 hcomm_xor hcomm_pairs
  induction cs with
  | nil => exact Iff.rfl
  | cons c ds ih =>
    dsimp only [List.foldr_cons]
    cases c a with | none => exact ih | some y => simp only [Finset.mem_insert, ih]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem norm_dbHasBadProj_implCompHssStepOpt_le (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (Bad : (T.Msg × T.PkHash) → BitVec m → Prop) [DecidableRel Bad]
    {εDfr : ℝ} (hε_nn : 0 ≤ εDfr)
    (hε : ∀ x, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ εDfr)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
        (implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ))‖ ≤
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ +
        2 * (M : ℝ) * Real.sqrt (2 * εDfr) * ‖ψ‖ := by
  let cs := pubCoordList (T := T) (qD := qD) (W := W) cfg pubKeys hPk skipStar?
  have hlen : (cs.length : ℝ) = (M : ℝ) := by simp [cs, pubCoordList]
  let Dp := decompOptList m cs
  let Xop : QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) →ₗ[ℂ]
      QState (ImplPref T m qD W × DB (T.Msg × T.PkHash) m) :=
    (equivUnitary implBasisEquiv).comp
      ((stdHssXorOpOpt ssFn).comp (equivUnitary implBasisEquiv.symm))
  have hX_u : IsUnitary Xop := fun φ₁ φ₂ => by
    simp only [Xop, LinearMap.comp_apply]
    rw [equivUnitary_inner, stdHssXorOpOpt_isUnitary, equivUnitary_inner]
  have hX_comm : ∀ φ, dbHasBadProj Bad (Xop φ) = Xop (dbHasBadProj Bad φ) := fun φ => by
    ext ⟨⟨a1, b1, ⟨⟨reg, w⟩, rc⟩⟩, D⟩
    simp only [Xop, LinearMap.comp_apply, stdHssXorOpOpt, equivUnitary_apply, involUnitary_apply,
      implBasisEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, dbHasBadProj_apply]
  have hfac : equivUnitary implBasisEquiv (implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ) =
      Dp (Xop (Dp (equivUnitary implBasisEquiv ψ))) := by ext ⟨a, D⟩; rfl
  rw [hfac]
  have h1 := norm_dbHasBadProj_decompOptList_le Bad hε_nn hε cs (Xop (Dp (equivUnitary implBasisEquiv ψ)))
  have h2 := norm_dbHasBadProj_decompOptList_le Bad hε_nn hε cs (equivUnitary implBasisEquiv ψ)
  rw [hlen, IsUnitary.norm_eq hX_u, IsUnitary.norm_eq (decompOptList_isUnitary m cs),
    equivUnitary_norm_eq implBasisEquiv ψ] at h1
  rw [hlen, equivUnitary_norm_eq implBasisEquiv ψ] at h2
  rw [hX_comm, IsUnitary.norm_eq hX_u] at h1
  linarith

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Div] [DecidableEq T.Epk] in
/-- Difference norm between `ssFnRealOpt` and `ssFnRecOpt` inside `implCompHssStepOpt` under
`pkeDecrypt s ct* = m*`, `pkHashNoColl`, and `dbEmptyAt xStar`: bounded by
`2 * (‖dbHasBadProj Bad ψ‖ + 2 * M * √(2 * εDfr) * ‖ψ‖)`. -/
private theorem norm_implCompHssStepOpt_diff_le (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (_hnc : pkHashNoColl cfg smp hPk)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    {εDfr : ℝ} (hε_nn : 0 ≤ εDfr)
    [DecidableRel (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk)]
    (hε : ∀ x, ((Finset.univ.filter
      (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x)).card : ℝ) /
      (2 ^ m : ℝ) ≤ εDfr)
    {ψ : ISt (T := T) (m := m) (qD := qD) (W := W)}
    (hEmpty : dbEmptyAt (smp.challengeFoKey cfg hPk) ψ) :
    let xStar := smp.challengeFoKey cfg hPk
    let pubKeys := fun j => (smp.pubKeys cfg j).2
    let ssRec := ssFnRecOpt cfg pubKeys (smp.challengeCt cfg) hCt hPk smp.hSs hQ
      (some xStar) (some (smp.challengeSsKey cfg hCt, smp.ssStarBits))
    ‖implCompHssStepOpt cfg pubKeys hPk (some xStar) (ssFnRealOpt cfg smp hCt hPk hQ) ψ -
      implCompHssStepOpt cfg pubKeys hPk (some xStar) ssRec ψ‖ ≤
      2 * (‖dbHasBadProj (BadFoEntry cfg smp.secretVec pubKeys hPk)
          (equivUnitary implBasisEquiv ψ)‖ +
        2 * (M : ℝ) * Real.sqrt (2 * εDfr) * ‖ψ‖) := by
  intro xStar pubKeys ssRec
  let Bad := BadFoEntry cfg smp.secretVec pubKeys hPk
  let Dp := decompPubOp (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar)
  let χ := Dp ψ
  have hχ_empty : dbEmptyAt xStar χ := dbEmptyAt_decompPubOp cfg pubKeys hPk xStar hEmpty
  have hagree : ∀ (D : DB (T.Msg × T.PkHash) m) (p : T.Msg × T.CtHash),
      (¬ ∃ x v, D x = some v ∧ Bad x v) →
      ssFnRealOpt cfg smp hCt hPk hQ D p = ssRec D p := by
    intro D p hnb
    dsimp only [ssFnRealOpt, ssRec, ssFnRecOpt]
    by_cases hp : p = smp.challengeSsKey cfg hCt
    · simp [hp]
    · simp only [hp, decide_false, ite_false, Bool.false_eq_true]
      have hpred : ∀ j : Fin M,
          (let pkJ := (smp.pubKeys cfg j).2
           let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
           if foKey = xStar then false
           else match D foKey with
           | none => false
           | some rB =>
             let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
             decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) =
          (let pkJ := pubKeys j
           let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
           if some foKey = some xStar then false
           else match D foKey with
           | none => false
           | some rB =>
             let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
             decide (ctJ ≠ smp.challengeCt cfg ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) := by
        intro j; dsimp only
        by_cases hfo : (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
        · simp [hfo, pubKeys]
        · have hfo' : ¬ some (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = some xStar :=
            fun e => hfo (Option.some.inj e)
          rw [ite_eq_right hfo, ite_eq_right hfo']
          cases hD : D (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
          | none => rfl
          | some rB =>
            dsimp only
            have hdec : cfg.alg.pkeDecrypt smp.secretVec
                (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) (smp.pubKeys cfg j).2 p.1) = p.1 := by
              by_contra hne; exact hnb ⟨_, rB, hD, j, rfl, hne⟩
            refine decide_eq_decide.mpr ⟨fun ⟨_, hch⟩ => ⟨fun he => ?_, hch⟩, fun ⟨_, hch⟩ => ⟨hdec, hch⟩⟩
            have hm : p.1 = smp.mStar := by rw [← hdec, he, hcorr]
            have hc : p.2 = cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg)) := by rw [← hch, he]
            exact hp (Prod.ext hm hc)
      have hidx : firstGoodPublishedIdxOpt cfg smp hCt hPk xStar D p.1 p.2 =
          firstPublishedIdxNotCtStarOpt cfg pubKeys (smp.challengeCt cfg) hCt hPk (some xStar) D p.1 p.2 := by
        unfold firstGoodPublishedIdxOpt firstPublishedIdxNotCtStarOpt
        refine congrArg (fun q => (List.finRange M).find? q) (funext fun j => ?_)
        dsimp only at hpred ⊢
        convert hpred j
      rw [hidx]
  dsimp only [implCompHssStepOpt, LinearMap.comp_apply]
  rw [← map_sub, IsUnitary.norm_eq (decompPubOp_isUnitary cfg pubKeys hPk (some xStar))]
  let U₁ := stdHssXorOpOpt (T := T) (qD := qD) (W := W) (ssFnRealOpt cfg smp hCt hPk hQ)
  let U₂ := stdHssXorOpOpt (T := T) (qD := qD) (W := W) ssRec
  let Pb : IOp (T := T) (m := m) (qD := qD) (W := W) :=
    (equivUnitary (implBasisEquiv (T := T) (m := m) (qD := qD) (W := W)).symm).comp
      ((dbHasBadProj Bad).comp (equivUnitary implBasisEquiv))
  have hPb_eq : U₁ χ - U₂ χ = U₁ (Pb χ) - U₂ (Pb χ) := by
    ext ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
    by_cases hb : ∃ x v, D x = some v ∧ Bad x v
    · show χ _ - χ _ = (if ∃ x v, D x = some v ∧ Bad x v then χ _ else 0) -
        (if ∃ x v, D x = some v ∧ Bad x v then χ _ else 0); simp [hb]
    · have ha := hagree D (reg .H_ss).1 hb
      show χ _ - χ _ = (if ∃ x v, D x = some v ∧ Bad x v then χ _ else 0) -
        (if ∃ x v, D x = some v ∧ Bad x v then χ _ else 0)
      simp only [hb, ↓reduceIte, sub_self, ha]
  have hstep : ‖U₁ χ - U₂ χ‖ ≤ 2 * ‖dbHasBadProj Bad (equivUnitary implBasisEquiv χ)‖ := by
    rw [hPb_eq]
    calc ‖U₁ (Pb χ) - U₂ (Pb χ)‖ ≤ ‖U₁ (Pb χ)‖ + ‖U₂ (Pb χ)‖ := norm_sub_le _ _
      _ = 2 * ‖Pb χ‖ := by
          rw [IsUnitary.norm_eq (stdHssXorOpOpt_isUnitary _),
            IsUnitary.norm_eq (stdHssXorOpOpt_isUnitary _)]; ring
      _ = 2 * ‖dbHasBadProj Bad (equivUnitary implBasisEquiv χ)‖ := by
          simp only [Pb, LinearMap.comp_apply, equivUnitary_norm_eq]
  have hdp_bd : ‖dbHasBadProj Bad (equivUnitary implBasisEquiv χ)‖ ≤
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ +
        (M : ℝ) * Real.sqrt (2 * εDfr) * ‖ψ‖ := by
    have h := norm_dbHasBadProj_decompOptList_le Bad hε_nn hε
      (pubCoordList (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar))
      (equivUnitary implBasisEquiv ψ)
    rw [show ((pubCoordList (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar)).length : ℝ) = (M : ℝ) by
        simp [pubCoordList], equivUnitary_norm_eq implBasisEquiv ψ] at h
    exact h
  have hnn : 0 ≤ (M : ℝ) * Real.sqrt (2 * εDfr) * ‖ψ‖ := by positivity
  linarith [hχ_empty]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Exact intertwining of `implDecapRealOp` with `implRecUnitary decapRespReal` under
`decompExceptLift m xStar`. -/
private theorem decompExceptLift_implDecapRealOp (cfg : HonestQromConfig T M m)
    (smp : HonestSample T m) (qStar : DecapQuery T) (ctStarDecap : DecapQuery T → U12Outcome T.Note)
    (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) (r : Fin qD)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    let xStar := smp.challengeFoKey cfg hPk
    decompExceptLift m xStar (implDecapRealOp cfg smp qStar ctStarDecap hQ hPk hKdf A pv r ψ) =
      implRecUnitary A pv (decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf) r
        (decompExceptLift m xStar ψ) := by
  intro xStar
  let c := decapCoordOpt (T := T) (qD := qD) (W := W) cfg smp qStar hQ hPk hKdf A pv r
  let sk0 : ImplPref T m qD W → Finset (T.Msg × T.PkHash) := fun _ => {xStar}
  let sk1 : ImplPref T m qD W → Finset (T.Msg × T.PkHash) :=
    fun a => match c a with | none => sk0 a | some x => insert x (sk0 a)
  have hnot : ∀ a x, c a = some x → x ∉ sk0 a := fun a x hc hm => by
    dsimp only [c, decapCoordOpt] at hc
    cases hni : nonCtStarInfo cfg qStar hQ hKdf _ with
    | none => rw [hni] at hc; cases hc
    | some p =>
      rw [hni] at hc; dsimp only at hc; split_ifs at hc with hfo
      exact hfo ((Option.some.inj hc).trans (Finset.mem_singleton.mp hm))
  have hdeq : ∀ {f₁ f₂ : ImplPref T m qD W → Finset (T.Msg × T.PkHash)},
      (∀ a x, x ∈ f₁ a ↔ x ∈ f₂ a) →
      ∀ χ, decompAllExceptFinset m f₁ χ = decompAllExceptFinset m f₂ χ :=
    fun {f₁ f₂} h χ => by rw [show f₁ = f₂ from funext fun a => Finset.ext fun x => h a x]
  have hpeel : ∀ φ, liftImplOp (decompAllExceptFinset m sk0) (liftImplOp (decompAtDBOpt m c) φ) =
      liftImplOp (decompAllExceptFinset m sk1) φ := fun φ => by
    rw [← LinearMap.comp_apply, liftImplOp_comp]
    refine congrFun (congrArg DFunLike.coe (congrArg liftImplOp (LinearMap.ext fun χ => ?_))) φ
    rw [LinearMap.comp_apply]
    have h1 := decompAllExceptFinset_comp_decompAtDBOpt m sk0 c hnot (decompAtDBOpt m c χ)
    rw [decompAtDBOpt_apply_self m c χ] at h1
    rw [h1]
    exact hdeq (fun a x => by dsimp only [sk1]; cases c a with | none => exact Iff.rfl | some y => simp only [Finset.mem_insert]) χ
  let recOp := implRecUnitary (T := T) (m := m) (qD := qD) (W := W) A pv
    (decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf) r
  have hcomm : ∀ φ, liftImplOp (decompAllExceptFinset m sk1) (recOp φ) =
      recOp (liftImplOp (decompAllExceptFinset m sk1) φ) := fun φ => by
    ext ⟨a, b, ⟨s, rc⟩, D⟩
    rw [liftImplOp_apply]
    have hcoord_same : ∀ D', decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf
        ((A.toInteractiveQAlg pv).queryExtract r s) D' =
        decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf
        ((A.toInteractiveQAlg pv).queryExtract r s) D →
        True := fun _ _ => trivial
    have hval_eq : ∀ r' : {x : T.Msg × T.PkHash // x ∉ sk1 (a, b, (s, rc))} → Option (BitVec m),
        decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf
          ((A.toInteractiveQAlg pv).queryExtract r s)
          (fun x => if hx : x ∉ sk1 (a, b, (s, rc)) then r' ⟨x, hx⟩ else D x) =
        decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf
          ((A.toInteractiveQAlg pv).queryExtract r s) D := fun r' => by
      dsimp only [decapRespReal]
      set q := (A.toInteractiveQAlg pv).queryExtract r s
      by_cases hct : q.ctX = qStar.ctX
      · rw [ite_eq_left hct, ite_eq_left hct]
      · rw [ite_eq_right hct, ite_eq_right hct]
        cases hi : nonCtStarInfo cfg qStar hQ hKdf q with
        | none => rfl
        | some p =>
          dsimp only
          by_cases hfo : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
              cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg p.2).2)) = xStar
          · rw [ite_eq_left hfo, ite_eq_left hfo]
          · rw [ite_eq_right hfo, ite_eq_right hfo]
            have hmem : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg p.2).2)) ∈ sk1 (a, b, (s, rc)) := by
              have hca : c (a, b, (s, rc)) = some (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                  cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg p.2).2)) := by
                dsimp only [c, decapCoordOpt]
                rw [show (A.toInteractiveQAlg pv).queryExtract r s = q from rfl, hi]
                dsimp only; rw [ite_eq_right hfo]
              dsimp only [sk1]; rw [hca]; exact Finset.mem_insert_self _ _
            rw [dite_eq_right (not_not.mpr hmem)]
    have hsk_same : ∀ rc', sk1 (a, b, (s, rc')) = sk1 (a, b, (s, rc)) := fun _ => rfl
    change (decompAllExceptFinset m sk1 (WithLp.toLp 2 fun p =>
        φ (p.1.1, p.1.2.1, (p.1.2.2.1, Function.update p.1.2.2.2 r
          (swapVal none (some ((A.toInteractiveQAlg pv).queryExtract r p.1.2.2.1,
            decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf
              ((A.toInteractiveQAlg pv).queryExtract r p.1.2.2.1) p.2)) (p.1.2.2.2 r))), p.2)))
        ((a, b, (s, rc)), D) =
      (decompAllExceptFinset m sk1 (WithLp.toLp 2 fun p => φ (p.1.1, p.1.2.1, p.1.2.2, p.2)))
        ((a, b, (s, Function.update rc r
          (swapVal none (some ((A.toInteractiveQAlg pv).queryExtract r s,
            decapRespReal cfg smp qStar ctStarDecap hQ hPk hKdf
              ((A.toInteractiveQAlg pv).queryExtract r s) D)) (rc r)))), D)
    rw [decompAllExceptFinset_apply, decompAllExceptFinset_apply, hsk_same]
    refine Finset.sum_congr rfl fun r' _ => congrArg _ ?_
    exact congrArg (fun q => φ (a, b, (s, Function.update rc r
      (swapVal none (some ((A.toInteractiveQAlg pv).queryExtract r s, q)) (rc r))),
      fun x => if hx : x ∉ sk1 (a, b, (s, rc)) then r' ⟨x, hx⟩ else D x)) (hval_eq r')
  rw [decompExceptLift_eq_liftImplOp, decompExceptLift_eq_liftImplOp]
  dsimp only [implDecapRealOp, LinearMap.comp_apply]
  rw [hpeel, hcomm]
  congr 1
  rw [← LinearMap.comp_apply, liftImplOp_comp]
  refine congrFun (congrArg DFunLike.coe (congrArg liftImplOp (LinearMap.ext fun χ => ?_))) ψ
  rw [LinearMap.comp_apply]
  exact (hdeq (fun a x => by dsimp only [sk1]; cases c a with | none => exact Iff.rfl | some y => simp only [Finset.mem_insert])
    (decompAtDBOpt m c χ)).trans (decompAllExceptFinset_comp_decompAtDBOpt m sk0 c hnot χ).symm

/-- Other 5 oracle tables (`H_div, H_ct, H_fb, H_pk, H_KDF`) dropping `H_FO` (and ignoring `H_ss`). -/
def implOtherTables (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) :
    OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO :=
  dropOracle (implG1cTables cfg smp hCt hPk (fun _ => 0#m) hQ) .H_FO

/-- Final output projector on `ImplBasis`. -/
noncomputable def implCompOutProj (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M) :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  liftAdvOp (m := m) (liftRight2 (mixedPurifiedOutProj (A.toInteractiveQAlg pv)))

/-- Final state of compressed Game 1f_real. -/
private noncomputable def implCompRealState (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) :
    ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let pv := honestView cfg smp b
  let xStar := smp.challengeFoKey cfg hPk
  let qStar := smp.challengeQuery cfg b
  let pubKeys := fun j => (smp.pubKeys cfg j).2
  let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
  mixedStateAtAux2 A pv xStar (implOtherTables cfg smp hCt hPk hQ)
    (progCompO m xStar smp.rStarBits)
    (implCompHssStepOpt cfg pubKeys hPk (some xStar) (ssFnRealOpt cfg smp hCt hPk hQ))
    (implDecapRealOp cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg) A pv)
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) qD (le_refl qD)

/-- Final state of compressed Game 1f_diag (replaces `implDecapRealOp` with `decapRespDiag`). -/
private noncomputable def implCompDiagState (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) :
    ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let pv := honestView cfg smp b
  let xStar := smp.challengeFoKey cfg hPk
  let qStar := smp.challengeQuery cfg b
  let pubKeys := fun j => (smp.pubKeys cfg j).2
  let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
  mixedStateAtAux2 A pv xStar (implOtherTables cfg smp hCt hPk hQ)
    (progCompO m xStar smp.rStarBits)
    (implCompHssStepOpt cfg pubKeys hPk (some xStar) (ssFnRealOpt cfg smp hCt hPk hQ))
    (implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg)))
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) qD (le_refl qD)

/-- Final state of compressed Game 1g_recorded (secret-free `ssFnRecOpt` + `implicitHqRecordedOracle`). -/
private noncomputable def implCompRecState (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m) :
    ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let pv := honestView cfg smp b
  let xStar := smp.challengeFoKey cfg hPk
  let qStar := smp.challengeQuery cfg b
  let pubKeys := fun j => (smp.pubKeys cfg j).2
  let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
  let ssRec := ssFnRecOpt cfg pubKeys (smp.challengeCt cfg) hCt hPk smp.hSs hQ
    (some xStar) (some (smp.challengeSsKey cfg hCt, smp.ssStarBits))
  mixedStateAtAux2 A pv xStar (implOtherTables cfg smp hCt hPk hQ)
    (progCompO m xStar smp.rStarBits)
    (implCompHssStepOpt cfg pubKeys hPk (some xStar) ssRec)
    (implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk (smp.programHKdf cfg)))
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) qD (le_refl qD)

/-- Acceptance probability of compressed Game 1f_real. -/
private noncomputable def probImplCompReal (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompRealState cfg A b smp hCt hPk hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))

/-- Acceptance probability of compressed Game 1f_diag. -/
private noncomputable def probImplCompDiag (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompDiagState cfg A b smp hCt hPk hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))

/-- Acceptance probability of compressed Game 1g_recorded (secret-free `.H_ss` and `O_dec`). -/
private noncomputable def probImplCompRecorded (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompRecState cfg A b smp hCt hPk hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Fiber equivalence helper: running `mixedStateAtAux2` with `(stdOProg, stdHssXorOpOpt, implRecUnitary)`
matches the uniform average of `interactiveProb` over all `hFO : LiveFoTbl T m`. -/
private theorem mixed2_std_equiv_uniform (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash) (rStar : BitVec m)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (ssTbl : LiveFoTbl T m → LiveSsTbl T m)
    (respD : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    (respH : DecapQuery T → LiveFoTbl T m → U12Outcome T.Note)
    (hss_eq : ∀ D, dbEmptyTotalExcept xStar D → ssFn D = ssTbl (progTableOfDB xStar rStar D))
    (hresp_eq : ∀ D, dbEmptyTotalExcept xStar D → ∀ q, respD q D = respH q (progTableOfDB xStar rStar D))
    (tblOf : LiveFoTbl T m → MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m))
    (htbl_eq : ∀ H, tblOf H = fun j =>
      if hj : j = .H_FO then hj.symm ▸ H
      else if hs : j = .H_ss then hs.symm ▸ ssTbl H
      else H_rest ⟨j, hj⟩) :
    measProb (implCompOutProj A pv)
      (mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar rStar)
        (stdHssXorOpOpt ssFn) (implRecUnitary A pv respD)
        (decompExceptLift m xStar (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar))
        qD (le_refl qD)) =
    (∑ H : LiveFoTbl T m,
      interactiveProb (A.toInteractiveQAlg pv) (tblOf (programAt xStar rStar H))
        (fun _ q => respH q (programAt xStar rStar H))) /
      (Fintype.card (LiveFoTbl T m) : ℝ) := by
  let B := A.toInteractiveQAlg pv
  let ψstd := mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar rStar)
    (stdHssXorOpOpt ssFn) (implRecUnitary A pv respD)
    (decompExceptLift m xStar (mixedInitState B .H_FO xStar)) qD (le_refl qD)
  let c0 : ℝ := 1 / Real.sqrt (Fintype.card ({x' : T.Msg × T.PkHash // x' ≠ xStar} → BitVec m) : ℝ)
  have hinit_apply : ∀ a b s rec D,
      decompExceptLift m xStar (mixedInitState B .H_FO xStar) (a, b, (s, rec), D) =
        if dbEmptyTotalExcept xStar D then
          if a = xStar ∧ b = 0#m then
            (c0 : ℂ) * (if rec = (fun _ => none) then B.initState s else 0)
          else 0
        else 0 := fun a b s rec D => by
    rw [decompExceptLift_apply]
    have hinit_pt : ∀ Dr : DBRest (T.Msg × T.PkHash) m xStar,
        mixedInitState B .H_FO xStar (a, b, (s, rec), dbMerge xStar Dr (D xStar)) =
          (if a = xStar ∧ b = 0#m then if rec = (fun _ => none) then B.initState s else 0 else 0) *
            (QState.basis (emptyDB (T.Msg × T.PkHash) m)) (dbMerge xStar Dr (D xStar)) := fun Dr => by
      dsimp only [mixedInitState, tensorDB_apply, ancillaEmbed, mixedPurifiedInit,
        LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      · by_cases h1 : a = xStar <;> by_cases h2 : b = 0#m <;> simp [h1, h2]
      · by_cases hdb : dbMerge xStar Dr (D xStar) = emptyDB (T.Msg × T.PkHash) m
        · have hdb' : dbMerge xStar Dr (D xStar) = emptyDB (xiphosQDom T .H_FO) m := hdb
          simp [QState.basis, hdb']
        · have hdb' : dbMerge xStar Dr (D xStar) ≠ emptyDB (xiphosQDom T .H_FO) m := hdb
          simp [QState.basis, hdb']
    have hsum_eq : (∑ Dr : DBRest (T.Msg × T.PkHash) m xStar,
        (∏ u, stdDecompMat m (D u.1) (Dr u)) *
          mixedInitState B .H_FO xStar (a, b, (s, rec), dbMerge xStar Dr (D xStar))) =
        (if a = xStar ∧ b = 0#m then if rec = (fun _ => none) then B.initState s else 0 else 0) *
          ∑ Dr : DBRest (T.Msg × T.PkHash) m xStar,
            (∏ u, stdDecompMat m (D u.1) (Dr u)) *
              (QState.basis (emptyDB (T.Msg × T.PkHash) m)) (dbMerge xStar Dr (D xStar)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Dr _ => ?_
      rw [hinit_pt Dr]; ring
    rw [hsum_eq, decompExceptLift_emptyDB_apply]
    by_cases htot : dbEmptyTotalExcept xStar D
    · simp only [htot, ↓reduceIte]
      by_cases hanc : a = xStar ∧ b = 0#m <;> simp [hanc, mul_comm, c0]
    · simp [htot]
  have hstep_zero : ∀ D j rec (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ a b s, ψ (a, b, (s, rec), D) = 0) →
      ∀ a b s, mixedOracleStep2 xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) j ψ
        (a, b, (s, rec), D) = 0 := fun D j rec ψ hψ a b s => by
    unfold mixedOracleStep2; rcases s with ⟨reg, w⟩
    by_cases hj : j = .H_FO
    · subst hj
      have hrt0 : ∀ (φ' : ISt (T := T) (m := m) (qD := qD) (W := W)) a' b' reg' w' rec' D',
          liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar) φ'
            (a', b', ((reg', w'), rec'), D') =
          φ' (swapVal xStar (reg' .H_FO).1 a', (reg' .H_FO).2,
            ((Function.update reg' .H_FO ((reg' .H_FO).1, b'), w'), rec'), D') := by
        intro φ' a' b' reg' w' rec' D'
        simp only [liftAdvOp, LinearMap.coe_mk, AddHom.coe_mk, routeTargetMixed,
          involUnitary_apply]
        convert rfl
      simp only [↓reduceDIte, LinearMap.comp_apply]
      rw [hrt0, stdOProg, involUnitary_apply]; dsimp only
      split_ifs
      · rw [hrt0]; exact hψ _ _ _
      · cases D (swapVal xStar (reg .H_FO).1 a) <;> dsimp only <;> rw [hrt0] <;> exact hψ _ _ _
    · by_cases hs : j = .H_ss
      · subst hs; simp only [hj, ↓reduceDIte, ↓reduceIte, stdHssXorOpOpt, involUnitary_apply]; exact hψ _ _ _
      · simp only [hj, hs, ↓reduceDIte, ↓reduceIte]
        exact hψ _ _ _
  have hblk_zero : ∀ D (r : Fin (qD + 1)) rec (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ a b s, ψ (a, b, (s, rec), D) = 0) →
      ∀ n (hn : n ≤ (B.sched r).length) a b s,
      mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) r n hn ψ
        (a, b, (s, rec), D) = 0 := fun D r rec ψ hψ n => by
    induction n with
    | zero =>
      intro _ a b s
      change (mixedCtrlBlockUnitary B r ⟨0, _⟩ (WithLp.toLp 2 fun p => ψ (a, b, p, D))) (s, rec) = 0
      simp only [mixedCtrlBlockUnitary, ctrlFiberOp_apply]
      have hz : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) = 0 := by ext s'; exact hψ a b s'
      simp [hz]
    | succ n ih =>
      intro hn a b s
      change (mixedCtrlBlockUnitary B r ⟨n + 1, _⟩ (WithLp.toLp 2 fun p =>
        mixedOracleStep2 xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) (B.sched r)[n]
          (mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
            r n (Nat.le_of_succ_le hn) ψ) (a, b, p, D))) (s, rec) = 0
      simp only [mixedCtrlBlockUnitary, ctrlFiberOp_apply]
      have hz : (WithLp.toLp 2 fun s' =>
        mixedOracleStep2 xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) (B.sched r)[n]
          (mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
            r n (Nat.le_of_succ_le hn) ψ) (a, b, (s', rec), D)) = 0 := by
        ext s'; exact hstep_zero D _ rec _ (ih (Nat.le_of_succ_le hn)) a b s'
      simp [hz]
  have hntot : ∀ r (hr : r ≤ qD) D, ¬ dbEmptyTotalExcept xStar D → ∀ a b s rec,
      mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
        (implRecUnitary A pv respD)
        (decompExceptLift m xStar (mixedInitState B .H_FO xStar)) r hr (a, b, (s, rec), D) = 0 := by
    intro r; induction r with
    | zero =>
      intro _ D hnt a b s rec
      exact hblk_zero D _ rec _ (fun a' b' s' => by rw [hinit_apply, ite_eq_right hnt]) _ _ a b s
    | succ r ih =>
      intro hr D hnt a b s rec
      exact hblk_zero D _ rec _ (fun a' b' s' => by
        dsimp only [implRecUnitary, involUnitary_apply]
        exact ih (Nat.le_of_succ_le hr) D hnt a' b' s' _) _ _ a b s
  have hstep_fib : ∀ D (hD : dbEmptyTotalExcept xStar D) j rec
      (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
      (φ : QState (MultiReg (xiphosQDom T) (fun _ => m) W)),
      (∀ a b s, ψ (a, b, (s, rec), D) = if a = xStar ∧ b = 0#m then φ s else 0) →
      ∀ a b s,
        mixedOracleStep2 xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) j ψ
          (a, b, (s, rec), D) =
        if a = xStar ∧ b = 0#m then
          multiXorOracle j (tblOf (progTableOfDB xStar rStar D) j) φ s
        else 0 := by
    intro D hD j rec ψ φ hψ a b s; rcases s with ⟨reg, w⟩
    unfold mixedOracleStep2
    have htblj := congrFun (htbl_eq (progTableOfDB xStar rStar D)) j
    rw [htblj]
    by_cases hj : j = .H_FO
    · subst hj
      have hrt : ∀ (φ' : ISt (T := T) (m := m) (qD := qD) (W := W)) a' b' reg' w' rec' D',
          liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar) φ'
            (a', b', ((reg', w'), rec'), D') =
          φ' (swapVal xStar (reg' .H_FO).1 a', (reg' .H_FO).2,
            ((Function.update reg' .H_FO ((reg' .H_FO).1, b'), w'), rec'), D') := by
        intro φ' a' b' reg' w' rec' D'
        simp only [liftAdvOp, LinearMap.coe_mk, AddHom.coe_mk, routeTargetMixed,
          involUnitary_apply]
        convert rfl
      simp only [↓reduceDIte, LinearMap.comp_apply]
      rw [hrt, stdOProg, involUnitary_apply]; dsimp only
      by_cases hanc : a = xStar ∧ b = 0#m
      · rcases hanc with ⟨ha0, hb0⟩; rw [ha0, hb0]
        simp only [and_self, ↓reduceIte, swapVal_left, multiXorOracle_apply]
        by_cases hx : (reg .H_FO).1 = xStar
        · simp only [hx, ↓reduceIte]; rw [hrt, Function.update_self, Function.update_idem]
          dsimp only; rw [swapVal_left, hψ]; simp only [and_self, ↓reduceIte]
          exact congrArg φ (Prod.ext (funext fun j' => by
            by_cases hj' : j' = .H_FO <;> [subst hj'; skip] <;> simp [progTableOfDB, *]) rfl)
        · simp only [hx, ↓reduceIte]
          cases hDx : D (reg .H_FO).1 with
          | none => have := hD.2 _ hx; simp [hDx] at this
          | some v =>
            rw [hrt, Function.update_self, Function.update_idem]; dsimp only
            rw [swapVal_right, hψ]; simp only [and_self, ↓reduceIte]
            exact congrArg φ (Prod.ext (funext fun j' => by
              by_cases hj' : j' = .H_FO <;> [subst hj'; skip] <;> simp [progTableOfDB, *]) rfl)
      · simp only [hanc, ↓reduceIte]
        set a' := swapVal xStar (reg .H_FO).1 a
        by_cases hx : a' = xStar
        · simp only [hx, ↓reduceIte]; rw [hrt, Function.update_self, Function.update_idem]
          dsimp only; rw [swapVal_left, hψ]
          have ha : a = (reg .H_FO).1 := by
            have := congrArg (swapVal xStar (reg .H_FO).1) hx
            rwa [swapVal_involutive, swapVal_left] at this
          rw [ite_eq_right fun ⟨h1, h2⟩ => hanc ⟨ha.trans h1, h2⟩]
        · simp only [hx, ↓reduceIte]
          cases D a' <;> (dsimp only; rw [hrt, Function.update_self, Function.update_idem,
            swapVal_involutive, hψ]; exact ite_eq_right fun ⟨h1, h2⟩ => hanc ⟨h1, h2⟩)
    · by_cases hs : j = .H_ss
      · subst hs
        simp only [hj, ↓reduceDIte, ↓reduceIte, stdHssXorOpOpt, involUnitary_apply,
          multiXorOracle_apply, hss_eq D hD, hψ]
      · simp only [hj, hs, ↓reduceDIte, ↓reduceIte]
        change (multiXorOracle j (H_rest ⟨j, hj⟩)
          (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D))) (reg, w) = _
        rw [multiXorOracle_apply]; dsimp only; rw [hψ]; split_ifs <;> rfl
  have hblk_fib : ∀ D (hD : dbEmptyTotalExcept xStar D) (r : Fin (qD + 1)) rec τ
      (hpr : readMixedPrefix? (Nat.le_of_lt_succ r.isLt) rec = some τ)
      (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
      (φ : QState (MultiReg (xiphosQDom T) (fun _ => m) W)),
      (∀ a b s, ψ (a, b, (s, rec), D) = if a = xStar ∧ b = 0#m then φ s else 0) →
      ∀ n (hn : n ≤ (B.sched r).length) a b s,
        mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
          r n hn ψ (a, b, (s, rec), D) =
        if a = xStar ∧ b = 0#m then
          runBlockOpAux (tblOf (progTableOfDB xStar rStar D)) (B.sched r) (B.blockUnitaries r τ) n hn φ s
        else 0 := by
    intro D hD r rec τ hpr ψ φ hψ n; induction n with
    | zero =>
      intro _ a b s
      change (mixedCtrlBlockUnitary B r ⟨0, _⟩ (WithLp.toLp 2 fun p => ψ (a, b, p, D))) (s, rec) = _
      simp only [mixedCtrlBlockUnitary, ctrlFiberOp_apply, hpr, runBlockOpAux]
      have hfib : (WithLp.toLp 2 fun s' => ψ (a, b, (s', rec), D)) =
          if a = xStar ∧ b = 0#m then φ else 0 := by ext s'; rw [hψ]; split_ifs <;> simp
      rw [hfib]; split_ifs <;> simp
    | succ n ih =>
      intro hn a b s
      change (mixedCtrlBlockUnitary B r ⟨n + 1, _⟩ (WithLp.toLp 2 fun p =>
        mixedOracleStep2 xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) (B.sched r)[n]
          (mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
            r n (Nat.le_of_succ_le hn) ψ) (a, b, p, D))) (s, rec) = _
      simp only [mixedCtrlBlockUnitary, ctrlFiberOp_apply, hpr, runBlockOpAux, LinearMap.comp_apply]
      have hfib : (WithLp.toLp 2 fun s' =>
          mixedOracleStep2 xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn) (B.sched r)[n]
            (mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
              r n (Nat.le_of_succ_le hn) ψ) (a, b, (s', rec), D)) =
          if a = xStar ∧ b = 0#m then
            multiXorOracle (B.sched r)[n] (tblOf (progTableOfDB xStar rStar D) (B.sched r)[n])
              (runBlockOpAux (tblOf (progTableOfDB xStar rStar D)) (B.sched r) (B.blockUnitaries r τ)
                n (Nat.le_of_succ_le hn) φ)
          else 0 := by
        ext s'
        rw [hstep_fib D hD _ rec _ _ (ih (Nat.le_of_succ_le hn)) a b s']
        split_ifs <;> simp
      rw [hfib]; split_ifs <;> simp
  have htot_fib : ∀ D (hD : dbEmptyTotalExcept xStar D) (r : ℕ) (hr : r ≤ qD),
      let H := progTableOfDB xStar rStar D
      let O_dec : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ q => respH q H
      (∀ (qs : Fin r → DecapQuery T) a b s,
        mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
          (implRecUnitary A pv respD)
          (decompExceptLift m xStar (mixedInitState B .H_FO xStar)) r hr
          (a, b, (s, partialMixedRecord (realizeTranscript hr O_dec qs)), D) =
        if a = xStar ∧ b = 0#m then
          (c0 : ℂ) * branchStateAux B (tblOf H) O_dec r hr qs s
        else 0) ∧
      (∀ rec, (¬ ∃ qs : Fin r → DecapQuery T, rec = partialMixedRecord (realizeTranscript hr O_dec qs)) →
        ∀ a b s, mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
          (implRecUnitary A pv respD)
          (decompExceptLift m xStar (mixedInitState B .H_FO xStar)) r hr (a, b, (s, rec), D) = 0) := by
    intro D hD r; induction r with
    | zero =>
      intro hr; refine ⟨fun qs a b s => ?_, fun rec hnot a b s => ?_⟩
      · have hrec0 : partialMixedRecord (realizeTranscript hr (fun _ q => respH q (progTableOfDB xStar rStar D)) qs) =
            (fun (_ : Fin qD) => none) := funext fun (j : Fin qD) => by simp [partialMixedRecord]
        rw [hrec0]
        have h := hblk_fib D hD ⟨0, Nat.zero_lt_succ qD⟩ (fun _ => none)
          (realizeTranscript hr _ qs) (by rw [← hrec0]; exact readMixedPrefix_partialMixedRecord hr _)
          _ ((c0 : ℂ) • B.initState)
          (fun a' b' s' => by rw [hinit_apply, ite_eq_left hD]; simp) _ (le_refl _) a b s
        have ht0 : realizeTranscript hr (fun _ q => respH q (progTableOfDB xStar rStar D)) qs = Fin.elim0 :=
          funext fun i => i.elim0
        rw [ht0] at h
        simpa [mixedStateAtAux2, branchStateAux, runBlockOp, map_smul] using h
      · exact hblk_zero D _ rec _ (fun a' b' s' => by
          rw [hinit_apply, ite_eq_left hD]
          have hne : rec ≠ (fun _ => none) := fun h => hnot ⟨Fin.elim0, by
            funext j; simp [h, partialMixedRecord]⟩
          by_cases hanc : a' = xStar ∧ b' = 0#m <;> simp [hanc, hne]) _ _ a b s
    | succ r ih =>
      intro hr
      obtain ⟨ih_eq, ih_zero⟩ := ih (Nat.le_of_succ_le hr)
      set H := progTableOfDB xStar rStar D
      set O_dec : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ q => respH q H
      refine ⟨fun qs a b s => ?_, fun rec hnot a b s => ?_⟩
      · set qsPrev : Fin r → DecapQuery T := fun i => qs i.castSucc
        set qLast := qs ⟨r, Nat.lt_succ_self r⟩
        set recCur := partialMixedRecord (realizeTranscript hr O_dec qs)
        set recPrev := partialMixedRecord (realizeTranscript (Nat.le_of_succ_le hr) O_dec qsPrev)
        have hstep_rec : ∀ a' b' s',
            (implRecUnitary A pv respD ⟨r, hr⟩
              (mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar rStar) (stdHssXorOpOpt ssFn)
                (implRecUnitary A pv respD)
                (decompExceptLift m xStar (mixedInitState B .H_FO xStar)) r (Nat.le_of_succ_le hr)))
              (a', b', (s', recCur), D) =
            if a' = xStar ∧ b' = 0#m then
              (c0 : ℂ) * (if B.queryExtract ⟨r, hr⟩ s' = qLast then
                branchStateAux B (tblOf H) O_dec r (Nat.le_of_succ_le hr) qsPrev s' else 0)
            else 0 := fun a' b' s' => by
          change mixedStateAtAux2 _ _ _ _ _ _ _ _ r _
            (a', b', (s', Function.update recCur ⟨r, hr⟩
              (swapVal none (some (B.queryExtract ⟨r, hr⟩ s', respD (B.queryExtract ⟨r, hr⟩ s') D))
                (recCur ⟨r, hr⟩))), D) = _
          rw [hresp_eq D hD]
          have hcur_r : recCur ⟨r, hr⟩ = some (qLast, O_dec ⟨r, hr⟩ qLast) := by
            simp [recCur, partialMixedRecord, realizeTranscript, qLast]
          by_cases hq : B.queryExtract ⟨r, hr⟩ s' = qLast
          · rw [hq, hcur_r, swapVal_right]
            have hupd : Function.update recCur ⟨r, hr⟩ none = recPrev := funext fun j => by
              by_cases hj : j = ⟨r, hr⟩
              · subst hj; simp [recPrev, partialMixedRecord]
              · rw [Function.update_of_ne hj]
                have hne : j.val ≠ r := fun e => hj (Fin.ext e)
                by_cases hlt : j.val < r
                · simp [recCur, recPrev, partialMixedRecord, realizeTranscript, qsPrev, hlt,
                    Nat.lt_succ_of_lt hlt]
                · have hnotlt : ¬ j.val < r + 1 := by omega
                  simp [recCur, recPrev, partialMixedRecord, hlt, hnotlt]
            rw [hupd, ih_eq qsPrev a' b' s']
            by_cases hanc : a' = xStar ∧ b' = 0#m <;> simp [hanc]
          · have hnot' : ¬ ∃ qsP : Fin r → DecapQuery T,
                Function.update recCur ⟨r, hr⟩
                  (swapVal none (some (B.queryExtract ⟨r, hr⟩ s', O_dec ⟨r, hr⟩ (B.queryExtract ⟨r, hr⟩ s')))
                    (recCur ⟨r, hr⟩)) =
                partialMixedRecord (realizeTranscript (Nat.le_of_succ_le hr) O_dec qsP) := by
              rintro ⟨qsP, hP⟩
              have hval := congrFun hP ⟨r, hr⟩
              simp only [Function.update_self, partialMixedRecord, Nat.lt_irrefl, ↓reduceDIte, hcur_r] at hval
              have hsw := Equiv.swap_apply_of_ne_of_ne
                (by simp : some (qLast, O_dec ⟨r, hr⟩ qLast) ≠ none)
                (fun h => hq (Prod.mk.inj (Option.some.inj h)).1.symm :
                  some (qLast, O_dec ⟨r, hr⟩ qLast) ≠
                    some (B.queryExtract ⟨r, hr⟩ s', O_dec ⟨r, hr⟩ (B.queryExtract ⟨r, hr⟩ s')))
              change swapVal none _ (some (qLast, O_dec ⟨r, hr⟩ qLast)) = _ at hval
              rw [show swapVal none (some (B.queryExtract ⟨r, hr⟩ s', O_dec ⟨r, hr⟩ (B.queryExtract ⟨r, hr⟩ s')))
                  (some (qLast, O_dec ⟨r, hr⟩ qLast)) =
                  some (qLast, O_dec ⟨r, hr⟩ qLast) from hsw] at hval; cases hval
            rw [ih_zero _ hnot' a' b' s']
            by_cases hanc : a' = xStar ∧ b' = 0#m <;> simp [hanc, hq]
        have h := hblk_fib D hD ⟨r + 1, Nat.lt_succ_of_le hr⟩ recCur
          (realizeTranscript hr O_dec qs) (readMixedPrefix_partialMixedRecord hr _)
          _ ((c0 : ℂ) • coordProj {s'' | B.queryExtract ⟨r, hr⟩ s'' = qLast}
            (branchStateAux B (tblOf H) O_dec r (Nat.le_of_succ_le hr) qsPrev))
          (fun a' b' s' => by
            have := hstep_rec a' b' s'
            by_cases hanc : a' = xStar ∧ b' = 0#m
            · simp only [hanc, and_self, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
                coordProj_apply, Set.mem_ofPred_eq] at this ⊢
              exact this
            · simp only [hanc, ↓reduceIte] at this ⊢; exact this) _ (le_refl _) a b s
        dsimp only [mixedStateAtAux2, branchStateAux, runBlockOp]
        rw [h]; split_ifs
        · rw [map_smul]; rfl
        · rfl
      · exact hblk_zero D _ rec _ (fun a' b' s' => by
          change mixedStateAtAux2 _ _ _ _ _ _ _ _ r _
            (a', b', (s', Function.update rec ⟨r, hr⟩
              (swapVal none (some (B.queryExtract ⟨r, hr⟩ s', respD (B.queryExtract ⟨r, hr⟩ s') D))
                (rec ⟨r, hr⟩))), D) = 0
          rw [hresp_eq D hD]
          refine ih_zero _ (fun ⟨qsPrev, hprev⟩ => ?_) a' b' s'
          have hslot : swapVal none
              (some (B.queryExtract ⟨r, hr⟩ s', O_dec ⟨r, hr⟩ (B.queryExtract ⟨r, hr⟩ s')))
              (rec ⟨r, hr⟩) = none := by
            simpa [Function.update_self, partialMixedRecord] using congrFun hprev ⟨r, hr⟩
          have hrec_r : rec ⟨r, hr⟩ =
              some (B.queryExtract ⟨r, hr⟩ s', O_dec ⟨r, hr⟩ (B.queryExtract ⟨r, hr⟩ s')) := by
            have := congrArg (swapVal none
              (some (B.queryExtract ⟨r, hr⟩ s', O_dec ⟨r, hr⟩ (B.queryExtract ⟨r, hr⟩ s')))) hslot
            rwa [swapVal_involutive, swapVal_left] at this
          exact hnot ⟨snocFin qsPrev (B.queryExtract ⟨r, hr⟩ s'), funext fun j => by
            by_cases hj : j = ⟨r, hr⟩
            · subst hj; simp [partialMixedRecord, realizeTranscript, snocFin, hrec_r, O_dec]
            · have h1 := congrFun hprev j; rw [Function.update_of_ne hj] at h1
              have hne : j.val ≠ r := fun e => hj (Fin.ext e)
              rw [h1]; by_cases hlt : j.val < r <;> simp [partialMixedRecord, realizeTranscript,
                snocFin, hlt, show j.val < r + 1 ↔ j.val < r by omega, O_dec]⟩) _ _ a b s
  -- Sum squared norms over `D`
  have hcard_eq : Fintype.card {H : LiveFoTbl T m // H xStar = rStar} =
      Fintype.card ({x' : T.Msg × T.PkHash // x' ≠ xStar} → BitVec m) :=
    (Fintype.card_congr (tableCondEquiv (T.Msg × T.PkHash) m xStar rStar)).symm
  have hcard_pos : (0 : ℝ) < Fintype.card {H : LiveFoTbl T m // H xStar = rStar} := by
    rw [hcard_eq, Fintype.card_fun, card_bitVec]; positivity
  rw [show (∑ H : LiveFoTbl T m,
        interactiveProb (A.toInteractiveQAlg pv) (tblOf (programAt xStar rStar H))
          (fun _ q => respH q (programAt xStar rStar H))) / (Fintype.card (LiveFoTbl T m) : ℝ) =
      (∑ H : {H : LiveFoTbl T m // H xStar = rStar},
        interactiveProb B (tblOf H.1) (fun _ q => respH q H.1)) /
        (Fintype.card {H : LiveFoTbl T m // H xStar = rStar} : ℝ) from
      avg_programAt_eq_avg_conditioned xStar rStar fun H =>
        interactiveProb B (tblOf H) (fun _ q => respH q H)]
  set P := liftRight2 (A := T.Msg × T.PkHash) (B := BitVec m) (mixedPurifiedOutProj B)
  unfold measProb; rw [QState.norm_sq_eq]
  have houter : ∀ F : ImplBasis T m qD W → ℝ,
      ∑ t, F t = ∑ D, ∑ a, ∑ b, ∑ rec, ∑ s, F (a, b, (s, rec), D) := fun F => by
    let e : ImplBasis T m qD W ≃
      DB (T.Msg × T.PkHash) m × (T.Msg × T.PkHash) × BitVec m ×
        (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) ×
        MultiReg (xiphosQDom T) (fun _ => m) W :=
      ⟨fun ⟨a, b, (s, rec), D⟩ => (D, a, b, rec, s),
       fun ⟨D, a, b, rec, s⟩ => (a, b, (s, rec), D),
       fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _, _, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun p => F (p.2.1, p.2.2.1, (p.2.2.2.2, p.2.2.2.1), p.1))
      fun ⟨_, _, ⟨_, _⟩, _⟩ => rfl]
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun D _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
  rw [houter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (dbEmptyTotalExcept xStar)]
  have hfilt0 : ∑ D ∈ Finset.univ.filter (fun D => ¬ dbEmptyTotalExcept xStar D),
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖implCompOutProj A pv ψstd (a, b, (s, rec), D)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [implCompOutProj, liftAdvOp_apply]
        have hz : (WithLp.toLp 2 fun s : (T.Msg × T.PkHash) × BitVec m ×
            MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD =>
            ψstd.ofLp (s.1, s.2.1, s.2.2, D)) = 0 := by
          ext ⟨_, _, ⟨_, _⟩⟩; exact hntot qD (le_refl qD) D (Finset.mem_filter.mp hD).2 _ _ _ _
        rw [hz, map_zero]; simp
  rw [hfilt0, add_zero, show (∑ D ∈ Finset.univ.filter (dbEmptyTotalExcept xStar),
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖implCompOutProj A pv ψstd (a, b, (s, rec), D)‖ ^ 2) =
    ∑ H : {H : LiveFoTbl T m // H xStar = rStar},
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖implCompOutProj A pv ψstd (a, b, (s, rec), progDbOfTable xStar H.1)‖ ^ 2 from
    (Finset.sum_bij (fun (H : {H : LiveFoTbl T m // H xStar = rStar}) _ => progDbOfTable xStar H.1)
      (fun H _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, dbEmptyTotalExcept_progDbOfTable xStar H.1⟩)
      (fun H₁ _ H₂ _ hEq => Subtype.ext <| funext fun x => by
        by_cases hx : x = xStar <;> [subst hx; skip]
        · exact H₁.2.trans H₂.2.symm
        · simpa [progDbOfTable, hx] using congrFun hEq x)
      (fun D hD => by
        have hDt := (Finset.mem_filter.mp hD).2
        refine ⟨⟨progTableOfDB xStar rStar D, progTableOfDB_self xStar rStar D⟩, Finset.mem_univ _,
          funext fun x => ?_⟩
        by_cases hx : x = xStar <;> [subst hx; skip]
        · simp [progDbOfTable, hDt.1]
        · simp only [progDbOfTable, progTableOfDB, hx, ↓reduceIte]
          cases hDx : D x with | none => have := hDt.2 x hx; simp [hDx] at this | some _ => rfl)
      fun _ _ => rfl).symm]
  have hterm : ∀ H : {H : LiveFoTbl T m // H xStar = rStar},
      ∑ a, ∑ b, ∑ rec, ∑ s, ‖implCompOutProj A pv ψstd (a, b, (s, rec), progDbOfTable xStar H.1)‖ ^ 2 =
        interactiveProb B (tblOf H.1) (fun _ q => respH q H.1) /
          (Fintype.card {H : LiveFoTbl T m // H xStar = rStar} : ℝ) := by
    intro H; set D := progDbOfTable xStar H.1
    have htable : progTableOfDB xStar rStar D = H.1 := by
      rw [progTableOfDB_progDbOfTable]
      exact funext fun x => by by_cases hx : x = xStar <;> [subst hx; skip] <;> simp [H.2, *]
    obtain ⟨h_eq, h_zero⟩ := htot_fib D (dbEmptyTotalExcept_progDbOfTable xStar H.1) qD (le_refl qD)
    simp only [htable] at h_eq h_zero
    set O_dec : Fin qD → DecapQuery T → U12Outcome T.Note := fun _ q => respH q H.1
    have hz_bad : ∀ a b, (a ≠ xStar ∨ b ≠ 0#m) →
        ∑ rec, ∑ s, ‖implCompOutProj A pv ψstd (a, b, (s, rec), D)‖ ^ 2 = 0 := fun a b hbad =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        rw [implCompOutProj, liftAdvOp_apply]
        have hv : (WithLp.toLp 2 fun p => ψstd (a, b, p, D)) = 0 := by
          ext ⟨s', rec'⟩; change ψstd (a, b, (s', rec'), D) = 0
          by_cases hrec : ∃ qs : Fin qD → DecapQuery T,
              rec' = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)
          · rcases hrec with ⟨qs, rfl⟩
            exact (h_eq qs a b s').trans (ite_eq_right fun h => hbad.elim (· h.1) (· h.2))
          · exact h_zero rec' hrec a b s'
        change ‖mixedPurifiedOutProj B (WithLp.toLp 2 fun p => ψstd (a, b, p, D)) _‖ ^ 2 = 0
        rw [hv, map_zero]; simp
    have hrest0 : ∑ rec ∈ Finset.univ.filter (fun rec =>
        ¬ ∃ qs : Fin qD → DecapQuery T, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
        ∑ s, ‖implCompOutProj A pv ψstd (xStar, 0#m, (s, rec), D)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun rec hrec => Finset.sum_eq_zero fun s _ => by
        rw [implCompOutProj, liftAdvOp_apply]; change ‖mixedPurifiedOutProj B
          (WithLp.toLp 2 fun p => ψstd (xStar, 0#m, p, D)) (s, rec)‖ ^ 2 = 0
        have hv : (WithLp.toLp 2 fun s' => ψstd (xStar, 0#m, (s', rec), D)) = 0 := by
          ext s'; exact h_zero rec (Finset.mem_filter.mp hrec).2 xStar (0#m) s'
        simp [mixedPurifiedOutProj, ctrlFiberOp_apply, hv]
    rw [Finset.sum_eq_single xStar (fun a _ ha => Finset.sum_eq_zero fun b _ => hz_bad a b (Or.inl ha)) (by simp),
      Finset.sum_eq_single (0#m) (fun b _ hb => hz_bad xStar b (Or.inr hb)) (by simp),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun rec => ∃ qs : Fin qD → DecapQuery T, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
      hrest0, add_zero]
    have hsum_qs : ∑ rec ∈ Finset.univ.filter (fun rec =>
        ∃ qs : Fin qD → DecapQuery T, rec = partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)),
        ∑ s, ‖implCompOutProj A pv ψstd (xStar, 0#m, (s, rec), D)‖ ^ 2 =
      ∑ qs : Fin qD → DecapQuery T, c0 ^ 2 * measProb (B.outProj (realizeTranscript (le_refl qD) O_dec qs))
        (runInteractiveQAlg B (tblOf H.1) O_dec qs) := by
      symm; refine Finset.sum_bij (fun qs _ => partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))
        (fun qs _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, qs, rfl⟩)
        (fun _ _ _ _ heq => funext fun k =>
          (by simpa [partialMixedRecord, realizeTranscript, k.isLt] using congrFun heq k : _ ∧ _).1)
        (fun _ hrec => by rcases (Finset.mem_filter.mp hrec).2 with ⟨qs, rfl⟩; exact ⟨qs, Finset.mem_univ _, rfl⟩)
        fun qs _ => ?_
      dsimp only [measProb, runInteractiveQAlg]; rw [QState.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [implCompOutProj, liftAdvOp_apply]
      have hv : (WithLp.toLp 2 fun s' => ψstd (xStar, 0#m, (s',
          partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs)), D)) =
        (c0 : ℂ) • branchStateAux B (tblOf H.1) O_dec qD (le_refl qD) qs := by
        ext s'; have h := h_eq qs xStar (0#m) s'; simp only [and_self, ↓reduceIte] at h; exact h
      change _ = ‖mixedPurifiedOutProj B (WithLp.toLp 2 fun p => ψstd (xStar, 0#m, p, D))
        (s, partialMixedRecord (realizeTranscript (le_refl qD) O_dec qs))‖ ^ 2
      have hpr := readMixedPrefix_partialMixedRecord (qD := qD) (le_refl qD)
        (realizeTranscript (le_refl qD) O_dec qs)
      simp only [mixedPurifiedOutProj, ctrlFiberOp_apply, hpr, hv, map_smul, PiLp.smul_apply,
        smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < c0)]
    rw [hsum_qs, ← Finset.mul_sum, show c0 ^ 2 = (Fintype.card {H : LiveFoTbl T m // H xStar = rStar} : ℝ)⁻¹ by
      dsimp only [c0]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity), hcard_eq, one_div],
      inv_mul_eq_div]; rfl
  simp_rw [hterm, ← Finset.sum_div]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] in
/-- **Exact equivalence `G1e' = G1f_real` (zero error):** compressing `H_FO` leaves the game
probability completely unchanged. -/
private theorem probImplG1eNoXStar_eq_compReal (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    probImplG1eNoXStar cfg A b = probImplCompReal cfg A b := by
  have hcard_fo : ∀ (inst : Fintype (T.Msg × T.PkHash → BitVec m)),
      (@Fintype.card (T.Msg × T.PkHash → BitVec m) inst : ℝ) =
      (Fintype.card (LiveFoTbl T m) : ℝ) := fun inst => by
    exact_mod_cast (@Fintype.card_eq _ _ inst _).mpr ⟨Equiv.refl _⟩
  unfold probImplG1eNoXStar probImplCompReal honestFullAvg avgCtPkFo
  congr 1; funext smp
  rw [hcard_fo _]
  conv_lhs => arg 2; rw [mul_comm]
  have hcard_ct : ∀ (i₁ i₂ : Fintype (T.Ct → BitVec m)),
      (@Fintype.card _ i₁ : ℝ) = (@Fintype.card _ i₂ : ℝ) := fun i₁ i₂ => by
    exact_mod_cast (@Fintype.card_eq _ _ i₁ i₂).mpr ⟨Equiv.refl _⟩
  have hcard_pk : ∀ (i₁ i₂ : Fintype (T.Pk → BitVec m)),
      (@Fintype.card _ i₁ : ℝ) = (@Fintype.card _ i₂ : ℝ) := fun i₁ i₂ => by
    exact_mod_cast (@Fintype.card_eq _ _ i₁ i₂).mpr ⟨Equiv.refl _⟩
  rw [← div_div, Finset.sum_div]
  refine congrArg₂ (· / ·) (Finset.sum_congr (by ext; simp) fun hCt _ => ?_)
    (congrArg₂ (· * ·) (hcard_ct _ _) (hcard_pk _ _))
  rw [Finset.sum_div]
  refine Finset.sum_congr (by ext; simp) fun hPk _ => ?_
  by_cases hnc : pkHashNoColl cfg smp hPk
  · simp only [hnc, ↓reduceIte]
    rw [← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
    refine congrArg₂ (· / ·) (Finset.sum_congr (by ext; simp) fun hQ _ => ?_) (hcard_ct _ _)
    let pv := honestView cfg smp b
    let xStar := smp.challengeFoKey cfg hPk
    let qStar := smp.challengeQuery cfg b
    let pubKeys := fun j => (smp.pubKeys cfg j).2
    let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
    let H_rest := implOtherTables cfg smp hCt hPk hQ
    let ssFn := ssFnRealOpt cfg smp hCt hPk hQ
    let ssTbl (H : LiveFoTbl T m) := programAt (smp.challengeSsKey cfg hCt) smp.ssStarBits
      (hSsOfQ cfg smp hCt hPk H smp.hSs hQ)
    let respD := decapRespReal cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg)
    let respH q (H : LiveFoTbl T m) := decapU12CtStarValidNoXStarOracle cfg smp qStar hQ hPk H (smp.programHKdf cfg) q
    have hdep : ∀ D D' p, (∀ j : Fin M, D' (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) =
        D (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2))) → ssFn D' p = ssFn D p := by
      intro D D' p h; dsimp only [ssFn, ssFnRealOpt]
      by_cases hp : p = smp.challengeSsKey cfg hCt
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        have hidx : firstGoodPublishedIdxOpt cfg smp hCt hPk xStar D' p.1 p.2 =
            firstGoodPublishedIdxOpt cfg smp hCt hPk xStar D p.1 p.2 := by
          unfold firstGoodPublishedIdxOpt
          refine congrArg (fun q => (List.finRange M).find? q) (funext fun j => ?_)
          dsimp only; rw [h j]
        rw [hidx]
        cases firstGoodPublishedIdxOpt cfg smp hCt hPk xStar D p.1 p.2 with
        | none => rfl
        | some j => dsimp only; rw [h j]
    have hss_eq : ∀ D, dbEmptyTotalExcept xStar D → ssFn D = ssTbl (progTableOfDB xStar smp.rStarBits D) := by
      intro D hDt; funext p; dsimp only [ssFn, ssFnRealOpt, ssTbl]
      by_cases hp : p = smp.challengeSsKey cfg hCt
      · simp [hp]
      · rw [ite_eq_right hp, programAt_ne hp]
        have hpred : ∀ j : Fin M,
            (let pkJ := (smp.pubKeys cfg j).2
             let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
             if foKey = xStar then false
             else match D foKey with
             | none => false
             | some rB =>
               let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
               decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2)) =
            decide (cfg.alg.pkeDecrypt smp.secretVec
              (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk (progTableOfDB xStar smp.rStarBits D) j p.1) = p.1 ∧
              cfg.codec.toCtHashEquiv (hCt (pubCtAt cfg (fun i => (smp.pubKeys cfg i).2) hPk
                (progTableOfDB xStar smp.rStarBits D) j p.1)) = p.2) := by
          intro j; dsimp only [pubCtAt]
          by_cases hfo : (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
          · have hm : p.1 = smp.mStar := congrArg Prod.fst hfo
            have hj : j = cfg.challengeIdx := hnc (congrArg Prod.snd hfo)
            subst hj
            have hct_s : cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv
                (progTableOfDB xStar smp.rStarBits D
                  (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg cfg.challengeIdx).2))))
                (smp.pubKeys cfg cfg.challengeIdx).2 p.1 = smp.challengeCt cfg := by
              rw [hfo, progTableOfDB_self, hm]; rfl
            simp only [hfo, ↓reduceIte]; symm; rw [decide_eq_false_iff_not]
            rintro ⟨_, hch⟩
            have hch' : cfg.codec.toCtHashEquiv (hCt (smp.challengeCt cfg)) = p.2 := by
              rw [← hct_s, hfo]; exact hch
            exact hp (Prod.ext hm hch'.symm)
          · rw [ite_eq_right hfo]
            cases hDx : D (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
            | none => have := hDt.2 _ hfo; simp [hDx] at this
            | some rB => simp only [progTableOfDB, hfo, ↓reduceIte, hDx, Option.getD_some]
        have hidx : firstGoodPublishedIdxOpt cfg smp hCt hPk xStar D p.1 p.2 =
            firstGoodPublishedIdx cfg smp hCt hPk (progTableOfDB xStar smp.rStarBits D) p.1 p.2 := by
          unfold firstGoodPublishedIdxOpt firstGoodPublishedIdx
          exact congrArg (fun q => (List.finRange M).find? q) (funext fun j => by
            dsimp only; convert hpred j)
        rw [hidx]
        cases hf : firstGoodPublishedIdx cfg smp hCt hPk (progTableOfDB xStar smp.rStarBits D) p.1 p.2 with
        | none => rw [hSsOfQ_of_none _ _ _ _ _ _ _ hf]
        | some j =>
          rw [hSsOfQ_of_some _ _ _ _ _ _ _ hf]
          have hfo_ne : (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) ≠ xStar := by
            intro he
            have hspec := List.find?_some (p := fun j =>
              let pkJ := (smp.pubKeys cfg j).2
              let foKey := (p.1, cfg.codec.toPkHashEquiv (hPk pkJ))
              if foKey = xStar then false
              else match D foKey with
              | none => false
              | some rB =>
                let ctJ := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rB) pkJ p.1
                decide (cfg.alg.pkeDecrypt smp.secretVec ctJ = p.1 ∧ cfg.codec.toCtHashEquiv (hCt ctJ) = p.2))
              (by
                have hopt : firstGoodPublishedIdxOpt cfg smp hCt hPk xStar D p.1 p.2 = some j := by
                  rw [hidx, hf]
                unfold firstGoodPublishedIdxOpt at hopt
                exact (congrArg (fun q => (List.finRange M).find? q)
                  (funext fun _ => by dsimp only; convert rfl)).trans hopt)
            simp [he] at hspec
          cases hDx : D (p.1, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
          | none => have := hDt.2 _ hfo_ne; simp [hDx] at this
          | some rB => simp [pubCtAt, progTableOfDB, hfo_ne, hDx]
    have hresp_eq : ∀ D, dbEmptyTotalExcept xStar D → ∀ q, respD q D = respH q (progTableOfDB xStar smp.rStarBits D) := by
      intro D hDt q; dsimp only [respD, decapRespReal, respH, decapU12CtStarValidNoXStarOracle]
      by_cases hct : q.ctX = qStar.ctX
      · rw [ite_eq_left hct, ite_eq_left hct]
      · rw [ite_eq_right hct, ite_eq_right hct]; dsimp only [nonCtStarInfo]; rw [ite_eq_right hct]
        cases cfg.alg.aeadDecrypt _ q.aeadCt with
        | none => rfl
        | some pt =>
          dsimp only
          cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
          | none => rfl
          | some j =>
            dsimp only
            by_cases hfo : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
            · rw [ite_eq_left hfo, ite_eq_left hfo]
            · rw [ite_eq_right hfo, ite_eq_right hfo]
              cases hDx : D (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                  cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) with
              | none => have := hDt.2 _ hfo; simp [hDx] at this
              | some rB => simp [progTableOfDB, hfo, hDx]
    have hdec_state : ∀ r (hr : r ≤ qD),
        decompExceptLift m xStar (mixedStateAtAux2 A pv xStar H_rest (progCompO m xStar smp.rStarBits)
          (implCompHssStepOpt cfg pubKeys hPk (some xStar) ssFn)
          (implDecapRealOp cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg) A pv)
          (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) r hr) =
        mixedStateAtAux2 A pv xStar H_rest (stdOProg m xStar smp.rStarBits) (stdHssXorOpOpt ssFn)
          (implRecUnitary A pv respD)
          (decompExceptLift m xStar (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar)) r hr := by
      have hblk : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length) φ,
          decompExceptLift m xStar (mixedBlockOpAux2 A pv xStar H_rest (progCompO m xStar smp.rStarBits)
            (implCompHssStepOpt cfg pubKeys hPk (some xStar) ssFn) r n hn φ) =
          mixedBlockOpAux2 A pv xStar H_rest (stdOProg m xStar smp.rStarBits) (stdHssXorOpOpt ssFn)
            r n hn (decompExceptLift m xStar φ) := by
        intro r n; induction n with
        | zero =>
          intro _ φ; exact liftAdvOp_comm_decompExceptLift m xStar _ φ
        | succ n ih =>
          intro hn φ
          simp only [mixedBlockOpAux2, LinearMap.comp_apply]
          rw [liftAdvOp_comm_decompExceptLift]
          congr 1
          unfold mixedOracleStep2
          by_cases hj : ((A.toInteractiveQAlg pv).sched r)[n] = .H_FO
          · simp only [hj, ↓reduceDIte, LinearMap.comp_apply]
            rw [liftAdvOp_comm_decompExceptLift, decompExceptLift_progCompO,
              liftAdvOp_comm_decompExceptLift, ih (Nat.le_of_succ_le hn)]
          · by_cases hs : ((A.toInteractiveQAlg pv).sched r)[n] = .H_ss
            · have hne : (XiphosOracleId.H_ss : XiphosOracleId) ≠ .H_FO := by decide
              simp only [hs, hne, ↓reduceDIte, ↓reduceIte]
              rw [decompExceptLift_implCompHssStepOpt cfg smp hPk hnc xStar ssFn hdep,
                ih (Nat.le_of_succ_le hn)]
            · simp only [hj, hs, ↓reduceDIte, ↓reduceIte]
              rw [liftAdvOp_comm_decompExceptLift, ih (Nat.le_of_succ_le hn)]
      intro r; induction r with
      | zero => intro hr; exact hblk _ _ _ _
      | succ r ih =>
        intro hr; dsimp only [mixedStateAtAux2]
        rw [hblk, decompExceptLift_implDecapRealOp, ih (Nat.le_of_succ_le hr)]
    unfold measProb implCompOutProj
    rw [← (decompExceptLift_isUnitary m xStar).norm_sq_eq, liftAdvOp_comm_decompExceptLift]
    have hrun := hdec_state qD (le_refl qD)
    dsimp only [implCompRealState]
    rw [hrun]
    let tblOf (H : LiveFoTbl T m) : MultiTables XiphosOracleId (xiphosQDom T) (fun _ => m)
      | .H_div => smp.hDiv
      | .H_ct => hCt
      | .H_ss => ssTbl H
      | .H_fb => smp.hFb
      | .H_pk => hPk
      | .H_FO => H
      | .H_KDF => smp.programHKdf cfg
    have heq := mixed2_std_equiv_uniform A pv xStar smp.rStarBits H_rest ssFn ssTbl respD respH
      hss_eq hresp_eq tblOf (fun H => by
        funext j; cases j <;> simp [H_rest, implOtherTables, dropOracle, implG1cTables, tblOf, ssTbl])
    symm; refine heq.trans ?_
    congr 1; refine Finset.sum_congr (by ext; simp) fun H _ => ?_
    have htbl_eq : tblOf (programAt xStar smp.rStarBits H) = implG1cTables cfg smp hCt hPk H hQ := by
      funext j; cases j <;> simp [tblOf, implG1cTables, ssTbl, xStar, HonestSample.programHFO] <;> convert rfl
    have hresp_prog : (fun (_ : Fin qD) q => respH q (programAt xStar smp.rStarBits H)) =
        fun _ => decapU12CtStarValidNoXStarOracle cfg smp qStar hQ hPk H (smp.programHKdf cfg) := by
      funext _ q; dsimp only [respH, decapU12CtStarValidNoXStarOracle]
      by_cases hct : q.ctX = qStar.ctX
      · simp [hct]
      · simp only [hct, ↓reduceIte]
        cases cfg.alg.aeadDecrypt _ q.aeadCt with
        | none => rfl
        | some pt =>
          dsimp only
          cases findPublishedDivIdx cfg (cfg.alg.extractDiv pt) with
          | none => rfl
          | some j =>
            dsimp only
            by_cases hfo : (cfg.alg.pkeDecrypt smp.secretVec q.ctX,
                cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2)) = xStar
            · simp [hfo, xStar]
            · simp [hfo, xStar]
    rw [htbl_eq, hresp_prog]
    exact (fun (i₁ i₂ : Fintype (LiveFoTbl T m)) =>
      congrArg (Nat.cast : ℕ → ℝ) ((@Fintype.card_eq _ _ i₁ i₂).mpr ⟨Equiv.refl _⟩)) _ _
  · simp [hnc]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- The initial mixed compressed state `mixedInitState` has unit `ℓ²` norm. -/
theorem norm_mixedInitState_ihq (B : InteractiveQAlg XiphosOracleId (xiphosQDom T)
    (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) (xStar : xiphosQDom T .H_FO) :
    ‖mixedInitState (m := m) B .H_FO xStar‖ = 1 := by
  have hsq : ‖mixedInitState (m := m) B .H_FO xStar‖ ^ 2 = 1 := by
    rw [QState.norm_sq_eq]
    have hsum : ∑ s : (xiphosQDom T .H_FO) × BitVec m ×
        MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD,
        ∑ D : DB (xiphosQDom T .H_FO) m,
          ‖mixedInitState (m := m) B .H_FO xStar (s.1, s.2.1, s.2.2, D)‖ ^ 2 =
      ∑ s : (xiphosQDom T .H_FO) × BitVec m ×
        MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD,
        ‖(ancillaEmbed xStar 0#m (mixedPurifiedInit B)) s‖ ^ 2 :=
      Finset.sum_congr rfl fun s _ => by
        rw [Finset.sum_eq_single (emptyDB (xiphosQDom T .H_FO) m)]
        · simp [mixedInitState, tensorDB_apply, QState.basis, ancillaEmbed]
        · intro D _ hne
          simp [mixedInitState, tensorDB_apply, QState.basis, hne.symm]
        · simp
    let e : ((xiphosQDom T .H_FO) × BitVec m ×
        MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD ×
        DB (xiphosQDom T .H_FO) m) ≃
      ((xiphosQDom T .H_FO) × BitVec m ×
        MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) ×
        DB (xiphosQDom T .H_FO) m :=
      ⟨fun ⟨a, b, r, D⟩ => ((a, b, r), D), fun ⟨⟨a, b, r⟩, D⟩ => (a, b, r, D),
       fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e _ (fun p => ‖mixedInitState (m := m) B .H_FO xStar (p.1.1, p.1.2.1, p.1.2.2, p.2)‖ ^ 2)
      (fun ⟨_, _, _, _⟩ => rfl), Fintype.sum_prod_type, hsum, ← QState.norm_sq_eq,
      norm_ancillaEmbed, norm_mixedPurifiedInit, one_pow]
  nlinarith [norm_nonneg (mixedInitState (m := m) B .H_FO xStar)]

omit [Fintype T.Seed] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Hop G1f_real → G1f_diag:** replacing decompressed decap with diagonal `D_FO` check costs at
most `2 * qD * √(2 * εSpread)`. -/
private theorem impl_compReal_to_compDiag_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) {εSpread : ℝ}
    (hspread : PublishedKeySpreadBound cfg εSpread) :
    |probImplCompReal cfg A b - probImplCompDiag cfg A b| ≤
      2 * (qD : ℝ) * Real.sqrt (2 * εSpread) := by
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  have hε_nn : 0 ≤ εSpread := hspread.1
  let G1 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompRealState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  let G2 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompDiagState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  have hnorm_init : ∀ smp hPk, ‖mixedInitState (m := m) (A.toInteractiveQAlg (honestView cfg smp b))
      .H_FO (smp.challengeFoKey cfg hPk)‖ = 1 := fun smp hPk =>
    norm_mixedInitState_ihq (A.toInteractiveQAlg (honestView cfg smp b)) (smp.challengeFoKey cfg hPk)
  have hP_isProj : ∀ smp, IsProj (implCompOutProj A (honestView cfg smp b)) := fun smp =>
    liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _))
  have hnorm_real : ∀ smp hCt hPk hQ, ‖implCompRealState cfg A b smp hCt hPk hQ‖ = 1 := fun smp hCt hPk hQ => by
    rw [implCompRealState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
      (implCompHssStepOpt_isUnitary _ _ _ _ _)
      (fun r => implDecapRealOp_isUnitary _ _ _ _ _ _ _ _ _ r), hnorm_init]
  have hnorm_diag : ∀ smp hCt hPk hQ, ‖implCompDiagState cfg A b smp hCt hPk hQ‖ = 1 := fun smp hCt hPk hQ => by
    rw [implCompDiagState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
      (implCompHssStepOpt_isUnitary _ _ _ _ _)
      (fun r => implRecUnitary_isUnitary _ _ _ r), hnorm_init]
  have hG1 : ∀ smp, 0 ≤ G1 smp ∧ G1 smp ≤ 1 := fun smp =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)
      · exact le_rfl) (by positivity),
     div_le_one_of_le₀ ((Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ =>
      show (if pkHashNoColl cfg smp hPk then _ else 0) ≤ (1 : ℝ) by
        split_ifs
        · refine div_le_one_of_le₀ ((Finset.sum_le_sum fun hQ _ =>
            measProb_le_one (hP_isProj smp) (hnorm_real smp hCt hPk hQ).le).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)
        · exact zero_le_one).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)⟩
  have hG2 : ∀ smp, 0 ≤ G2 smp ∧ G2 smp ≤ 1 := fun smp =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)
      · exact le_rfl) (by positivity),
     div_le_one_of_le₀ ((Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ =>
      show (if pkHashNoColl cfg smp hPk then _ else 0) ≤ (1 : ℝ) by
        split_ifs
        · refine div_le_one_of_le₀ ((Finset.sum_le_sum fun hQ _ =>
            measProb_le_one (hP_isProj smp) (hnorm_diag smp hCt hPk hQ).le).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)
        · exact zero_le_one).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)⟩
  refine abs_pmf_tsum_sub_le_ihq (honestSampleDist cfg) G1 G2 (2 * (qD : ℝ) * Real.sqrt (2 * εSpread))
    hG1 hG2 fun smp => ?_
  have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
  have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sub_div, abs_div, abs_of_pos (mul_pos hCtpos hPkpos)]
  simp_rw [← Finset.sum_sub_distrib]
  calc |∑ hCt, ∑ hPk, ((if pkHashNoColl cfg smp hPk then
            (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
              (implCompRealState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) -
          (if pkHashNoColl cfg smp hPk then
            (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
              (implCompDiagState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0))| /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
      ≤ (∑ hCt, ∑ hPk, |(if pkHashNoColl cfg smp hPk then
            (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
              (implCompRealState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) -
          (if pkHashNoColl cfg smp hPk then
            (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
              (implCompDiagState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0)|) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) :=
        div_le_div_of_nonneg_right
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          (mul_pos hCtpos hPkpos).le
    _ ≤ (∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m,
          2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ => ?_)
          (mul_pos hCtpos hPkpos).le
        split_ifs with hnc
        · rw [← sub_div, ← Finset.sum_sub_distrib]
          refine abs_avg_le_of_forall_abs_le _ (2 * (qD : ℝ) * Real.sqrt (2 * εSpread)) fun hQ => ?_
          have hP := hP_isProj smp
          have hnr := hnorm_real smp hCt hPk hQ
          have hnd := hnorm_diag smp hCt hPk hQ
          refine (abs_measProb_sub_le_of_norm_eq hP (hnr.trans hnd.symm) hnr.le).trans ?_
          let xStar := smp.challengeFoKey cfg hPk
          let pv := honestView cfg smp b
          let qStar := smp.challengeQuery cfg b
          let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
          let H_rest := implOtherTables cfg smp hCt hPk hQ
          let foOp := progCompO (Z := MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
            (DecapQuery T) (U12Outcome T.Note) qD) m xStar smp.rStarBits
          let hssOp := implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg
            (fun j => (smp.pubKeys cfg j).2) hPk (some xStar) (ssFnRealOpt cfg smp hCt hPk hQ)
          let rec1 := implDecapRealOp (T := T) (qD := qD) (W := W) cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg) A pv
          let rec2 := implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg))
          have hdiff := mixedStateAtAux2_diff_norm_le A pv xStar H_rest
            (foOp := foOp) (hss₁ := hssOp) (hss₂ := hssOp) (rec₁ := rec1) (rec₂ := rec2)
            (progCompO_isUnitary m _ _)
            (implCompHssStepOpt_isUnitary _ _ _ _ _)
            (fun r => implRecUnitary_isUnitary _ _ _ r)
            (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar)
            le_rfl (by positivity : 0 ≤ 2 * Real.sqrt (2 * εSpread))
            (fun _ _ _ _ _ => by simp)
            (fun r => by
              have h := norm_implDecapRealOp_sub_diag_le cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg) A pv r hspread
                (mixedStateAtAux2 A pv xStar H_rest foOp hssOp rec1
                  (mixedInitState (A.toInteractiveQAlg pv) .H_FO xStar) r.val (Nat.le_of_lt r.isLt))
              rwa [mixedStateAtAux2_norm A pv xStar H_rest (progCompO_isUnitary m _ _)
                (implCompHssStepOpt_isUnitary _ _ _ _ _)
                (fun r' => implDecapRealOp_isUnitary _ _ _ _ _ _ _ _ _ r'), hnorm_init, mul_one] at h)
            qD (le_refl qD)
          dsimp only [implCompRealState, implCompDiagState]
          exact hdiff.trans_eq (by ring)
        · simp only [sub_self, abs_zero]; positivity
    _ = 2 * (qD : ℝ) * Real.sqrt (2 * εSpread) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hCtpos.ne', hPkpos.ne']

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Per-block growth bound on `dbHasBadProj Bad` for `mixedBlockOpAux2` with `progCompO` on `.H_FO`
and `implCompHssStepOpt` on `.H_ss`. -/
private theorem norm_dbHasBadProj_mixedBlockOpAux2_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m) (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (Bad : T.Msg × T.PkHash → BitVec m → Prop) [DecidableRel Bad]
    {εDfr : ℝ} (hε_nn : 0 ≤ εDfr)
    (hbad_le : ∀ x, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ εDfr)
    (r : ℕ) (hr : r ≤ qD) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).length) :
    let foOp := progCompO (Z := MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
      (DecapQuery T) (U12Outcome T.Note) qD) m xStar rStar
    let hssOp := implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar) ssFn
    let sch := (A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩
    ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
        (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp ⟨r, Nat.lt_succ_of_le hr⟩ n hn ψ))‖ ≤
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv ψ)‖ +
        (2 * ((sch.take n).count .H_FO : ℝ) +
          2 * (M : ℝ) * ((sch.take n).count .H_ss : ℝ)) *
        Real.sqrt (2 * εDfr) * ‖ψ‖ := by
  intro foOp hssOp
  have hfo_bad : ∀ φ, ‖dbHasBadProj Bad (equivUnitary implBasisEquiv (mixedOracleStep2 xStar H_rest foOp hssOp .H_FO φ))‖ ≤
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv φ)‖ + 2 * Real.sqrt (2 * εDfr) * ‖φ‖ := fun φ => by
    let rU := liftAdvOp (m := m) (routeTargetMixed (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
      (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar)
    have hr_u : IsUnitary rU := routeFo_isUnitary xStar
    have hr_comm : ∀ χ, dbHasBadProj Bad (equivUnitary implBasisEquiv (rU χ)) =
        equivUnitary implBasisEquiv (rU (equivUnitary implBasisEquiv.symm
          (dbHasBadProj Bad (equivUnitary implBasisEquiv χ)))) := fun χ => by
      ext ⟨⟨a, b, ⟨⟨reg, w⟩, rc⟩⟩, D⟩
      simp only [dbHasBadProj_apply, equivUnitary_apply, rU, liftAdvOp_apply,
        routeTargetMixed, involUnitary_apply, implBasisEquiv, Equiv.symm_symm,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    have h := norm_dbHasBadProj_progCompO_le xStar rStar Bad hε_nn hbad_le (rU φ)
    rw [IsUnitary.norm_eq hr_u] at h
    calc ‖dbHasBadProj Bad (equivUnitary implBasisEquiv (rU (foOp (rU φ))))‖
        = ‖dbHasBadProj Bad (equivUnitary implBasisEquiv (foOp (rU φ)))‖ := by
            rw [hr_comm, equivUnitary_norm_eq, IsUnitary.norm_eq hr_u, equivUnitary_norm_eq]
      _ ≤ ‖dbHasBadProj Bad (equivUnitary implBasisEquiv (rU φ))‖ + 2 * Real.sqrt (2 * εDfr) * ‖φ‖ := h
      _ = ‖dbHasBadProj Bad (equivUnitary implBasisEquiv φ)‖ + 2 * Real.sqrt (2 * εDfr) * ‖φ‖ := by
            rw [hr_comm, equivUnitary_norm_eq, IsUnitary.norm_eq hr_u, equivUnitary_norm_eq]
  have hctrl : ∀ (k : ℕ) (hk : k < ((A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩).length + 1)
      (χ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
        (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv)
          ⟨r, Nat.lt_succ_of_le hr⟩ ⟨k, hk⟩)) χ))‖ =
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv χ)‖ := fun k hk χ => by
    have hc : dbHasBadProj Bad (equivUnitary implBasisEquiv
        (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv)
          ⟨r, Nat.lt_succ_of_le hr⟩ ⟨k, hk⟩)) χ)) =
        equivUnitary implBasisEquiv
          (liftAdvOp (m := m) (liftRight2 (mixedCtrlBlockUnitary (A.toInteractiveQAlg pv)
            ⟨r, Nat.lt_succ_of_le hr⟩ ⟨k, hk⟩))
            (equivUnitary implBasisEquiv.symm (dbHasBadProj Bad (equivUnitary implBasisEquiv χ)))) := by
      ext ⟨⟨a, b, ws⟩, D⟩
      simp only [dbHasBadProj_apply, equivUnitary_apply, liftAdvOp_apply,
        implBasisEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      by_cases hb : ∃ x v, D x = some v ∧ Bad x v
      · simp only [hb, ↓reduceIte]
      · simp only [hb, ↓reduceIte, liftRight2]
        exact (congrFun (congrArg WithLp.ofLp
          (show mixedCtrlBlockUnitary (A.toInteractiveQAlg pv) ⟨r, Nat.lt_succ_of_le hr⟩ ⟨k, hk⟩
            (WithLp.toLp 2 fun _ => 0) = 0 from map_zero _)) ws).symm
    rw [hc, equivUnitary_norm_eq,
      IsUnitary.norm_eq (liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _))),
      equivUnitary_norm_eq]
  induction n with
  | zero =>
    intro _
    simp only [mixedBlockOpAux2, List.take_zero, List.count_nil, Nat.cast_zero,
      mul_zero, add_zero, zero_mul]
    exact (hctrl 0 (Nat.zero_lt_succ _) ψ).le
  | succ n ih =>
    intro hn
    set sch := (A.toInteractiveQAlg pv).sched ⟨r, Nat.lt_succ_of_le hr⟩
    set φ := mixedBlockOpAux2 A pv xStar H_rest foOp hssOp ⟨r, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_succ_le hn) ψ
    have hφ_n : ‖φ‖ = ‖ψ‖ := IsUnitary.norm_eq (mixedBlockOpAux2_isUnitary A pv xStar H_rest
      (progCompO_isUnitary m _ _) (implCompHssStepOpt_isUnitary _ _ _ _ _) _ n _) ψ
    simp only [mixedBlockOpAux2, LinearMap.comp_apply]
    rw [hctrl (n + 1) (Nat.lt_succ_of_le hn), List.take_succ_eq_append_getElem hn,
      List.count_append, List.count_append, Nat.cast_add, Nat.cast_add]
    have hih := ih (Nat.le_of_succ_le hn)
    cases he : sch[n] with
    | H_FO =>
      have h1 := hfo_bad φ; rw [hφ_n] at h1
      have hc1 : ([XiphosOracleId.H_FO]).count .H_FO = 1 := by decide
      have hc2 : ([XiphosOracleId.H_FO]).count .H_ss = 0 := by decide
      rw [hc1, hc2]
      change ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
        (mixedOracleStep2 xStar H_rest foOp hssOp .H_FO φ))‖ ≤ _
      push_cast; nlinarith [h1, hih, Real.sqrt_nonneg (2 * εDfr), norm_nonneg ψ]
    | H_ss =>
      have h1 := norm_dbHasBadProj_implCompHssStepOpt_le cfg pubKeys hPk (some xStar)
        ssFn Bad hε_nn hbad_le φ
      rw [hφ_n] at h1
      have hc1 : ([XiphosOracleId.H_ss]).count .H_FO = 0 := by decide
      have hc2 : ([XiphosOracleId.H_ss]).count .H_ss = 1 := by decide
      rw [hc1, hc2]
      change ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
        (implCompHssStepOpt cfg pubKeys hPk (some xStar) ssFn φ))‖ ≤ _
      push_cast; nlinarith [h1, hih, Real.sqrt_nonneg (2 * εDfr), norm_nonneg ψ]
    | _ =>
      have hcomm : dbHasBadProj Bad (equivUnitary implBasisEquiv
          (mixedOracleStep2 xStar H_rest foOp hssOp sch[n] φ)) =
          equivUnitary implBasisEquiv
            (mixedOracleStep2 xStar H_rest foOp hssOp sch[n]
              (equivUnitary implBasisEquiv.symm (dbHasBadProj Bad (equivUnitary implBasisEquiv φ)))) := by
        ext ⟨⟨a, b, ⟨⟨reg, w⟩, rc⟩⟩, D⟩
        simp only [mixedOracleStep2, he, reduceCtorEq, ↓reduceDIte, ↓reduceIte,
          dbHasBadProj_apply, equivUnitary_apply, liftAdvOp_apply, implBasisEquiv,
          Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        by_cases hb : ∃ x v, D x = some v ∧ Bad x v
        · simp only [hb, ↓reduceIte, liftRight2, liftLeft]
        · simp only [hb, ↓reduceIte, liftRight2, liftLeft]
          exact (congrFun (congrArg WithLp.ofLp
            (show multiXorOracle sch[n] (H_rest ⟨sch[n], by simp [he]⟩)
              (WithLp.toLp 2 fun _ => 0) = 0 from map_zero _)) (reg, w)).symm
      rw [he] at hcomm
      rw [hcomm, equivUnitary_norm_eq,
        IsUnitary.norm_eq (mixedOracleStep2_isUnitary xStar H_rest (progCompO_isUnitary m _ _)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) _), equivUnitary_norm_eq]
      have hc1 : ([sch[n]]).count .H_FO = 0 := by simp [he]
      have hc2 : ([sch[n]]).count .H_ss = 0 := by simp [he]
      rw [he] at hc1 hc2
      rw [hc1, hc2]; push_cast; linarith

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `mixedBlockOpAux2` preserves `dbEmptyAt xStar` when `.H_FO` uses `progCompO m xStar rStar` and
`.H_ss` uses `implCompHssStepOpt` skipping `some xStar`. -/
private theorem dbEmptyAt_mixedBlockOpAux2 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash) (rStar : BitVec m) (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length)
    {φ : ISt (T := T) (m := m) (qD := qD) (W := W)} (hφ : dbEmptyAt xStar φ) :
    dbEmptyAt xStar (mixedBlockOpAux2 A pv xStar H_rest
      (progCompO (Z := MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
        (DecapQuery T) (U12Outcome T.Note) qD) m xStar rStar)
      (implCompHssStepOpt cfg pubKeys hPk (some xStar) ssFn) r n hn φ) := by
  induction n with
  | zero => exact dbEmptyAt_liftAdvOp xStar _ hφ
  | succ n ih =>
    refine dbEmptyAt_liftAdvOp xStar _ ?_
    have hp := ih (Nat.le_of_succ_le hn)
    unfold mixedOracleStep2
    by_cases hf : ((A.toInteractiveQAlg pv).sched r)[n] = .H_FO
    · simp only [hf, ↓reduceDIte, LinearMap.comp_apply]
      exact dbEmptyAt_liftAdvOp xStar _ (programmed_compO_preserves_empty m xStar rStar
        (dbEmptyAt_liftAdvOp xStar _ hp))
    · by_cases hs : ((A.toInteractiveQAlg pv).sched r)[n] = .H_ss
      · simp only [hs, ↓reduceIte]
        exact dbEmptyAt_implCompHssStepOpt cfg pubKeys hPk xStar _ hp
      · simp only [hf, hs, ↓reduceDIte, ↓reduceIte]
        exact dbEmptyAt_liftAdvOp xStar _ hp

omit [Fintype T.Seed] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Pointwise Game 1f_diag vs Game 1g_recorded bound for a fixed `(smp, hCt, hPk, hQ)`. -/
private theorem impl_compDiag_rec_diff_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) (smp : HonestSample T m)
    (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m)
    (hnc : pkHashNoColl cfg smp hPk)
    (hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar)
    {εDfr : ℝ} (hε_nn : 0 ≤ εDfr)
    (hdfr_pt : ∀ (j : Fin M) (msg : T.Msg),
      ((uniform T.FoRand).toOuterMeasure
        {r : T.FoRand | cfg.alg.pkeDecrypt smp.secretVec
          (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j).2 msg) ≠ msg}).toReal ≤ εDfr) :
    |measProb (implCompOutProj A (honestView cfg smp b))
        (implCompDiagState cfg A b smp hCt hPk hQ) -
      measProb (implCompOutProj A (honestView cfg smp b))
        (implCompRecState cfg A b smp hCt hPk hQ)| ≤
      4 * ((A.qRO .H_ss : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * ((A.qRO .H_ss : ℝ) + 1)) +
        (qD : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * (A.qRO .H_ss : ℝ))) *
        Real.sqrt (2 * εDfr) := by
  let _ : ∀ x y, Decidable (BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk x y) :=
    fun _ _ => Classical.propDecidable _
  let Bad := BadFoEntry cfg smp.secretVec (fun j => (smp.pubKeys cfg j).2) hPk
  have hcard_fo : Fintype.card T.FoRand = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toFoRandEquiv, card_bitVec]
  have hbad_le : ∀ x, ((Finset.univ.filter (Bad x)).card : ℝ) / (2 ^ m : ℝ) ≤ εDfr := fun x => by
    by_cases hex : ∃ j : Fin M, cfg.codec.toPkHashEquiv (hPk (smp.pubKeys cfg j).2) = x.2
    · rcases hex with ⟨j₀, hj₀⟩
      have hsub : (Finset.univ.filter (Bad x)).card ≤
          (Finset.univ.filter fun r : T.FoRand =>
            cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1).card := by
        refine Finset.card_le_card_of_injOn cfg.codec.toFoRandEquiv (fun rB hr => ?_)
          (fun _ _ _ _ h => cfg.codec.toFoRandEquiv.injective h)
        rcases (Finset.mem_filter.mp hr).2 with ⟨j, hj, hfail⟩
        have hjeq : j = j₀ := hnc (hj.trans hj₀.symm)
        subst hjeq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩
      have hfail_pmf : ((Finset.univ.filter fun r : T.FoRand =>
            cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1).card : ℝ) /
            (Fintype.card T.FoRand : ℝ) =
          ((uniform T.FoRand).toOuterMeasure
            {r : T.FoRand | cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1}).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top
            ((Set.indicator_le_self _ _ _).trans (PMF.coe_le_one _ _))]
        have hsum_ind : ∑ r : T.FoRand,
            (Set.indicator {r : T.FoRand | cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1}
              (uniform T.FoRand) r).toReal =
          ∑ r ∈ Finset.univ.filter (fun r : T.FoRand =>
              cfg.alg.pkeDecrypt smp.secretVec
                (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1),
            ((Fintype.card T.FoRand : ℝ)⁻¹) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hm : cfg.alg.pkeDecrypt smp.secretVec
              (cfg.alg.pkeEncrypt r (smp.pubKeys cfg j₀).2 x.1) ≠ x.1 <;>
            simp [Set.indicator, hm, uniform_apply]
        rw [hsum_ind, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [show (2 ^ m : ℝ) = (Fintype.card T.FoRand : ℝ) by rw [hcard_fo]; norm_cast]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) (Nat.cast_nonneg _)).trans
        (hfail_pmf.symm ▸ hdfr_pt j₀ x.1)
    · have hemp : Finset.univ.filter (Bad x) = ∅ := by
        ext rB; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨j, hj, _⟩; exact hex ⟨j, hj⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; exact hε_nn
  let pv := honestView cfg smp b
  let xStar := smp.challengeFoKey cfg hPk
  let qStar := smp.challengeQuery cfg b
  let pubKeys := fun j => (smp.pubKeys cfg j).2
  let H_rest := implOtherTables cfg smp hCt hPk hQ
  let foOp := progCompO (Z := MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
    (DecapQuery T) (U12Outcome T.Note) qD) m xStar smp.rStarBits
  let hss₁ := implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar)
    (ssFnRealOpt cfg smp hCt hPk hQ)
  let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) (smp.programHKdf cfg)
  let rec₁ := implRecUnitary A pv (decapRespDiag cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg))
  let ssRec := ssFnRecOpt cfg pubKeys (smp.challengeCt cfg) hCt hPk smp.hSs hQ
    (some xStar) (some (smp.challengeSsKey cfg hCt, smp.ssStarBits))
  let hss₂ := implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar) ssRec
  let rec₂ := implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk (smp.programHKdf cfg))
  let init := mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar
  have hinit_n : ‖init‖ = 1 := norm_mixedInitState_ihq (A.toInteractiveQAlg pv) xStar
  have hinit_e : dbEmptyAt xStar init :=
    dbEmptyAt_mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar
  have hinit_bad : ‖dbHasBadProj Bad (equivUnitary implBasisEquiv init)‖ = 0 := by
    rw [norm_eq_zero]; ext ⟨⟨a, b, ws⟩, D⟩
    rw [dbHasBadProj_apply]; split_ifs with hb
    · rcases hb with ⟨x, v, hDx, _⟩
      have hdne : (D : DB (xiphosQDom T .H_FO) m) ≠ emptyDB (xiphosQDom T .H_FO) m :=
        fun e => by subst e; simp [emptyDB] at hDx
      change mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar
        (a, b, ws, (D : DB (xiphosQDom T .H_FO) m)) = 0
      simp [mixedInitState, tensorDB_apply, QState.basis, hdne.symm]
    · rfl
  have hstep_inv := fun r hr ψ n hn =>
    norm_dbHasBadProj_mixedBlockOpAux2_le cfg A pv xStar smp.rStarBits pubKeys hPk
      H_rest (ssFnRealOpt cfg smp hCt hPk hQ) Bad hε_nn hbad_le r hr ψ n hn
  have hstate_empty : ∀ r (hr : r ≤ qD),
      dbEmptyAt xStar (mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r hr) := by
    intro r; induction r with
    | zero => intro hr; exact dbEmptyAt_mixedBlockOpAux2 cfg A pv xStar smp.rStarBits pubKeys hPk H_rest _ _ _ _ hinit_e
    | succ r ih =>
      intro hr; exact dbEmptyAt_mixedBlockOpAux2 cfg A pv xStar smp.rStarBits pubKeys hPk H_rest _ _ _ _
        (fun a b ⟨s, rc⟩ D hsome => by
          dsimp only [rec₁, implRecUnitary, involUnitary_apply]
          exact ih (Nat.le_of_succ_le hr) a b _ D hsome)
  have hrec_bad_eq : ∀ (r : Fin qD) (χ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv (rec₁ r χ))‖ =
        ‖dbHasBadProj Bad (equivUnitary implBasisEquiv χ)‖ := fun r χ => by
    have hc : dbHasBadProj Bad (equivUnitary implBasisEquiv (rec₁ r χ)) =
        equivUnitary implBasisEquiv (rec₁ r (equivUnitary implBasisEquiv.symm
          (dbHasBadProj Bad (equivUnitary implBasisEquiv χ)))) := by
      ext ⟨⟨a, b, ⟨s, rc⟩⟩, D⟩
      simp only [dbHasBadProj_apply, equivUnitary_apply, rec₁, implRecUnitary,
        involUnitary_apply, implBasisEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    rw [hc, equivUnitary_norm_eq, IsUnitary.norm_eq (implRecUnitary_isUnitary _ _ _ _),
      equivUnitary_norm_eq]
  have hstate_n : ∀ r (hr : r ≤ qD),
      ‖mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r hr‖ = 1 := fun r hr => by
    rw [mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
      (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r' => implRecUnitary_isUnitary _ _ _ r'), hinit_n]
  have hstate_bad : ∀ r (hr : r ≤ qD),
      ‖dbHasBadProj Bad (equivUnitary implBasisEquiv
          (mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r hr))‖ ≤
        (2 * ((∑ k : Fin (r + 1), ((A.toInteractiveQAlg pv).sched
              ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)⟩).count .H_FO) : ℕ) +
          2 * (M : ℝ) * ((∑ k : Fin (r + 1), ((A.toInteractiveQAlg pv).sched
              ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)⟩).count .H_ss) : ℕ)) *
        Real.sqrt (2 * εDfr) := by
    intro r; induction r with
    | zero =>
      intro hr; have h := hstep_inv 0 hr init _ (le_refl _)
      dsimp only at h; rw [List.take_length, hinit_bad, hinit_n, zero_add, mul_one] at h
      simpa [mixedStateAtAux2] using h
    | succ r ih =>
      intro hr
      set prev := mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init r (Nat.le_of_succ_le hr)
      have h := hstep_inv (r + 1) hr (rec₁ ⟨r, hr⟩ prev) _ (le_refl _)
      dsimp only at h
      rw [List.take_length, hrec_bad_eq, IsUnitary.norm_eq (implRecUnitary_isUnitary _ _ _ _),
        hstate_n r (Nat.le_of_succ_le hr), mul_one] at h
      have hp := ih (Nat.le_of_succ_le hr)
      have hfo_s := Fin.sum_univ_castSucc (fun j : Fin (r + 2) =>
        (((A.toInteractiveQAlg pv).sched ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hr)⟩).count .H_FO : ℝ))
      have hss_s := Fin.sum_univ_castSucc (fun j : Fin (r + 2) =>
        (((A.toInteractiveQAlg pv).sched ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hr)⟩).count .H_ss : ℝ))
      dsimp only [mixedStateAtAux2] at h ⊢; push_cast at hp h ⊢; rw [hfo_s, hss_s]
      exact (h.trans (add_le_add hp le_rfl)).trans_eq (by dsimp only [Fin.val_castSucc, Fin.val_last]; ring)
  have hq_le : ∀ (oid : XiphosOracleId) r (hr : r ≤ qD),
      ((∑ k : Fin (r + 1), ((A.toInteractiveQAlg pv).sched
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)⟩).count oid) : ℕ) ≤ A.qRO oid := fun oid r hr => by
    have heq : (∑ k : Fin (r + 1), (A.sched
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)⟩).count oid) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (qD + 1) => k.val ≤ r), (A.sched k).count oid :=
      Finset.sum_bij (s := Finset.univ)
        (t := Finset.univ.filter fun k : Fin (qD + 1) => k.val ≤ r)
        (fun k _ => ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hr)⟩)
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp k.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k hk => ⟨⟨k.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    exact heq.trans_le (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hnd : ‖implCompDiagState cfg A b smp hCt hPk hQ‖ = 1 := hstate_n qD (le_refl qD)
  have hnr : ‖implCompRecState cfg A b smp hCt hPk hQ‖ = 1 := by
    rw [implCompRecState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
      (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_n]
  refine (abs_measProb_sub_le_of_norm_eq
    (liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _))) (hnd.trans hnr.symm) hnd.le).trans ?_
  let εH := 4 * ((A.qRO .H_FO : ℝ) + (M : ℝ) * ((A.qRO .H_ss : ℝ) + 1)) * Real.sqrt (2 * εDfr)
  let εR := 4 * ((A.qRO .H_FO : ℝ) + (M : ℝ) * (A.qRO .H_ss : ℝ)) * Real.sqrt (2 * εDfr)
  have hbm_le : ∀ (cF cS : ℝ), cF ≤ A.qRO .H_FO → cS ≤ A.qRO .H_ss →
      (2 * cF + 2 * (M : ℝ) * cS) * Real.sqrt (2 * εDfr) ≤
        (2 * (A.qRO .H_FO : ℝ) + 2 * (M : ℝ) * (A.qRO .H_ss : ℝ)) * Real.sqrt (2 * εDfr) :=
    fun _ _ hF hS => mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
        (mul_le_mul_of_nonneg_left hS (by positivity))) (Real.sqrt_nonneg _)
  have hdiff := mixedStateAtAux2_diff_norm_le A pv xStar H_rest
    (foOp := foOp) (hss₁ := hss₁) (hss₂ := hss₂) (rec₁ := rec₁) (rec₂ := rec₂)
    (progCompO_isUnitary m _ _) (implCompHssStepOpt_isUnitary _ _ _ _ _)
    (fun r => implRecUnitary_isUnitary _ _ _ r) init
    (by positivity : 0 ≤ εH) (by positivity : 0 ≤ εR)
    (fun r hr n hn _ => by
      cases r with
      | zero =>
        set φ := mixedBlockOpAux2 A pv xStar H_rest foOp hss₁ ⟨0, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_lt hn) init
        have hφ_e := dbEmptyAt_mixedBlockOpAux2 cfg A pv xStar smp.rStarBits pubKeys hPk H_rest
          (ssFnRealOpt cfg smp hCt hPk hQ) ⟨0, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_lt hn) hinit_e
        have hφ_n : ‖φ‖ = 1 := by
          rw [IsUnitary.norm_eq (mixedBlockOpAux2_isUnitary A pv xStar H_rest
            (progCompO_isUnitary m _ _) (implCompHssStepOpt_isUnitary _ _ _ _ _) _ n _), hinit_n]
        have hinv := hstep_inv 0 hr init n (Nat.le_of_lt hn)
        dsimp only at hinv; rw [hinit_bad, hinit_n, zero_add, mul_one] at hinv
        have hφ_bad := hinv.trans (hbm_le _ _
          (Nat.cast_le.mpr ((List.Sublist.count_le XiphosOracleId.H_FO (List.take_sublist _ _)).trans
            (Finset.single_le_sum (f := fun j : Fin (qD + 1) => (A.sched j).count XiphosOracleId.H_FO)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, Nat.zero_lt_succ qD⟩ : Fin (qD + 1))))))
          (Nat.cast_le.mpr ((List.Sublist.count_le XiphosOracleId.H_ss (List.take_sublist _ _)).trans
            (Finset.single_le_sum (f := fun j : Fin (qD + 1) => (A.sched j).count XiphosOracleId.H_ss)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, Nat.zero_lt_succ qD⟩ : Fin (qD + 1)))))))
        have hd := norm_implCompHssStepOpt_diff_le cfg smp hCt hPk hQ hnc hcorr hε_nn hbad_le hφ_e
        rw [hφ_n, mul_one] at hd
        exact (hd.trans (mul_le_mul_of_nonneg_left (add_le_add hφ_bad le_rfl) (by norm_num))).trans_eq
          (by dsimp only [εH]; ring)
      | succ k =>
        set ψprev := rec₁ ⟨k, Nat.lt_of_succ_le hr⟩
          (mixedStateAtAux2 A pv xStar H_rest foOp hss₁ rec₁ init k (Nat.le_of_succ_le hr))
        set φ := mixedBlockOpAux2 A pv xStar H_rest foOp hss₁ ⟨k + 1, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_lt hn) ψprev
        have hpe : dbEmptyAt xStar ψprev := fun a' b' ⟨s', rc'⟩ D hsome =>
          hstate_empty k (Nat.le_of_succ_le hr) a' b' _ D hsome
        have hφ_e := dbEmptyAt_mixedBlockOpAux2 cfg A pv xStar smp.rStarBits pubKeys hPk H_rest
          (ssFnRealOpt cfg smp hCt hPk hQ) ⟨k + 1, Nat.lt_succ_of_le hr⟩ n (Nat.le_of_lt hn) hpe
        have hψp_n : ‖ψprev‖ = 1 := by
          rw [IsUnitary.norm_eq (implRecUnitary_isUnitary _ _ _ _), hstate_n k (Nat.le_of_succ_le hr)]
        have hφ_n : ‖φ‖ = 1 := by
          rw [IsUnitary.norm_eq (mixedBlockOpAux2_isUnitary A pv xStar H_rest
            (progCompO_isUnitary m _ _) (implCompHssStepOpt_isUnitary _ _ _ _ _) _ n _), hψp_n]
        have hinv := hstep_inv (k + 1) hr ψprev n (Nat.le_of_lt hn)
        dsimp only at hinv; rw [hψp_n, mul_one, hrec_bad_eq] at hinv
        have hcnt_le : ∀ oid : XiphosOracleId,
            (∑ j : Fin (k + 1), (A.sched ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_of_succ_le hr))⟩).count oid) +
              (((A.sched ⟨k + 1, Nat.lt_succ_of_le hr⟩).take n).count oid) ≤ A.qRO oid := fun oid =>
          (Nat.add_le_add_left (List.Sublist.count_le oid (List.take_sublist n _)) _).trans
            ((Fin.sum_univ_castSucc (fun j : Fin (k + 2) =>
              (A.sched ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hr)⟩).count oid)).symm.trans_le
              (hq_le oid (k + 1) hr))
        have hφ_bad := (hinv.trans (add_le_add (hstate_bad k (Nat.le_of_succ_le hr)) le_rfl)).trans <|
          (le_of_eq (by dsimp only [InteractiveXiphosQAdv.toInteractiveQAlg]; push_cast; ring)).trans
            (hbm_le
              (((∑ j : Fin (k + 1), (A.sched ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_of_succ_le hr))⟩).count .H_FO) +
                ((A.sched ⟨k + 1, Nat.lt_succ_of_le hr⟩).take n).count .H_FO : ℕ) : ℝ)
              (((∑ j : Fin (k + 1), (A.sched ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_of_succ_le hr))⟩).count .H_ss) +
                ((A.sched ⟨k + 1, Nat.lt_succ_of_le hr⟩).take n).count .H_ss : ℕ) : ℝ)
              (by exact_mod_cast hcnt_le .H_FO) (by exact_mod_cast hcnt_le .H_ss))
        have hd := norm_implCompHssStepOpt_diff_le cfg smp hCt hPk hQ hnc hcorr hε_nn hbad_le hφ_e
        rw [hφ_n, mul_one] at hd
        exact (hd.trans (mul_le_mul_of_nonneg_left (add_le_add hφ_bad le_rfl) (by norm_num))).trans_eq
          (by dsimp only [εH]; ring))
    (fun r =>
      ((norm_implDecapDiag_sub_rec_le cfg smp qStar ctStarD hQ hPk (smp.programHKdf cfg)
        A pv r (hstate_empty r.val (Nat.le_of_lt r.isLt))).trans
        (mul_le_mul_of_nonneg_left ((hstate_bad r.val (Nat.le_of_lt r.isLt)).trans
          (hbm_le _ _ (by exact_mod_cast hq_le .H_FO r.val (Nat.le_of_lt r.isLt))
            (by exact_mod_cast hq_le .H_ss r.val (Nat.le_of_lt r.isLt)))) (by norm_num))).trans_eq
        (by dsimp only [εR]; ring))
    qD (le_refl qD)
  have htot_ss : ((∑ k : Fin (qD + 1), ((A.toInteractiveQAlg pv).sched
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ (le_refl qD))⟩).count .H_ss) : ℕ) = A.qRO .H_ss := rfl
  exact hdiff.trans_eq (by rw [htot_ss]; dsimp only [εH, εR]; ring)

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Hop G1f_diag → G1g_recorded:** eliminating `secretVec` from both `.H_ss` and `O_dec` via the
compressed-`H_FO` bad-entry invariant costs at most `pkeChallengeDfr cfg` plus the explicit
`√(2 * εDfr)` term. -/
private theorem impl_compDiag_to_compRecorded_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) {εDfr : ℝ}
    (hdfr : PublishedKeyDfrBound cfg εDfr) :
    |probImplCompDiag cfg A b - probImplCompRecorded cfg A b| ≤
      pkeChallengeDfr cfg +
        4 * ((A.qRO .H_ss : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * ((A.qRO .H_ss : ℝ) + 1)) +
          (qD : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * (A.qRO .H_ss : ℝ))) *
          Real.sqrt (2 * εDfr) := by
  let _ : Fintype T.CtHash := T.fintypeCtHash; let _ : Fintype T.SharedSecret := T.fintypeSharedSecret
  let _ : Fintype T.Seed := T.fintypeSeed; let _ : Fintype T.FoRand := T.fintypeFoRand
  have hε_nn : 0 ≤ εDfr := hdfr.1
  let Bbad := 4 * ((A.qRO .H_ss : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * ((A.qRO .H_ss : ℝ) + 1)) +
    (qD : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * (A.qRO .H_ss : ℝ))) * Real.sqrt (2 * εDfr)
  have hB_nn : 0 ≤ Bbad := by positivity
  let G1 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompDiagState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  let G2 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A (honestView cfg smp b))
            (implCompRecState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  have hnorm_init : ∀ smp hPk, ‖mixedInitState (m := m) (A.toInteractiveQAlg (honestView cfg smp b))
      .H_FO (smp.challengeFoKey cfg hPk)‖ = 1 := fun smp hPk =>
    norm_mixedInitState_ihq (A.toInteractiveQAlg (honestView cfg smp b)) (smp.challengeFoKey cfg hPk)
  have hP_isProj : ∀ smp, IsProj (implCompOutProj A (honestView cfg smp b)) := fun smp =>
    liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _))
  have hG1 : ∀ smp, 0 ≤ G1 smp ∧ G1 smp ≤ 1 := fun smp =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)
      · exact le_rfl) (by positivity),
     div_le_one_of_le₀ ((Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ =>
      show (if pkHashNoColl cfg smp hPk then _ else 0) ≤ (1 : ℝ) by
        split_ifs
        · refine div_le_one_of_le₀ ((Finset.sum_le_sum fun hQ _ =>
            measProb_le_one (hP_isProj smp)
              (by rw [implCompDiagState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
                    (implCompHssStepOpt_isUnitary _ _ _ _ _)
                    (fun r => implRecUnitary_isUnitary _ _ _ r), hnorm_init])).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)
        · exact zero_le_one).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)⟩
  have hG2 : ∀ smp, 0 ≤ G2 smp ∧ G2 smp ≤ 1 := fun smp =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs
      · exact div_nonneg (Finset.sum_nonneg fun _ _ => measProb_nonneg _ _) (Nat.cast_nonneg _)
      · exact le_rfl) (by positivity),
     div_le_one_of_le₀ ((Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ =>
      show (if pkHashNoColl cfg smp hPk then _ else 0) ≤ (1 : ℝ) by
        split_ifs
        · refine div_le_one_of_le₀ ((Finset.sum_le_sum fun hQ _ =>
            measProb_le_one (hP_isProj smp)
              (by rw [implCompRecState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
                    (implCompHssStepOpt_isUnitary _ _ _ _ _)
                    (fun r => implRecUnitary_isUnitary _ _ _ r), hnorm_init])).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)
        · exact zero_le_one).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])) (by positivity)⟩
  have hpt : ∀ smp, |G1 smp - G2 smp| ≤
      (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) + Bbad := by
    intro smp
    by_cases hcorr : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) = smp.mStar
    · rw [ite_eq_right (not_not.mpr hcorr), zero_add]
      have hCtpos : (0 : ℝ) < Fintype.card (T.Ct → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
      have hPkpos : (0 : ℝ) < Fintype.card (T.Pk → BitVec m) := Nat.cast_pos.mpr Fintype.card_pos
      dsimp only [G1, G2]; rw [← sub_div, abs_div, abs_of_pos (mul_pos hCtpos hPkpos)]
      simp_rw [← Finset.sum_sub_distrib]
      calc _ ≤ (∑ hCt, ∑ hPk, |(if pkHashNoColl cfg smp hPk then
                (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
                  (implCompDiagState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) -
              (if pkHashNoColl cfg smp hPk then
                (∑ hQ, measProb (implCompOutProj A (honestView cfg smp b))
                  (implCompRecState cfg A b smp hCt hPk hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0)|) /
              ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) :=
            div_le_div_of_nonneg_right
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
              (mul_pos hCtpos hPkpos).le
        _ ≤ (∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m, Bbad) /
              ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ => ?_)
              (mul_pos hCtpos hPkpos).le
            split_ifs with hnc
            · rw [← sub_div, ← Finset.sum_sub_distrib]
              refine abs_avg_le_of_forall_abs_le _ Bbad fun hQ =>
                impl_compDiag_rec_diff_le cfg A b smp hCt hPk hQ hnc hcorr hε_nn fun j msg => by
                  have hd_top : pkeMaxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) ≠ ⊤ :=
                    ne_top_of_le_ne_top ENNReal.one_ne_top <| iSup_le fun j' => iSup_le fun m' => by
                      rw [PMF.toOuterMeasure_apply]
                      exact (ENNReal.tsum_le_tsum fun r => Set.indicator_le_self _ _ r).trans_eq
                        (uniform T.FoRand).tsum_coe
                  exact (ENNReal.toReal_mono hd_top
                    (pke_fail_prob_le_maxKeyDfr cfg.alg smp.secretVec (smp.pubKeys cfg) j msg)).trans
                    (hdfr.2 smp.secretVec smp.rhoOf)
            · simp only [sub_self, abs_zero]; exact hB_nn
        _ = Bbad := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hCtpos.ne', hPkpos.ne']
    · rw [ite_eq_left hcorr]
      have h1 := hG1 smp; have h2 := hG2 smp
      have habs : |G1 smp - G2 smp| ≤ 1 + Bbad := abs_le.mpr ⟨by linarith, by linarith⟩
      convert habs
  have hsumm : ∀ F : HonestSample T m → ℝ, (∀ smp, 0 ≤ F smp ∧ F smp ≤ 1) →
      Summable fun smp => (honestSampleDist cfg smp).toReal * F smp := fun F hF =>
    (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun smp => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hF smp).2)
          (honestSampleDist cfg smp)).trans_eq (honestSampleDist cfg).tsum_coe)).congr fun smp => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hF smp).1]
  have hP1 : ∑' smp, (honestSampleDist cfg smp).toReal = 1 := by
    have h := ENNReal.tsum_toReal_eq fun smp =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one (honestSampleDist cfg) smp)
    rw [← h, (honestSampleDist cfg).tsum_coe, ENNReal.toReal_one]
  have hfail_eq : ∑' smp, (honestSampleDist cfg smp).toReal *
      (if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) =
      pkeChallengeDfr cfg := by
    unfold pkeChallengeDfr honestSampleAvg
    exact tsum_congr fun smp => by
      congr 1
      by_cases hm : cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar <;> simp [hm]
  have hsf := hsumm (fun smp =>
    if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0)
    fun smp => by split_ifs <;> norm_num
  have hsb : Summable fun smp => (honestSampleDist cfg smp).toReal * Bbad :=
    (ENNReal.summable_toReal (by rw [(honestSampleDist cfg).tsum_coe]; exact ENNReal.one_ne_top)).mul_right Bbad
  have hdiff_s := (hsumm G1 hG1).sub (hsumm G2 hG2)
  -- Direct tsum triangle inequality (avoids requiring `Bbad ≤ 1`).
  unfold probImplCompDiag probImplCompRecorded honestSampleAvg
  change |(∑' smp, (honestSampleDist cfg smp).toReal * G1 smp) -
      (∑' smp, (honestSampleDist cfg smp).toReal * G2 smp)| ≤ _
  rw [← (hsumm G1 hG1).tsum_sub (hsumm G2 hG2)]
  calc |∑' smp, ((honestSampleDist cfg smp).toReal * G1 smp - (honestSampleDist cfg smp).toReal * G2 smp)|
      ≤ ∑' smp, |(honestSampleDist cfg smp).toReal * (G1 smp - G2 smp)| := by
          have h := norm_tsum_le_tsum_norm hdiff_s.norm
          exact (le_of_eq (Real.norm_eq_abs _).symm).trans (h.trans_eq (tsum_congr fun smp => by
            rw [Real.norm_eq_abs, ← mul_sub]))
    _ = ∑' smp, (honestSampleDist cfg smp).toReal * |G1 smp - G2 smp| :=
          tsum_congr fun smp => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑' smp, (honestSampleDist cfg smp).toReal *
          ((if cfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt cfg) ≠ smp.mStar then (1 : ℝ) else 0) + Bbad) :=
          Summable.tsum_le_tsum (fun smp => mul_le_mul_of_nonneg_left (hpt smp) ENNReal.toReal_nonneg)
            ((hdiff_s.congr fun smp => by rw [← mul_sub]).abs.congr fun smp => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
            (by simpa only [mul_add] using hsf.add hsb)
    _ = pkeChallengeDfr cfg + Bbad := by
          simp_rw [mul_add]; rw [hsf.tsum_add hsb, hfail_eq, tsum_mul_right, hP1, one_mul]

end ConcreteMixedOpt

end Milestone3a

/-! ## Milestone 3b: Secret-free two-oracle `O2H`, `H_KDF` decoupling, and same-`epk` integrity -/

section Milestone3b

variable {T : XiphosTypes} {M m qD : ℕ} {W : Type}
  [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]

section MixedO2H

variable [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]

/-- Diagonal projector onto states satisfying a predicate `P` on the classical decap record `rec`. -/
def recPredOp (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
    [DecidablePred P] : IOp (T := T) (m := m) (qD := qD) (W := W) where
  toFun ψ := WithLp.toLp 2 fun t => if P t.2.2.1.2 then ψ t else 0
  map_add' _ _ := by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Diagonal projector flagging states whose decap record contains a query satisfying `Bad`. -/
def recHitProj (Bad : DecapQuery T → Prop) [DecidablePred Bad] :
    IOp (T := T) (m := m) (qD := qD) (W := W) :=
  recPredOp fun rc => ∃ r : Fin qD, ∃ p, rc r = some p ∧ Bad p.1

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem recPredOp_isProj (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
    [DecidablePred P] : IsProj (recPredOp (T := T) (m := m) (qD := qD) (W := W) P) := by
  refine ⟨?_, ?_⟩
  · ext ψ t
    simp only [LinearMap.comp_apply, recPredOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> rfl
  · intro ψ φ; simp only [QState.inner_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    change starRingEnd ℂ (if P t.2.2.1.2 then ψ t else 0) * φ t =
      starRingEnd ℂ (ψ t) * (if P t.2.2.1.2 then φ t else 0)
    split_ifs <;> simp

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem recHitProj_comm_recPredOp (Bad : DecapQuery T → Prop) [DecidablePred Bad]
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    recHitProj Bad (recPredOp P ψ) = recPredOp P (recHitProj Bad ψ) := by
  ext t; change (if _ then (if P t.2.2.1.2 then ψ t else 0) else 0) =
    (if P t.2.2.1.2 then (if _ then ψ t else 0) else 0)
  by_cases h2 : P t.2.2.1.2 <;> simp [h2]

omit [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implCompOutProj_comm_recPredOp (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M)
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    implCompOutProj A pv (recPredOp P ψ) = recPredOp P (implCompOutProj A pv ψ) := by
  ext ⟨a, b, ⟨s, rc⟩, D⟩
  change (mixedPurifiedOutProj (A.toInteractiveQAlg pv)
      (WithLp.toLp 2 fun p => if P p.2 then ψ (a, b, p, D) else 0)) (s, rc) =
    if P rc then (mixedPurifiedOutProj (A.toInteractiveQAlg pv)
      (WithLp.toLp 2 fun p => ψ (a, b, p, D))) (s, rc) else 0
  simp only [mixedPurifiedOutProj, ctrlFiberOp_apply]
  by_cases h : P rc
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hz : (WithLp.toLp 2 fun _ : MultiReg (xiphosQDom T) (fun _ => m) W => (0 : ℂ)) = 0 := rfl
    rw [hz, map_zero]; rfl

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Generalized factor-1 guarded-oracle bound on `MixedLiveBasis`**: works for any projector
`M_out` commuting with `recPredOp` (in particular both `implCompOutProj` and `recHitProj`). -/
private theorem abs_measProb_mixed_sub_guarded_le_hitProb_gen
    (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp)
    (hfo_rec : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P] ψ,
      foOp (recPredOp P ψ) = recPredOp P (foOp ψ))
    (hhss_rec : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P] ψ,
      hssOp (recPredOp P ψ) = recPredOp P (hssOp ψ))
    (Bad : DecapQuery T → Prop) [DecidablePred Bad]
    (resp₁ resp₂ : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note)
    (hagree : ∀ q D, ¬ Bad q → resp₁ q D = resp₂ q D)
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hinit_empty : ∀ a b s rec D, rec ≠ (fun _ => none) → init (a, b, (s, rec), D) = 0)
    (hinit_norm : ‖init‖ = 1)
    {M_out : IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hM_proj : IsProj M_out)
    (hM_comm : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P] ψ,
      M_out (recPredOp P ψ) = recPredOp P (M_out ψ)) :
    let ψ₁ := mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp₁) init qD (le_refl qD)
    let ψ₂ := mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp₂) init qD (le_refl qD)
    |measProb M_out ψ₁ - measProb M_out ψ₂| ≤ measProb (recHitProj Bad) ψ₂ := by
  intro ψ₁ ψ₂
  let recNoHit (k : ℕ) (rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note)) : Prop :=
    ∀ r : Fin qD, r.val < k → ∀ p, rc r = some p → ¬ Bad p.1
  have hcf_comm : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
      (f : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) →
        QState (MultiReg (xiphosQDom T) (fun _ => m) W) →ₗ[ℂ]
        QState (MultiReg (xiphosQDom T) (fun _ => m) W)) ψ,
      recPredOp P (liftAdvOp (m := m) (liftRight2 (ctrlFiberOp f)) ψ) =
        liftAdvOp (m := m) (liftRight2 (ctrlFiberOp f)) (recPredOp P ψ) := fun P _ f ψ => by
    ext ⟨a, b, ⟨s, rc⟩, D⟩
    change (if P rc then (f rc (WithLp.toLp 2 fun t => ψ (a, b, (t, rc), D))) s else 0) =
      (f rc (WithLp.toLp 2 fun t => if P rc then ψ (a, b, (t, rc), D) else 0)) s
    by_cases h : P rc
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hz : (WithLp.toLp 2 fun _ : MultiReg (xiphosQDom T) (fun _ => m) W => (0 : ℂ)) = 0 := rfl
      rw [hz, map_zero]; rfl
  have hblk_comm : ∀ (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop)
      [DecidablePred P] (r : Fin (qD + 1)) (n : ℕ)
      (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length) ψ,
      recPredOp P (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn ψ) =
        mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn (recPredOp P ψ) := by
    intro P _ r n; induction n with
    | zero => intro _ ψ; exact hcf_comm P _ ψ
    | succ n ih =>
      intro hn ψ
      have hstep : ∀ φ, recPredOp P (mixedOracleStep2 xStar H_rest foOp hssOp
            ((A.toInteractiveQAlg pv).sched r)[n] φ) =
          mixedOracleStep2 xStar H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
            (recPredOp P φ) := fun φ => by
        unfold mixedOracleStep2
        split_ifs with hj hs
        · simp only [LinearMap.comp_apply]
          have hrt_comm : ∀ χ, recPredOp P (liftAdvOp (m := m) (routeTargetMixed
              (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
              (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar) χ) =
              liftAdvOp (m := m) (routeTargetMixed
                (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
                (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar)
                (recPredOp P χ) :=
            fun _ => by ext ⟨_, _, ⟨_, _⟩, _⟩; rfl
          rw [hrt_comm, show recPredOp P (foOp _) = foOp (recPredOp P _) from (hfo_rec P _).symm,
            ← hrt_comm]
        · exact (hhss_rec P φ).symm
        · ext ⟨a, b, ⟨s, rc⟩, D⟩
          change (if P rc then (multiXorOracle _ _ (WithLp.toLp 2 fun t => φ (a, b, (t, rc), D))) s else 0) =
            (multiXorOracle _ _ (WithLp.toLp 2 fun t => if P rc then φ (a, b, (t, rc), D) else 0)) s
          by_cases h : P rc
          · simp [h]
          · simp only [h, ↓reduceIte]
            have hz : (WithLp.toLp 2 fun _ : MultiReg (xiphosQDom T) (fun _ => m) W => (0 : ℂ)) = 0 := rfl
            rw [hz, map_zero]; rfl
      simp only [mixedBlockOpAux2, mixedCtrlBlockUnitary, LinearMap.comp_apply]
      rw [hcf_comm P, hstep, ih (Nat.le_of_succ_le hn)]
  have hsup : ∀ resp (k : ℕ) (hk : k ≤ qD) a b s rc D,
      (∃ r : Fin qD, k ≤ r.val ∧ rc r ≠ none) →
      mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp) init k hk (a, b, (s, rc), D) = 0 := by
    intro resp k; induction k with
    | zero =>
      intro hk a b s rc D hex
      have hcomm := congrArg (fun f : ISt => f (a, b, (s, rc), D))
        (hblk_comm (fun r' => ∃ r : Fin qD, 0 ≤ r.val ∧ r' r ≠ none)
          ⟨0, Nat.zero_lt_succ qD⟩ _ (le_refl _) init)
      have hzero : recPredOp (fun r' => ∃ r : Fin qD, 0 ≤ r.val ∧ r' r ≠ none) init = 0 := by
        ext ⟨_, _, ⟨_, r'⟩, _⟩; change (if _ then init _ else 0) = 0
        split_ifs with h
        · rcases h with ⟨r, _, hr⟩; exact hinit_empty _ _ _ _ _ (fun e => hr (by simp [e]))
        · rfl
      rw [hzero, map_zero] at hcomm
      have hite : (if ∃ r : Fin qD, 0 ≤ r.val ∧ rc r ≠ none then
          mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp) init 0 hk (a, b, (s, rc), D) else 0) = 0 := hcomm
      rwa [ite_eq_left hex] at hite
    | succ k ih =>
      intro hk a b s rc D hex
      have hklt : k < qD := Nat.lt_of_succ_le hk
      let P (r' : Fin qD → Option (DecapQuery T × U12Outcome T.Note)) : Prop :=
        ∃ r : Fin qD, k + 1 ≤ r.val ∧ r' r ≠ none
      have hcomm := congrArg (fun f : ISt => f (a, b, (s, rc), D))
        (hblk_comm P ⟨k + 1, Nat.lt_succ_of_le hk⟩ _ (le_refl _)
          (implRecUnitary A pv resp ⟨k, hklt⟩
            (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp) init k (Nat.le_of_succ_le hk))))
      have hzero : recPredOp P (implRecUnitary A pv resp ⟨k, hklt⟩
          (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp) init k (Nat.le_of_succ_le hk))) = 0 := by
        ext ⟨a', b', ⟨s', r'⟩, D'⟩; change (if P r' then _ else 0) = 0
        split_ifs with hp
        · rcases hp with ⟨r, hrk, hrne⟩
          have hne : r ≠ ⟨k, hklt⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
          exact ih (Nat.le_of_succ_le hk) a' b' s' _ D'
            ⟨r, by omega, by simpa [Function.update_of_ne hne] using hrne⟩
        · rfl
      rw [hzero, map_zero] at hcomm
      change (if P rc then _ else 0) = 0 at hcomm; rwa [ite_eq_left hex] at hcomm
  have hagree_k : ∀ (k : ℕ) (hk : k ≤ qD),
      recPredOp (recNoHit k) (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp₁) init k hk) =
      recPredOp (recNoHit k) (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp₂) init k hk) := by
    intro k; induction k with
    | zero =>
      intro hk
      have htrue : recPredOp (T := T) (m := m) (qD := qD) (W := W) (recNoHit 0) = LinearMap.id :=
        LinearMap.ext fun ψ => by
          ext t; simp only [recPredOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
          simp [recNoHit]
      simp [htrue, mixedStateAtAux2]
    | succ k ih =>
      intro hk
      have hklt : k < qD := Nat.lt_of_succ_le hk
      dsimp only [mixedStateAtAux2]
      rw [hblk_comm (recNoHit (k + 1)), hblk_comm (recNoHit (k + 1))]
      congr 1; ext ⟨a, b, ⟨s, rc⟩, D⟩
      change (if recNoHit (k + 1) rc then _ else 0) = (if recNoHit (k + 1) rc then _ else 0)
      by_cases hnh : recNoHit (k + 1) rc
      · rw [ite_eq_left hnh, ite_eq_left hnh]
        set q := (A.toInteractiveQAlg pv).queryExtract ⟨k, hklt⟩ s
        have hnhk : recNoHit k (Function.update rc ⟨k, hklt⟩ none) := fun r hr p hp => by
          have hne : r ≠ ⟨k, hklt⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
          rw [Function.update_of_ne hne] at hp; exact hnh r (by omega) p hp
        change (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp₁) init k (Nat.le_of_succ_le hk))
            (a, b, (s, Function.update rc ⟨k, hklt⟩ (swapVal none (some (q, resp₁ q D)) (rc ⟨k, hklt⟩))), D) =
          (mixedStateAtAux2 A pv xStar H_rest foOp hssOp (implRecUnitary A pv resp₂) init k (Nat.le_of_succ_le hk))
            (a, b, (s, Function.update rc ⟨k, hklt⟩ (swapVal none (some (q, resp₂ q D)) (rc ⟨k, hklt⟩))), D)
        cases hrc : rc ⟨k, hklt⟩ with
        | none =>
          have h1 := hsup resp₁ k (Nat.le_of_succ_le hk) a b s
            (Function.update rc ⟨k, hklt⟩ (some (q, resp₁ q D))) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
          have h2 := hsup resp₂ k (Nat.le_of_succ_le hk) a b s
            (Function.update rc ⟨k, hklt⟩ (some (q, resp₂ q D))) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
          simp only [swapVal_left]; exact h1.trans h2.symm
        | some p =>
          by_cases h1 : p = (q, resp₁ q D)
          · have hnb : ¬ Bad q := by have := hnh ⟨k, hklt⟩ (Nat.lt_succ_self k) p hrc; rwa [h1] at this
            have hprev := congrArg (fun f : ISt => f (a, b, (s, Function.update rc ⟨k, hklt⟩ none), D))
              (ih (Nat.le_of_succ_le hk))
            change (if recNoHit k _ then _ else 0) = (if recNoHit k _ then _ else 0) at hprev
            simp only [ite_eq_left hnhk] at hprev
            rw [h1, swapVal_right, ← hagree q D hnb, swapVal_right]; exact hprev
          · have hne2 : p ≠ (q, resp₂ q D) := fun e => by
              have hnb : ¬ Bad q := by have := hnh ⟨k, hklt⟩ (Nat.lt_succ_self k) p hrc; rwa [e] at this
              exact h1 (e.trans (by rw [← hagree q D hnb]))
            have hsw1 : swapVal none (some (q, resp₁ q D)) (some p) = some p :=
              Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun e => h1 (Option.some.inj e))
            have hsw2 : swapVal none (some (q, resp₂ q D)) (some p) = some p :=
              Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun e => hne2 (Option.some.inj e))
            rw [hsw1, hsw2]
            have h1s := hsup resp₁ k (Nat.le_of_succ_le hk) a b s
              (Function.update rc ⟨k, hklt⟩ (some p)) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
            have h2s := hsup resp₂ k (Nat.le_of_succ_le hk) a b s
              (Function.update rc ⟨k, hklt⟩ (some p)) D ⟨⟨k, hklt⟩, le_rfl, by simp⟩
            exact h1s.trans h2s.symm
      · simp [hnh]
  have hnh_iff : ∀ rc, recNoHit qD rc ↔ ¬ ∃ r : Fin qD, ∃ p, rc r = some p ∧ Bad p.1 := fun rc => by
    simp [recNoHit, not_exists, not_and]
  have hQ_eq : recPredOp (recNoHit qD) ψ₁ = recPredOp (recNoHit qD) ψ₂ := hagree_k qD (le_refl qD)
  have hQ_orth : ∀ (χ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      measProb M_out χ = measProb M_out (recPredOp (recNoHit qD) χ) + measProb M_out (recHitProj Bad χ) :=
    fun χ => by
      have hdecomp : χ = recPredOp (recNoHit qD) χ + recHitProj Bad χ := by
        ext t
        simp only [recPredOp, recHitProj, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
        by_cases h1 : recNoHit qD t.2.2.1.2
        · have h2 : ¬ ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 := (hnh_iff _).mp h1
          rw [ite_eq_left h1, ite_eq_right h2, add_zero]
        · have h2 : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 :=
            Classical.not_not.mp fun hn => h1 ((hnh_iff _).mpr hn)
          rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      have hsplit : M_out χ = recPredOp (recNoHit qD) (M_out χ) + recHitProj Bad (M_out χ) := by
        conv_lhs => rw [hdecomp]
        rw [map_add, hM_comm (recNoHit qD)]
        exact congrArg (recPredOp (recNoHit qD) (M_out χ) + ·)
          (hM_comm (fun rc => ∃ r : Fin qD, ∃ p, rc r = some p ∧ Bad p.1) χ)
      have h1 : M_out (recPredOp (recNoHit qD) χ) = recPredOp (recNoHit qD) (M_out χ) := hM_comm _ _
      have h2 : M_out (recHitProj Bad χ) = recHitProj Bad (M_out χ) :=
        hM_comm (fun rc => ∃ r : Fin qD, ∃ p, rc r = some p ∧ Bad p.1) χ
      unfold measProb; rw [h1, h2, hsplit, QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [recPredOp, recHitProj, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply]
      by_cases ha : recNoHit qD t.2.2.1.2
      · have hb : ¬ ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 := (hnh_iff _).mp ha
        simp only [ha, hb, ↓reduceIte, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · have hb : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 :=
          Classical.not_not.mp fun hn => ha ((hnh_iff _).mpr hn)
        simp only [ha, hb, ↓reduceIte, zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hnorm_eq : ∀ ψ : ISt (T := T) (m := m) (qD := qD) (W := W),
      ‖ψ‖ ^ 2 = ‖recPredOp (recNoHit qD) ψ‖ ^ 2 + ‖recHitProj Bad ψ‖ ^ 2 := fun ψ => by
    rw [QState.norm_sq_eq, QState.norm_sq_eq, QState.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [recPredOp, recHitProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases ha : recNoHit qD t.2.2.1.2
    · have hb : ¬ ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 := (hnh_iff _).mp ha
      rw [ite_eq_left ha, ite_eq_right hb, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    · have hb : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ Bad p.1 :=
        Classical.not_not.mp fun hn => ha ((hnh_iff _).mpr hn)
      rw [ite_eq_right ha, ite_eq_left hb, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  have hle_nsq : ∀ χ : ISt (T := T) (m := m) (qD := qD) (W := W), measProb M_out χ ≤ ‖χ‖ ^ 2 := fun χ => by
    by_cases hz : ‖χ‖ = 0
    · rw [norm_eq_zero.mp hz]; simp [measProb]
    · have hp : 0 < ‖χ‖ := lt_of_le_of_ne (norm_nonneg χ) (Ne.symm hz)
      have h1 := measProb_le_one hM_proj (show ‖((‖χ‖⁻¹ : ℂ) • χ)‖ ≤ 1 by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, inv_mul_cancel₀ hp.ne'])
      unfold measProb at h1 ⊢
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
        mul_pow, inv_pow] at h1
      calc ‖M_out χ‖ ^ 2 = (‖χ‖ ^ 2) * ((‖χ‖ ^ 2)⁻¹ * ‖M_out χ‖ ^ 2) := by field_simp [hp.ne']
        _ ≤ ‖χ‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = ‖χ‖ ^ 2 := mul_one _
  have hn1 : ‖ψ₁‖ = 1 := by
    rw [mixedStateAtAux2_norm A _ _ _ hfo hhss (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_norm]
  have hn2 : ‖ψ₂‖ = 1 := by
    rw [mixedStateAtAux2_norm A _ _ _ hfo hhss (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_norm]
  have hb_eq : ‖recHitProj Bad ψ₁‖ ^ 2 = ‖recHitProj Bad ψ₂‖ ^ 2 := by
    have h1 := hnorm_eq ψ₁; have h2 := hnorm_eq ψ₂
    rw [hn1, one_pow] at h1; rw [hn2, one_pow] at h2; rw [hQ_eq] at h1; linarith
  have hle1 : measProb M_out (recHitProj Bad ψ₁) ≤ ‖recHitProj Bad ψ₁‖ ^ 2 := hle_nsq _
  have hle2 : measProb M_out (recHitProj Bad ψ₂) ≤ ‖recHitProj Bad ψ₂‖ ^ 2 := hle_nsq _
  rw [hQ_orth ψ₁, hQ_orth ψ₂, hQ_eq]
  have hd1 := measProb_nonneg M_out (recHitProj Bad ψ₁)
  have hd2 := measProb_nonneg M_out (recHitProj Bad ψ₂)
  rw [abs_le]; constructor <;> unfold measProb at * <;> linarith

/-- Matching query indices within a single oracle block schedule `sch`. -/
def matchingPosAux (sch : List XiphosOracleId) (p : XiphosOracleId → Bool) : List ℕ :=
  (List.range sch.length).filter fun n => if h : n < sch.length then p sch[n] else false

private theorem matchingPosAux_length (sch : List XiphosOracleId) (p : XiphosOracleId → Bool) :
    (matchingPosAux sch p).length = sch.countP p := by
  unfold matchingPosAux
  have heq : ∀ l : List XiphosOracleId,
      ((List.range l.length).filter fun n => if h : n < l.length then p l[n] else false).length =
      l.countP p := by
    intro l; induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l a ih =>
      have hlen_app : (l ++ [a]).length = l.length + 1 := by simp
      rw [show List.range (l ++ [a]).length = List.range l.length ++ [l.length] by
            rw [hlen_app, List.range_succ],
        List.filter_append, List.length_append, List.countP_append, List.countP_singleton]
      have hpre : (List.range l.length).filter (fun n =>
          if h : n < (l ++ [a]).length then p (l ++ [a])[n] else false) =
          (List.range l.length).filter (fun n => if h : n < l.length then p l[n] else false) := by
        refine List.filter_congr fun n hn => ?_
        have hlt : n < l.length := List.mem_range.mp hn
        have hlt' : n < (l ++ [a]).length := by simp; omega
        simp only [hlt, hlt', ↓reduceDIte, List.getElem_append_left hlt]
      rw [hpre, ih]
      have hlast : (if h : l.length < (l ++ [a]).length then p (l ++ [a])[l.length] else false) = p a := by
        simp
      rw [List.filter_singleton, hlast]; cases p a <;> simp
  exact heq sch

/-- Flattened list of all `(round, step)` oracle positions matching `p` across an execution. -/
def schedMatchingPos (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (p : XiphosOracleId → Bool) : List (Fin (qD + 1) × ℕ) :=
  (List.finRange (qD + 1)).flatMap fun r =>
    (matchingPosAux ((A.toInteractiveQAlg pv).sched r) p).map (r, ·)

omit [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `schedMatchingPos` lists one entry per oracle call matching `p` across all schedule rounds. -/
theorem schedMatchingPos_length (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (p : XiphosOracleId → Bool) :
    (schedMatchingPos A pv p).length =
      ∑ r : Fin (qD + 1), ((A.toInteractiveQAlg pv).sched r).countP p := by
  unfold schedMatchingPos
  rw [List.length_flatMap]
  simp_rw [List.length_map, matchingPosAux_length]
  have h : ∀ l : List (Fin (qD + 1)), l.Nodup →
      (l.map fun r => ((A.toInteractiveQAlg pv).sched r).countP p).sum =
      ∑ r ∈ l.toFinset, ((A.toInteractiveQAlg pv).sched r).countP p := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨ha, hl⟩
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using ha), ih hl]
  rw [h _ (List.nodup_finRange _)]
  exact Finset.sum_congr (by ext r; simp) fun _ _ => rfl

/-- State immediately before oracle query `(r, n)` in `mixedStateAtAux2`. -/
def mixedStateBeforePos (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    (pos : Fin (qD + 1) × ℕ) : ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let ⟨⟨pv1, hlt1⟩, pv2⟩ := pos
  let ψprev : ISt (T := T) (m := m) (qD := qD) (W := W) :=
    match pv1, hlt1 with
    | 0, _ => init
    | k + 1, _ => recOp ⟨k, by omega⟩
        (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init k (by omega))
  if hn : pv2 < ((A.toInteractiveQAlg pv).sched ⟨pv1, hlt1⟩).length then
    mixedBlockOpAux2 A pv xStar H_rest foOp hssOp ⟨pv1, hlt1⟩ pv2 (Nat.le_of_lt hn) ψprev
  else ψprev

/-- Oracle id at position `pos` (defaults to `.H_FO` when out of bounds). -/
def schedIdAt (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (pos : Fin (qD + 1) × ℕ) : XiphosOracleId :=
  if h : pos.2 < ((A.toInteractiveQAlg pv).sched pos.1).length then
    ((A.toInteractiveQAlg pv).sched pos.1)[pos.2]
  else .H_FO

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Running `mixedStateBeforePos` with unitary `foOp`, `hssOp`, and `recOp` preserves state norm. -/
theorem mixedStateBeforePos_norm (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    {recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp) (hrec : ∀ r, IsUnitary (recOp r))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W)) (pos : Fin (qD + 1) × ℕ) :
    ‖mixedStateBeforePos A pv xStar H_rest foOp hssOp recOp init pos‖ = ‖init‖ := by
  unfold mixedStateBeforePos
  rcases pos with ⟨⟨pv1, hlt1⟩, pv2⟩
  have hprev : ‖(match pv1, hlt1 with
      | 0, _ => init
      | k + 1, hlt' => recOp ⟨k, by omega⟩
          (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init k (by omega)))‖ = ‖init‖ := by
    cases pv1 with
    | zero => rfl
    | succ k =>
      dsimp only
      rw [IsUnitary.norm_eq (hrec ⟨k, by omega⟩),
        mixedStateAtAux2_norm A pv xStar H_rest hfo hhss hrec init k (by omega)]
  dsimp only at hprev ⊢
  split_ifs with hn
  · rw [IsUnitary.norm_eq (mixedBlockOpAux2_isUnitary A pv xStar H_rest hfo hhss _ _ _), hprev]
  · exact hprev

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Unified O2H telescoping bound on `MixedLiveBasis`**: given two oracle executions sharing
`recOp` and `init` whose step operators agree outside projector `Q_step` at every position matching
`p`, the final state distance is at most `2 * ∑ pos ∈ schedMatchingPos, ‖Q_step (ψ₂_pos)‖`. -/
private theorem mixedStateAtAux2_o2h_norm_le (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H₁ H₂ : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    {fo₁ fo₂ hss₁ hss₂ : IOp (T := T) (m := m) (qD := qD) (W := W)}
    {recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo₁ : IsUnitary fo₁) (hfo₂ : IsUnitary fo₂)
    (hhss₁ : IsUnitary hss₁) (hhss₂ : IsUnitary hss₂) (hrec : ∀ r, IsUnitary (recOp r))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W))
    (p : XiphosOracleId → Bool)
    (Q_step : XiphosOracleId → IOp (T := T) (m := m) (qD := qD) (W := W))
    (hagree_off : ∀ (j : XiphosOracleId) (φ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      p j = false →
      mixedOracleStep2 xStar H₁ fo₁ hss₁ j φ = mixedOracleStep2 xStar H₂ fo₂ hss₂ j φ)
    (hagree_on : ∀ (j : XiphosOracleId) (φ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      p j = true →
      mixedOracleStep2 xStar H₁ fo₁ hss₁ j (φ - Q_step j φ) =
        mixedOracleStep2 xStar H₂ fo₂ hss₂ j (φ - Q_step j φ)) :
    let ψ₁ := mixedStateAtAux2 A pv xStar H₁ fo₁ hss₁ recOp init qD (le_refl qD)
    let ψ₂ := mixedStateAtAux2 A pv xStar H₂ fo₂ hss₂ recOp init qD (le_refl qD)
    ‖ψ₁ - ψ₂‖ ≤ 2 *
      ((schedMatchingPos A pv p).map fun pos =>
        ‖Q_step (schedIdAt A pv pos)
          (mixedStateBeforePos A pv xStar H₂ fo₂ hss₂ recOp init pos)‖).sum := by
  intro ψ₁ ψ₂
  have hstep_le : ∀ (j : XiphosOracleId) φ,
      ‖mixedOracleStep2 xStar H₁ fo₁ hss₁ j φ - mixedOracleStep2 xStar H₂ fo₂ hss₂ j φ‖ ≤
        if p j then 2 * ‖Q_step j φ‖ else 0 := fun j φ => by
    cases hp : p j
    · simp only [Bool.false_eq_true, ↓reduceIte, hagree_off j φ hp, sub_self, norm_zero, le_refl]
    · simp only [↓reduceIte]
      set U₁ := mixedOracleStep2 xStar H₁ fo₁ hss₁ j
      set U₂ := mixedOracleStep2 xStar H₂ fo₂ hss₂ j
      have heq : U₁ φ - U₂ φ = U₁ (Q_step j φ) - U₂ (Q_step j φ) := by
        have h0 := hagree_on j φ hp
        rw [map_sub, map_sub] at h0
        have := sub_eq_zero.mpr h0
        calc U₁ φ - U₂ φ = (U₁ (Q_step j φ) - U₂ (Q_step j φ)) +
              ((U₁ φ - U₁ (Q_step j φ)) - (U₂ φ - U₂ (Q_step j φ))) := by abel
          _ = U₁ (Q_step j φ) - U₂ (Q_step j φ) := by rw [this, add_zero]
      rw [heq]
      calc ‖U₁ (Q_step j φ) - U₂ (Q_step j φ)‖
          ≤ ‖U₁ (Q_step j φ)‖ + ‖U₂ (Q_step j φ)‖ := norm_sub_le _ _
        _ = ‖Q_step j φ‖ + ‖Q_step j φ‖ := by
            rw [IsUnitary.norm_eq (mixedOracleStep2_isUnitary xStar H₁ hfo₁ hhss₁ j),
              IsUnitary.norm_eq (mixedOracleStep2_isUnitary xStar H₂ hfo₂ hhss₂ j)]
        _ = 2 * ‖Q_step j φ‖ := by ring
  let stepNorm (r : Fin (qD + 1)) (φ₂ : ISt (T := T) (m := m) (qD := qD) (W := W)) (k : ℕ) : ℝ :=
    if hk : k < ((A.toInteractiveQAlg pv).sched r).length then
      ‖Q_step ((A.toInteractiveQAlg pv).sched r)[k]
        (mixedBlockOpAux2 A pv xStar H₂ fo₂ hss₂ r k (Nat.le_of_lt hk) φ₂)‖
    else 0
  have hblk : ∀ (r : Fin (qD + 1)) (φ₁ φ₂ : ISt (T := T) (m := m) (qD := qD) (W := W))
      (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length),
      ‖mixedBlockOpAux2 A pv xStar H₁ fo₁ hss₁ r n hn φ₁ -
        mixedBlockOpAux2 A pv xStar H₂ fo₂ hss₂ r n hn φ₂‖ ≤
        ‖φ₁ - φ₂‖ + 2 * (((List.range n).filter fun k =>
            if hk : k < ((A.toInteractiveQAlg pv).sched r).length then
              p ((A.toInteractiveQAlg pv).sched r)[k] else false).map (stepNorm r φ₂)).sum := by
    intro r φ₁ φ₂ n; induction n with
    | zero =>
      intro _; simp only [mixedBlockOpAux2, List.range_zero, List.filter_nil, List.map_nil,
        List.sum_nil, mul_zero, add_zero, ← map_sub]
      rw [IsUnitary.norm_eq (liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _)))]
    | succ n ih =>
      intro hn
      have hlt : n < ((A.toInteractiveQAlg pv).sched r).length := Nat.lt_of_succ_le hn
      simp only [mixedBlockOpAux2, LinearMap.comp_apply, ← map_sub]
      rw [IsUnitary.norm_eq (liftAdvOp_isUnitary (m := m) (liftRight2_isUnitary (mixedCtrlBlockUnitary_isUnitary _ _ _)))]
      set χ₁ := mixedBlockOpAux2 A pv xStar H₁ fo₁ hss₁ r n (Nat.le_of_succ_le hn) φ₁
      set χ₂ := mixedBlockOpAux2 A pv xStar H₂ fo₂ hss₂ r n (Nat.le_of_succ_le hn) φ₂
      set j := ((A.toInteractiveQAlg pv).sched r)[n]
      have htri : ‖mixedOracleStep2 xStar H₁ fo₁ hss₁ j χ₁ -
          mixedOracleStep2 xStar H₂ fo₂ hss₂ j χ₂‖ ≤
          ‖χ₁ - χ₂‖ + ‖mixedOracleStep2 xStar H₁ fo₁ hss₁ j χ₂ -
            mixedOracleStep2 xStar H₂ fo₂ hss₂ j χ₂‖ := by
        set U₁ := mixedOracleStep2 xStar H₁ fo₁ hss₁ j
        set U₂ := mixedOracleStep2 xStar H₂ fo₂ hss₂ j
        calc ‖U₁ χ₁ - U₂ χ₂‖ = ‖(U₁ χ₁ - U₁ χ₂) + (U₁ χ₂ - U₂ χ₂)‖ := by abel_nf
          _ ≤ ‖U₁ χ₁ - U₁ χ₂‖ + ‖U₁ χ₂ - U₂ χ₂‖ := norm_add_le _ _
          _ = ‖χ₁ - χ₂‖ + ‖U₁ χ₂ - U₂ χ₂‖ := by
              rw [← map_sub, IsUnitary.norm_eq (mixedOracleStep2_isUnitary xStar H₁ hfo₁ hhss₁ j)]
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
      have hih := ih (Nat.le_of_succ_le hn)
      have hs := hstep_le j χ₂
      rw [List.filter_singleton]
      have hsn : stepNorm r φ₂ n = ‖Q_step j χ₂‖ := by simp [stepNorm, hlt, j, χ₂]
      have hflt_eq : (if hk : n < ((A.toInteractiveQAlg pv).sched r).length then
            p ((A.toInteractiveQAlg pv).sched r)[n] else false) = p j := by
        rw [dite_eq_left hlt]
      cases hp : p j
      · rw [hp] at hs; rw [hflt_eq, hp]
        simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, add_zero] at hs ⊢
        linarith
      · rw [hp] at hs; rw [hflt_eq, hp]
        simp only [Bool.cond_true, ↓reduceIte, List.map_singleton, List.sum_singleton, hsn] at hs ⊢
        linarith
  have hround_eq : ∀ (r : Fin (qD + 1)) (hr : r.val ≤ qD),
      let φ₂ := match r.val, r.isLt with
        | 0, _ => init
        | k + 1, _ => recOp ⟨k, by omega⟩
            (mixedStateAtAux2 A pv xStar H₂ fo₂ hss₂ recOp init k (by omega))
      ((matchingPosAux ((A.toInteractiveQAlg pv).sched r) p).map (stepNorm r φ₂)).sum =
      (((matchingPosAux ((A.toInteractiveQAlg pv).sched r) p).map (r, ·)).map fun pos =>
        ‖Q_step (schedIdAt A pv pos)
          (mixedStateBeforePos A pv xStar H₂ fo₂ hss₂ recOp init pos)‖).sum := by
    intro r hr φ₂
    rw [List.map_map]; congr 1; refine List.map_congr_left fun k hk => ?_
    have hlt : k < ((A.toInteractiveQAlg pv).sched r).length :=
      List.mem_range.mp (List.mem_filter.mp hk).1
    rcases r with ⟨rv, hrv⟩
    simp [stepNorm, schedIdAt, mixedStateBeforePos, hlt, φ₂]
  have hrec_diff : ∀ (r : ℕ) (hr : r ≤ qD),
      ‖mixedStateAtAux2 A pv xStar H₁ fo₁ hss₁ recOp init r hr -
        mixedStateAtAux2 A pv xStar H₂ fo₂ hss₂ recOp init r hr‖ ≤
      2 * (((List.finRange (r + 1)).flatMap fun i =>
        (matchingPosAux ((A.toInteractiveQAlg pv).sched ⟨i.val, by omega⟩) p).map
          ((⟨i.val, by omega⟩ : Fin (qD + 1)), ·)).map fun pos =>
        ‖Q_step (schedIdAt A pv pos)
          (mixedStateBeforePos A pv xStar H₂ fo₂ hss₂ recOp init pos)‖).sum := by
    intro r; induction r with
    | zero =>
      intro hr
      have h := hblk ⟨0, Nat.zero_lt_succ qD⟩ init init _ (le_refl _)
      rw [sub_self, norm_zero, zero_add] at h
      have hreq := hround_eq ⟨0, Nat.zero_lt_succ qD⟩ hr
      dsimp only at hreq
      rw [show List.finRange 1 = [⟨0, Nat.zero_lt_succ 0⟩] from by decide]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hreq]; exact h
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      set χ₁ := mixedStateAtAux2 A pv xStar H₁ fo₁ hss₁ recOp init r (Nat.le_of_succ_le hr)
      set χ₂ := mixedStateAtAux2 A pv xStar H₂ fo₂ hss₂ recOp init r (Nat.le_of_succ_le hr)
      have hrec_n : ‖recOp ⟨r, hr⟩ χ₁ - recOp ⟨r, hr⟩ χ₂‖ = ‖χ₁ - χ₂‖ := by
        rw [← map_sub, IsUnitary.norm_eq (hrec ⟨r, hr⟩)]
      have h := hblk ⟨r + 1, Nat.lt_succ_of_le hr⟩ (recOp ⟨r, hr⟩ χ₁) (recOp ⟨r, hr⟩ χ₂) _ (le_refl _)
      rw [hrec_n] at h
      have hreq := hround_eq ⟨r + 1, Nat.lt_succ_of_le hr⟩ hr
      dsimp only at hreq
      change ‖mixedBlockOpAux2 A pv xStar H₁ fo₁ hss₁ ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ _ (recOp ⟨r, hr⟩ χ₁) -
          mixedBlockOpAux2 A pv xStar H₂ fo₂ hss₂ ⟨r + 1, Nat.lt_succ_of_le hr⟩ _ _ (recOp ⟨r, hr⟩ χ₂)‖ ≤ _
      have hfin_split : List.finRange (r + 2) =
          (List.finRange (r + 1)).map Fin.castSucc ++ [Fin.last (r + 1)] := by
        rw [List.finRange_succ_last]
      have hround_eq' := hround_eq ⟨r + 1, Nat.lt_succ_of_le hr⟩ hr
      change ((List.filter _ (List.range _)).map (stepNorm ⟨r + 1, Nat.lt_succ_of_le hr⟩ (recOp ⟨r, hr⟩ χ₂))).sum = _ at hround_eq'
      rw [hfin_split, List.flatMap_append, List.map_append, List.sum_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last,
        List.flatMap_map, Fin.val_castSucc]
      rw [← hround_eq']; linarith [h, hprev]
  have hfin := hrec_diff qD (le_refl qD)
  simpa only [schedMatchingPos] using hfin

/-- Cauchy–Schwarz for a finite list of real numbers: `(∑ x)^2 ≤ length * ∑ x^2`. -/
private theorem list_sum_le_sqrt_mul_sum_sq (l : List ℝ) :
    l.sum ≤ Real.sqrt ((l.length : ℝ) * (l.map (· ^ 2)).sum) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin l.length))
    (fun _ => (1 : ℝ)) (fun i => l[i.val])
  have h1 : ∑ _i : Fin l.length, (1 : ℝ) ^ 2 = (l.length : ℝ) := by simp
  have hmap_sum : ∀ (f : ℝ → ℝ) (xs : List ℝ), ∑ i : Fin xs.length, f xs[i.val] = (xs.map f).sum :=
    fun f xs => by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rw [List.map_cons, List.sum_cons]
        change (∑ i : Fin (xs.length + 1), f (a :: xs)[i.val]) = f a + (xs.map f).sum
        rw [Fin.sum_univ_succ]
        exact congrArg (f a + ·) (by simpa only [List.getElem_cons_succ, Fin.val_succ] using ih)
  have h2 : ∑ i : Fin l.length, (1 : ℝ) * l[i.val] = l.sum := by
    have h := hmap_sum id l
    rw [List.map_id] at h
    exact (Finset.sum_congr rfl fun i _ => one_mul _).trans h
  have h3 : ∑ i : Fin l.length, l[i.val] ^ 2 = (l.map (· ^ 2)).sum := hmap_sum (· ^ 2) l
  rw [h1, h2, h3] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Diagonal query projector selecting `.H_KDF` queries whose `ss` field equals `ss`. -/
private def kdfSsQueryProj (ss : T.SharedSecret) :
    IOp (T := T) (m := m) (qD := qD) (W := W) where
  toFun ψ := WithLp.toLp 2 fun t =>
    if (t.2.2.1.1.1 .H_KDF).1.2.2 = ss then ψ t else 0
  map_add' _ _ := by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Hidden-`ss` `.H_KDF` fiber bound directly on `MixedLiveBasis`**: works for any family of
projectors `P ss`, yielding `≤ 2 * q_KDF / √|T.SharedSecret|` when only `.H_KDF` at `t.2.2 = ss`
differs between `G ss` and `H`. -/
private theorem mixed_kdf_hidden_fiber_le (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (G : T.SharedSecret → LiveKdfTbl T m) (H_kdf : LiveKdfTbl T m)
    (hagree : ∀ ss t, t.2.2 ≠ ss → G ss t = H_kdf t)
    {foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W)}
    {recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W)}
    (hfo : IsUnitary foOp) (hhss : IsUnitary hssOp) (hrec : ∀ r, IsUnitary (recOp r))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W)) (hinit_norm : ‖init‖ = 1)
    (P : T.SharedSecret → IOp (T := T) (m := m) (qD := qD) (W := W))
    (hP : ∀ ss, IsProj (P ss)) :
    let setKdf (tbl : LiveKdfTbl T m) :
        OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO :=
      fun ⟨j, hj⟩ => match j with | .H_KDF => tbl | j' => H_rest ⟨j', hj⟩
    let ψ₁ (ss : T.SharedSecret) :=
      mixedStateAtAux2 A pv xStar (setKdf (G ss)) foOp hssOp recOp init qD (le_refl qD)
    let ψ₂ := mixedStateAtAux2 A pv xStar (setKdf H_kdf) foOp hssOp recOp init qD (le_refl qD)
    |((∑ ss : T.SharedSecret, measProb (P ss) (ψ₁ ss)) / (Fintype.card T.SharedSecret : ℝ)) -
      ((∑ ss : T.SharedSecret, measProb (P ss) ψ₂) / (Fintype.card T.SharedSecret : ℝ))| ≤
      2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (Fintype.card T.SharedSecret : ℝ) := by
  intro setKdf ψ₁ ψ₂
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  have hcard_pos : (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdiff_ss : ∀ ss : T.SharedSecret,
      |measProb (P ss) (ψ₁ ss) - measProb (P ss) ψ₂| ≤
        2 * ((schedMatchingPos A pv (· == .H_KDF)).map fun pos =>
          ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
            foOp hssOp recOp init pos)‖).sum := fun ss => by
    have hn1 : ‖ψ₁ ss‖ = 1 := by
      rw [mixedStateAtAux2_norm A _ _ _ hfo hhss hrec, hinit_norm]
    have hn2 : ‖ψ₂‖ = 1 := by
      rw [mixedStateAtAux2_norm A _ _ _ hfo hhss hrec, hinit_norm]
    refine (abs_measProb_sub_le_of_norm_eq (hP ss) (hn1.trans hn2.symm) hn1.le).trans ?_
    have ho2h := mixedStateAtAux2_o2h_norm_le A pv xStar (setKdf (G ss)) (setKdf H_kdf)
      hfo hfo hhss hhss hrec init (· == .H_KDF) (fun _ => kdfSsQueryProj ss)
      (fun j φ hj => by
        unfold mixedOracleStep2
        cases j <;> simp_all [setKdf])
      (fun j φ hj => by
        have hjk : j = .H_KDF := by simpa using hj
        subst hjk
        unfold mixedOracleStep2
        simp only [reduceCtorEq, ↓reduceDIte, ↓reduceIte]
        ext t; rcases t with ⟨a, b, ⟨⟨reg, w⟩, rc⟩, D⟩
        change φ (a, b, ((Function.update reg .H_KDF ((reg .H_KDF).1, (reg .H_KDF).2 ^^^ G ss (reg .H_KDF).1), w), rc), D) -
            (if (Function.update reg .H_KDF ((reg .H_KDF).1, (reg .H_KDF).2 ^^^ G ss (reg .H_KDF).1) .H_KDF).1.2.2 = ss
             then φ (a, b, ((Function.update reg .H_KDF ((reg .H_KDF).1, (reg .H_KDF).2 ^^^ G ss (reg .H_KDF).1), w), rc), D) else 0) =
          φ (a, b, ((Function.update reg .H_KDF ((reg .H_KDF).1, (reg .H_KDF).2 ^^^ H_kdf (reg .H_KDF).1), w), rc), D) -
            (if (Function.update reg .H_KDF ((reg .H_KDF).1, (reg .H_KDF).2 ^^^ H_kdf (reg .H_KDF).1) .H_KDF).1.2.2 = ss
             then φ (a, b, ((Function.update reg .H_KDF ((reg .H_KDF).1, (reg .H_KDF).2 ^^^ H_kdf (reg .H_KDF).1), w), rc), D) else 0)
        simp only [Function.update_self]
        by_cases hss : (reg .H_KDF).1.2.2 = ss
        · simp only [hss, ↓reduceIte, sub_self]
        · simp only [hss, ↓reduceIte, sub_zero, hagree ss _ hss])
    exact ho2h
  rw [← sub_div, abs_div, abs_of_pos hcard_pos, ← Finset.sum_sub_distrib]
  have hsum_swap : ∀ (L : List (Fin (qD + 1) × ℕ)),
      ∑ ss : T.SharedSecret, (L.map fun pos =>
        ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
          foOp hssOp recOp init pos)‖).sum =
      (L.map fun pos => ∑ ss : T.SharedSecret,
        ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
          foOp hssOp recOp init pos)‖).sum := fun L => by
    induction L with
    | nil => simp
    | cons pos L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hfib_cs : ∀ pos : Fin (qD + 1) × ℕ,
      ∑ ss : T.SharedSecret,
        ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
          foOp hssOp recOp init pos)‖ ≤
      Real.sqrt (Fintype.card T.SharedSecret : ℝ) := fun pos => by
    set φ := mixedStateBeforePos A pv xStar (setKdf H_kdf) foOp hssOp recOp init pos
    have hparseval : ∑ ss : T.SharedSecret, ‖kdfSsQueryProj ss φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (t.2.2.1.1.1 .H_KDF).1.2.2]
      · simp [kdfSsQueryProj]
      · intro ss _ hne; simp [kdfSsQueryProj, hne.symm]
      · simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset T.SharedSecret)
      (fun _ => (1 : ℝ)) (fun ss => ‖kdfSsQueryProj ss φ‖)
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    rw [hparseval, mixedStateBeforePos_norm A pv xStar (setKdf H_kdf) hfo hhss hrec init pos,
      hinit_norm, one_pow, mul_one] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hlen : (schedMatchingPos A pv (· == .H_KDF)).length = A.qRO .H_KDF := by
    rw [schedMatchingPos_length]
    change ∑ r : Fin (qD + 1), (A.sched r).countP (· == .H_KDF) = ∑ r : Fin (qD + 1), (A.sched r).count .H_KDF
    exact Finset.sum_congr rfl fun r _ => by rw [List.count]
  calc |∑ ss : T.SharedSecret, (measProb (P ss) (ψ₁ ss) - measProb (P ss) ψ₂)| /
          (Fintype.card T.SharedSecret : ℝ)
      ≤ (∑ ss : T.SharedSecret, |measProb (P ss) (ψ₁ ss) - measProb (P ss) ψ₂|) /
          (Fintype.card T.SharedSecret : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcard_pos.le
    _ ≤ (2 * ∑ ss : T.SharedSecret, ((schedMatchingPos A pv (· == .H_KDF)).map fun pos =>
          ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
            foOp hssOp recOp init pos)‖).sum) /
          (Fintype.card T.SharedSecret : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hcard_pos.le
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun ss _ => hdiff_ss ss
    _ = (2 * ((schedMatchingPos A pv (· == .H_KDF)).map fun pos =>
          ∑ ss : T.SharedSecret, ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
            foOp hssOp recOp init pos)‖).sum) / (Fintype.card T.SharedSecret : ℝ) := by
        rw [hsum_swap]
    _ ≤ (2 * ((schedMatchingPos A pv (· == .H_KDF)).length *
          Real.sqrt (Fintype.card T.SharedSecret : ℝ))) / (Fintype.card T.SharedSecret : ℝ) := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hcard_pos.le
        have hsum_le : ∀ (L : List (Fin (qD + 1) × ℕ)),
            (L.map fun pos => ∑ ss : T.SharedSecret,
              ‖kdfSsQueryProj ss (mixedStateBeforePos A pv xStar (setKdf H_kdf)
                foOp hssOp recOp init pos)‖).sum ≤
            (L.length : ℝ) * Real.sqrt (Fintype.card T.SharedSecret : ℝ) := fun L => by
          induction L with
          | nil => simp
          | cons pos L ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith [hfib_cs pos, ih]
        exact hsum_le _
    _ = 2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (Fintype.card T.SharedSecret : ℝ) := by
        rw [hlen]
        have hspos : 0 < Real.sqrt (Fintype.card T.SharedSecret : ℝ) := Real.sqrt_pos.mpr hcard_pos
        field_simp [hcard_pos.ne', hspos.ne']
        rw [Real.sq_sqrt hcard_pos.le]

/-- Diagonal query projector selecting `.H_FO` or `.H_ss` queries whose message equals `mStar`. -/
def foSsMsgProj (mStar : T.Msg) (j : XiphosOracleId) :
    IOp (T := T) (m := m) (qD := qD) (W := W) where
  toFun ψ := WithLp.toLp 2 fun t =>
    if (if j = .H_FO then (t.2.2.1.1.1 .H_FO).1.1
        else (t.2.2.1.1.1 .H_ss).1.1) = mStar then ψ t else 0
  map_add' _ _ := by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- **Ancilla-independence of unprogrammed `compO m` on `MixedLiveBasis`**: replacing the dummy
routing anchor `xStar` with any `a0 : T.Msg × T.PkHash` conjugates every state along the single-slot
ancilla replacement `xStar ↦ a0`, preserving `measProb` of every `a`-independent projector. -/
private theorem mixedStateAtAux2_compO_swap_ancilla (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar a0 : T.Msg × T.PkHash)
    (H_rest : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (hhss_anc : ∀ (anc₁ anc₂ : T.Msg × T.PkHash) ψ₁ ψ₂,
      (∀ b z D, ψ₁ (anc₁, b, z, D) = ψ₂ (anc₂, b, z, D)) →
      ∀ b z D, hssOp ψ₁ (anc₁, b, z, D) = hssOp ψ₂ (anc₂, b, z, D))
    (hhss_sup : ∀ (anc : T.Msg × T.PkHash) ψ,
      (∀ a b z D, a ≠ anc → ψ (a, b, z, D) = 0) →
      ∀ a b z D, a ≠ anc → hssOp ψ (a, b, z, D) = 0)
    (hrec_anc : ∀ r (anc₁ anc₂ : T.Msg × T.PkHash) ψ₁ ψ₂,
      (∀ b z D, ψ₁ (anc₁, b, z, D) = ψ₂ (anc₂, b, z, D)) →
      ∀ b z D, recOp r ψ₁ (anc₁, b, z, D) = recOp r ψ₂ (anc₂, b, z, D))
    (hrec_sup : ∀ r (anc : T.Msg × T.PkHash) ψ,
      (∀ a b z D, a ≠ anc → ψ (a, b, z, D) = 0) →
      ∀ a b z D, a ≠ anc → recOp r ψ (a, b, z, D) = 0) :
    let foOp := compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
      (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
    let init₁ := mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar
    let init₂ := mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO a0
    let Rel (ψ₁ ψ₂ : ISt (T := T) (m := m) (qD := qD) (W := W)) : Prop :=
      (∀ a b z D, a ≠ xStar → ψ₁ (a, b, z, D) = 0) ∧
      (∀ a b z D, a ≠ a0 → ψ₂ (a, b, z, D) = 0) ∧
      (∀ b z D, ψ₁ (xStar, b, z, D) = ψ₂ (a0, b, z, D))
    (∀ (r : ℕ) (hr : r ≤ qD),
      Rel (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init₁ r hr)
          (mixedStateAtAux2 A pv a0 H_rest foOp hssOp recOp init₂ r hr)) ∧
    (∀ (pos : Fin (qD + 1) × ℕ),
      Rel (mixedStateBeforePos A pv xStar H_rest foOp hssOp recOp init₁ pos)
          (mixedStateBeforePos A pv a0 H_rest foOp hssOp recOp init₂ pos)) := by
  intro foOp init₁ init₂ Rel
  have hfo_rel : ∀ ψ₁ ψ₂, Rel ψ₁ ψ₂ →
      Rel (mixedOracleStep2 xStar H_rest foOp hssOp .H_FO ψ₁)
          (mixedOracleStep2 a0 H_rest foOp hssOp .H_FO ψ₂) := by
    rintro ψ₁ ψ₂ ⟨hsup₁, hsup₂, heq⟩
    have hcomp_pt : ∀ (anc : T.Msg × T.PkHash) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
        (a : T.Msg × T.PkHash) (b : BitVec m)
        (reg : (i : XiphosOracleId) → xiphosQDom T i × BitVec m) (w : W)
        (rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note)) (D : DB (T.Msg × T.PkHash) m),
        (∀ a' b' z' D', a' ≠ anc → ψ (a', b', z', D') = 0) →
        mixedOracleStep2 anc H_rest foOp hssOp .H_FO ψ (a, b, ((reg, w), rc), D) =
          if a = anc then
            let q := (reg .H_FO).1
            compOLocal m (WithLp.toLp 2 fun p =>
              ψ (anc, b, ((Function.update reg .H_FO (q, p.1), w), rc), Function.update D q p.2))
              ((reg .H_FO).2, D q)
          else 0 := by
      intro anc ψ a b reg w rc D hs
      unfold mixedOracleStep2; simp only [↓reduceDIte, LinearMap.comp_apply]
      dsimp only [foOp]
      set q := (reg .H_FO).1
      set y := (reg .H_FO).2
      have hrt_step : (liftAdvOp (m := m) (routeTargetMixed
          (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
          (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl anc)
          (compO m (liftAdvOp (m := m) (routeTargetMixed
            (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl anc) ψ)))
          (a, b, ((reg, w), rc), D) =
        (compO m (liftAdvOp (m := m) (routeTargetMixed
          (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
          (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl anc) ψ))
          (swapVal anc q a, y, ((Function.update reg .H_FO (q, b), w), rc), D) := by
        simp only [liftAdvOp_apply, routeTargetMixed, involUnitary_apply, q, y]; convert rfl
      rw [hrt_step]
      have hswap_iff : ∀ a', swapVal anc q a' = anc ↔ a' = q := fun a' => by
        by_cases hqa : q = anc
        · subst hqa; simp [swapVal]
        · constructor
          · intro h; by_cases h1 : a' = anc
            · subst h1; rw [swapVal_left] at h; exact absurd h hqa
            · by_cases h2 : a' = q
              · exact h2
              · have h3 : swapVal anc q a' = a' := Equiv.swap_apply_of_ne_of_ne h1 h2
                rw [h3] at h; exact absurd h h1
          · intro h; rw [h]; exact swapVal_right anc q
      have hswap_anc : swapVal anc q a = q ↔ a = anc := by
        by_cases hqa : q = anc
        · subst hqa; simp [swapVal]
        · constructor
          · intro h; by_cases h1 : a = anc
            · exact h1
            · by_cases h2 : a = q
              · subst h2; rw [swapVal_right] at h; exact absurd h.symm hqa
              · have h3 : swapVal anc q a = a := Equiv.swap_apply_of_ne_of_ne h1 h2
                rw [h3] at h; exact absurd h h2
          · intro h; rw [h]; exact swapVal_left anc q
      by_cases ha : a = anc
      · rw [ite_eq_left ha, ha, swapVal_left]
        change compOLocal m (WithLp.toLp 2 fun p =>
          (liftAdvOp (m := m) (routeTargetMixed
            (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl anc) ψ)
            (q, p.1, ((Function.update reg .H_FO (q, b), w), rc), Function.update D q p.2)) (y, D q) = _
        refine congrArg (fun f : QState _ => f (y, D q)) (congrArg (compOLocal m) ?_)
        ext ⟨y', d'⟩
        simp only [liftAdvOp_apply, routeTargetMixed, involUnitary_apply,
          swapVal_right, Function.update_self, Function.update_idem]
      · rw [ite_eq_right ha]
        have hne : swapVal anc q a ≠ q := mt hswap_anc.mp ha
        change compOLocal m (WithLp.toLp 2 fun p =>
          (liftAdvOp (m := m) (routeTargetMixed
            (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl anc) ψ)
            (swapVal anc q a, p.1, ((Function.update reg .H_FO (q, b), w), rc),
              Function.update D (swapVal anc q a) p.2)) (y, D (swapVal anc q a)) = 0
        have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
            (liftAdvOp (m := m) (routeTargetMixed
              (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
              (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl anc) ψ)
              (swapVal anc q a, p.1, ((Function.update reg .H_FO (q, b), w), rc),
                Function.update D (swapVal anc q a) p.2)) = 0 := by
          ext ⟨y', d'⟩
          simp only [liftAdvOp_apply, routeTargetMixed, involUnitary_apply,
            Function.update_self]
          exact hs _ _ _ _ (by
            intro he; refine hne ((hswap_iff (swapVal anc q a)).mp ?_); convert he)
        rw [hz, map_zero]; rfl
    refine ⟨fun a b ⟨⟨reg, w⟩, rc⟩ D ha => ?_, fun a b ⟨⟨reg, w⟩, rc⟩ D ha => ?_,
      fun b ⟨⟨reg, w⟩, rc⟩ D => ?_⟩
    · rw [hcomp_pt xStar ψ₁ a b reg w rc D hsup₁, ite_eq_right ha]
    · rw [hcomp_pt a0 ψ₂ a b reg w rc D hsup₂, ite_eq_right ha]
    · rw [hcomp_pt xStar ψ₁ xStar b reg w rc D hsup₁, ite_eq_left rfl,
        hcomp_pt a0 ψ₂ a0 b reg w rc D hsup₂, ite_eq_left rfl]
      exact congrArg (fun f : QState _ => f ((reg .H_FO).2, D (reg .H_FO).1))
        (congrArg (compOLocal m) (by ext ⟨y', d'⟩; exact heq b _ _))
  have hrel_blk : ∀ (r : Fin (qD + 1)) (n : ℕ)
      (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length) ψ₁ ψ₂,
      Rel ψ₁ ψ₂ →
      Rel (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n hn ψ₁)
          (mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n hn ψ₂) := by
    intro r n; induction n with
    | zero =>
      intro _ ψ₁ ψ₂ ⟨h1, h2, h3⟩
      refine ⟨fun a b z D ha => ?_, fun a b z D ha => ?_, fun b z D => ?_⟩
      · change (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p => ψ₁ (a, b, p, D))) z = 0
        have hz : (WithLp.toLp 2 fun p => ψ₁ (a, b, p, D)) = 0 := by ext p; exact h1 a b p D ha
        rw [hz, map_zero]; rfl
      · change (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p => ψ₂ (a, b, p, D))) z = 0
        have hz : (WithLp.toLp 2 fun p => ψ₂ (a, b, p, D)) = 0 := by ext p; exact h2 a b p D ha
        rw [hz, map_zero]; rfl
      · change (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p => ψ₁ (xStar, b, p, D))) z =
          (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p => ψ₂ (a0, b, p, D))) z
        have hv : (WithLp.toLp 2 fun p => ψ₁ (xStar, b, p, D)) =
            (WithLp.toLp 2 fun p => ψ₂ (a0, b, p, D)) := by ext p; exact h3 b p D
        rw [hv]
    | succ n ih =>
      intro hn ψ₁ ψ₂ hrel
      have hmid := ih (Nat.le_of_succ_le hn) ψ₁ ψ₂ hrel
      have hstep : Rel (mixedOracleStep2 xStar H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
            (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₁))
          (mixedOracleStep2 a0 H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
            (mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₂)) := by
        set χ₁ := mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₁
        set χ₂ := mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₂
        by_cases hj : ((A.toInteractiveQAlg pv).sched r)[n] = .H_FO
        · rw [hj]; exact hfo_rel χ₁ χ₂ hmid
        · by_cases hs : ((A.toInteractiveQAlg pv).sched r)[n] = .H_ss
          · rw [hs]; simp only [mixedOracleStep2, reduceCtorEq, ↓reduceDIte, ↓reduceIte]
            exact ⟨hhss_sup xStar χ₁ hmid.1, hhss_sup a0 χ₂ hmid.2.1,
              hhss_anc xStar a0 χ₁ χ₂ hmid.2.2⟩
          · simp only [mixedOracleStep2, hj, hs, ↓reduceDIte, ↓reduceIte]
            refine ⟨fun a b ⟨⟨reg, w⟩, rc⟩ D ha => ?_, fun a b ⟨⟨reg, w⟩, rc⟩ D ha => ?_,
              fun b ⟨⟨reg, w⟩, rc⟩ D => ?_⟩
            · exact hmid.1 a b _ D ha
            · exact hmid.2.1 a b _ D ha
            · exact hmid.2.2 b _ D
      refine ⟨fun a b z D ha => ?_, fun a b z D ha => ?_, fun b z D => ?_⟩
      · have hz : (WithLp.toLp 2 fun p => mixedOracleStep2 xStar H_rest foOp hssOp
            ((A.toInteractiveQAlg pv).sched r)[n]
            (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₁)
            (a, b, p, D)) = 0 := by ext p; exact hstep.1 a b p D ha
        change (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p =>
          mixedOracleStep2 xStar H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
            (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₁)
            (a, b, p, D))) z = 0
        rw [hz, map_zero]; rfl
      · have hz : (WithLp.toLp 2 fun p => mixedOracleStep2 a0 H_rest foOp hssOp
            ((A.toInteractiveQAlg pv).sched r)[n]
            (mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₂)
            (a, b, p, D)) = 0 := by ext p; exact hstep.2.1 a b p D ha
        change (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p =>
          mixedOracleStep2 a0 H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
            (mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₂)
            (a, b, p, D))) z = 0
        rw [hz, map_zero]; rfl
      · have hv : (WithLp.toLp 2 fun p => mixedOracleStep2 xStar H_rest foOp hssOp
              ((A.toInteractiveQAlg pv).sched r)[n]
              (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₁)
              (xStar, b, p, D)) =
            (WithLp.toLp 2 fun p => mixedOracleStep2 a0 H_rest foOp hssOp
              ((A.toInteractiveQAlg pv).sched r)[n]
              (mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₂)
              (a0, b, p, D)) := by ext p; exact hstep.2.2 b p D
        change (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p =>
            mixedOracleStep2 xStar H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
              (mixedBlockOpAux2 A pv xStar H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₁)
              (xStar, b, p, D))) z =
          (mixedCtrlBlockUnitary _ _ _ (WithLp.toLp 2 fun p =>
            mixedOracleStep2 a0 H_rest foOp hssOp ((A.toInteractiveQAlg pv).sched r)[n]
              (mixedBlockOpAux2 A pv a0 H_rest foOp hssOp r n (Nat.le_of_succ_le hn) ψ₂)
              (a0, b, p, D))) z
        rw [hv]
  have hinit_rel : Rel init₁ init₂ := by
    refine ⟨fun a b z D ha => ?_, fun a b z D ha => ?_, fun b z D => ?_⟩
    · simp [init₁, mixedInitState, tensorDB_apply, ancillaEmbed, ha]
    · simp [init₂, mixedInitState, tensorDB_apply, ancillaEmbed, ha]
    · simp [init₁, init₂, mixedInitState, tensorDB_apply, ancillaEmbed]
  have hstate : ∀ (r : ℕ) (hr : r ≤ qD),
      Rel (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init₁ r hr)
          (mixedStateAtAux2 A pv a0 H_rest foOp hssOp recOp init₂ r hr) := by
    intro r; induction r with
    | zero => intro hr; exact hrel_blk _ _ _ _ _ hinit_rel
    | succ r ih =>
      intro hr
      have hm := ih (Nat.le_of_succ_le hr)
      have hrc : Rel (recOp ⟨r, hr⟩ (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init₁ r (Nat.le_of_succ_le hr)))
          (recOp ⟨r, hr⟩ (mixedStateAtAux2 A pv a0 H_rest foOp hssOp recOp init₂ r (Nat.le_of_succ_le hr))) :=
        ⟨hrec_sup _ xStar _ hm.1, hrec_sup _ a0 _ hm.2.1, hrec_anc _ xStar a0 _ _ hm.2.2⟩
      exact hrel_blk _ _ _ _ _ hrc
  refine ⟨hstate, fun pos => ?_⟩
  rcases pos with ⟨⟨pv1, hlt1⟩, pv2⟩
  unfold mixedStateBeforePos
  have hp : Rel (match pv1, hlt1 with
      | 0, _ => init₁
      | k + 1, hlt' => recOp ⟨k, by omega⟩
          (mixedStateAtAux2 A pv xStar H_rest foOp hssOp recOp init₁ k (by omega)))
      (match pv1, hlt1 with
      | 0, _ => init₂
      | k + 1, hlt' => recOp ⟨k, by omega⟩
          (mixedStateAtAux2 A pv a0 H_rest foOp hssOp recOp init₂ k (by omega))) := by
    cases pv1 with
    | zero => exact hinit_rel
    | succ k =>
      dsimp only
      have hm := hstate k (by omega)
      exact ⟨hrec_sup _ xStar _ hm.1, hrec_sup _ a0 _ hm.2.1, hrec_anc _ xStar a0 _ _ hm.2.2⟩
  dsimp only at hp ⊢
  split_ifs with hn
  · exact hrel_blk ⟨pv1, hlt1⟩ pv2 (Nat.le_of_lt hn) _ _ hp
  · exact hp

end MixedO2H

/-- Congruence lemma for `PMF.bind` that avoids `congrArg₂` type-inference stalls. -/
private theorem pmf_bind_congr_ihq {α β : Type} {p₁ p₂ : PMF α} {f₁ f₂ : α → PMF β}
    (hp : p₁ = p₂) (hf : ∀ a, f₁ a = f₂ a) : p₁.bind f₁ = p₂.bind f₂ := by
  rw [hp]; exact congrArg (PMF.bind p₂) (funext hf)

/-- Independence of `uniform` from the chosen `Fintype` instance on `α`. -/
private theorem pmf_uniform_eq_ihq {α : Type} [Nonempty α] (i₁ i₂ : Fintype α) :
    @uniform α i₁ _ = @uniform α i₂ _ := by
  ext z; simp only [uniform_apply]
  exact congrArg (· ⁻¹) (congrArg Nat.cast ((@Fintype.card_eq _ _ i₁ i₂).mpr ⟨Equiv.refl _⟩))

/-- Congruence for `PMF.bind` on `uniform` that decouples differing `Fintype` instances. -/
private theorem pmf_bind_unif_congr_ihq {α β : Type} [Nonempty α]
    (i₁ i₂ : Fintype α) {f₁ f₂ : α → PMF β} (hf : ∀ a, f₁ a = f₂ a) :
    (@uniform α i₁ _).bind f₁ = (@uniform α i₂ _).bind f₂ :=
  pmf_bind_congr_ihq (pmf_uniform_eq_ihq i₁ i₂) hf

/-- Two `PMF Bool` distributions agreeing on `true` are equal. -/
private theorem pmf_bool_ext_true_ihq {p q : PMF Bool} (h : p true = q true) : p = q := by
  ext u; cases u
  · have hp := p.tsum_coe; have hq := q.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, add_comm] at hp hq
    rw [ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p true)) hp,
        ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one q true)) hq, h]
  · exact h

/-- Abstract 6-variable `PMF.bind` reordering moving slot 4 to slot 1 and slot 3 to slot 5. -/
private theorem pmf_bind_reorder6_ihq {α₁ α₂ α₃ α₄ α₅ α₆ β : Type}
    (p₁ : PMF α₁) (p₂ : PMF α₂) (p₃ : PMF α₃) (p₄ : PMF α₄) (p₅ : PMF α₅) (p₆ : PMF α₆)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → PMF β) :
    (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ =>
      p₄.bind fun a₄ => p₅.bind fun a₅ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) =
    (p₄.bind fun a₄ => p₁.bind fun a₁ => p₂.bind fun a₂ =>
      p₅.bind fun a₅ => p₃.bind fun a₃ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) := by
  have h1 : ∀ a₁ a₂,
      (p₃.bind fun a₃ => p₄.bind fun a₄ => p₅.bind fun a₅ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) =
      (p₄.bind fun a₄ => p₅.bind fun a₅ => p₃.bind fun a₃ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) :=
    fun _ _ => (PMF.bind_comm _ _ _).trans
      (congrArg (p₄.bind ·) (funext fun _ => PMF.bind_comm _ _ _))
  have h2 : ∀ a₁,
      (p₂.bind fun a₂ => p₄.bind fun a₄ => p₅.bind fun a₅ => p₃.bind fun a₃ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) =
      (p₄.bind fun a₄ => p₂.bind fun a₂ => p₅.bind fun a₅ => p₃.bind fun a₃ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) :=
    fun _ => PMF.bind_comm _ _ _
  exact (congrArg (p₁.bind ·) (funext fun a₁ =>
    (congrArg (p₂.bind ·) (funext fun a₂ => h1 a₁ a₂)).trans (h2 a₁))).trans
    (PMF.bind_comm _ _ _)

section ConcreteMilestone3b

variable [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash]

/-- Dummy routing anchor independent of the challenge message and public-key hash. -/
noncomputable def dummyAnchor (_cfg : HonestQromConfig T M m) : T.Msg × T.PkHash :=
  letI : Nonempty T.Msg := T.nonemptyMsg
  letI : Nonempty T.PkHash := T.nonemptyPkHash
  (Classical.arbitrary T.Msg, Classical.arbitrary T.PkHash)

/-- Variant of `foSsMsgProj` that also flags `a ≠ anc` on `.H_FO` queries so the O2H step
condition holds universally without threading an external ancilla invariant. -/
private def foSsMsgOrAncProj (anc : T.Msg × T.PkHash) (j : XiphosOracleId) :
    IOp (T := T) (m := m) (qD := qD) (W := W) where
  toFun ψ := WithLp.toLp 2 fun t =>
    if j = .H_FO then
      if (t.2.2.1.1.1 .H_FO).1.1 = anc.1 ∨ t.1 ≠ anc then ψ t else 0
    else
      if (t.2.2.1.1.1 .H_ss).1.1 = anc.1 then ψ t else 0
  map_add' _ _ := by ext t; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext t; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implCompHssStepOpt_recPred_comm (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn (recPredOp P ψ) =
      recPredOp P (implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ) :=
  implCompHssStepOpt_rec_comm cfg pubKeys hPk skipStar? ssFn P ψ

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem decompAtDBOpt_anc_eq (c : ImplPref T m qD W → Option (T.Msg × T.PkHash))
    (hc : ∀ a₁ a₂ b z, c (a₁, b, z) = c (a₂, b, z))
    (anc₁ anc₂ : T.Msg × T.PkHash) (ψ₁ ψ₂ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (heq : ∀ b z D, ψ₁ (anc₁, b, z, D) = ψ₂ (anc₂, b, z, D))
    (b : BitVec m) (z : MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
      (DecapQuery T) (U12Outcome T.Note) qD) (D : DB (T.Msg × T.PkHash) m) :
    liftImplOp (decompAtDBOpt m c) ψ₁ (anc₁, b, z, D) =
      liftImplOp (decompAtDBOpt m c) ψ₂ (anc₂, b, z, D) := by
  have hcx := hc anc₁ anc₂ b z
  simp only [liftImplOp_apply, decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk, hcx]
  cases c (anc₂, b, z) with
  | none => exact heq b z D
  | some x => exact Finset.sum_congr rfl fun d' _ => congrArg _ (heq b z (Function.update D x d'))

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem decompAtDBOpt_anc_sup (c : ImplPref T m qD W → Option (T.Msg × T.PkHash))
    (anc : T.Msg × T.PkHash) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hsup : ∀ a b z D, a ≠ anc → ψ (a, b, z, D) = 0)
    (a : T.Msg × T.PkHash) (b : BitVec m)
    (z : MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
      (DecapQuery T) (U12Outcome T.Note) qD) (D : DB (T.Msg × T.PkHash) m) (ha : a ≠ anc) :
    liftImplOp (decompAtDBOpt m c) ψ (a, b, z, D) = 0 := by
  simp only [liftImplOp_apply, decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk]
  cases c (a, b, z) with
  | none => exact hsup a b z D ha
  | some x => exact Finset.sum_eq_zero fun d' _ => by simp [hsup a b z _ ha]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem decompPubOp_anc_eq (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (anc₁ anc₂ : T.Msg × T.PkHash) (ψ₁ ψ₂ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (heq : ∀ b z D, ψ₁ (anc₁, b, z, D) = ψ₂ (anc₂, b, z, D))
    (b : BitVec m) (z : MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
      (DecapQuery T) (U12Outcome T.Note) qD) (D : DB (T.Msg × T.PkHash) m) :
    decompPubOp cfg pubKeys hPk skipStar? ψ₁ (anc₁, b, z, D) =
      decompPubOp cfg pubKeys hPk skipStar? ψ₂ (anc₂, b, z, D) := by
  have hgo : ∀ (js : List (Fin M)) b' z' D',
      liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk skipStar?))) ψ₁ (anc₁, b', z', D') =
      liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk skipStar?))) ψ₂ (anc₂, b', z', D') := by
    intro js; induction js with
    | nil => intro b' z' D'; exact heq b' z' D'
    | cons j js ih =>
      intro b' z' D'
      simp only [List.map_cons, decompOptList]
      exact decompAtDBOpt_anc_eq _ (fun _ _ _ _ => rfl) anc₁ anc₂ _ _ ih b' z' D'
  exact hgo (List.finRange M) b z D

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem decompPubOp_anc_sup (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (anc : T.Msg × T.PkHash) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hsup : ∀ a b z D, a ≠ anc → ψ (a, b, z, D) = 0)
    (a : T.Msg × T.PkHash) (b : BitVec m)
    (z : MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
      (DecapQuery T) (U12Outcome T.Note) qD) (D : DB (T.Msg × T.PkHash) m) (ha : a ≠ anc) :
    decompPubOp cfg pubKeys hPk skipStar? ψ (a, b, z, D) = 0 := by
  have hgo : ∀ (js : List (Fin M)) a' b' z' D', a' ≠ anc →
      liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk skipStar?))) ψ (a', b', z', D') = 0 := by
    intro js; induction js with
    | nil => exact hsup
    | cons j js ih =>
      intro a' b' z' D' ha'
      simp only [List.map_cons, decompOptList]
      exact decompAtDBOpt_anc_sup _ anc _ ih a' b' z' D' ha'
  exact hgo (List.finRange M) a b z D ha

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implCompHssStepOpt_anc_eq (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (anc₁ anc₂ : T.Msg × T.PkHash) (ψ₁ ψ₂ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (heq : ∀ b z D, ψ₁ (anc₁, b, z, D) = ψ₂ (anc₂, b, z, D)) :
    ∀ b z D, implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ₁ (anc₁, b, z, D) =
      implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ₂ (anc₂, b, z, D) := fun b z D => by
  unfold implCompHssStepOpt; simp only [LinearMap.comp_apply]
  refine decompPubOp_anc_eq cfg pubKeys hPk skipStar? anc₁ anc₂ _ _ (fun b' ⟨⟨reg, w⟩, rc⟩ D' => ?_) b z D
  exact decompPubOp_anc_eq cfg pubKeys hPk skipStar? anc₁ anc₂ ψ₁ ψ₂ heq b' _ D'

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implCompHssStepOpt_anc_sup (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) (skipStar? : Option (T.Msg × T.PkHash))
    (ssFn : DB (T.Msg × T.PkHash) m → LiveSsTbl T m)
    (anc : T.Msg × T.PkHash) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hsup : ∀ a b z D, a ≠ anc → ψ (a, b, z, D) = 0) :
    ∀ a b z D, a ≠ anc → implCompHssStepOpt cfg pubKeys hPk skipStar? ssFn ψ (a, b, z, D) = 0 :=
  fun a b z D ha => by
    unfold implCompHssStepOpt; simp only [LinearMap.comp_apply]
    refine decompPubOp_anc_sup cfg pubKeys hPk skipStar? anc _ (fun a' b' ⟨⟨reg, w⟩, rc⟩ D' ha' => ?_) a b z D ha
    exact decompPubOp_anc_sup cfg pubKeys hPk skipStar? anc ψ hsup a' b' _ D' ha'

omit [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implRecUnitary_anc_eq (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) (r : Fin qD)
    (anc₁ anc₂ : T.Msg × T.PkHash) (ψ₁ ψ₂ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (heq : ∀ b z D, ψ₁ (anc₁, b, z, D) = ψ₂ (anc₂, b, z, D)) :
    ∀ b z D, implRecUnitary A pv resp r ψ₁ (anc₁, b, z, D) =
      implRecUnitary A pv resp r ψ₂ (anc₂, b, z, D) :=
  fun b ⟨_, _⟩ D => heq b _ D

omit [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem implRecUnitary_anc_sup (A : InteractiveXiphosQAdv T M m qD W) (pv : PublicView T M)
    (resp : DecapQuery T → DB (T.Msg × T.PkHash) m → U12Outcome T.Note) (r : Fin qD)
    (anc : T.Msg × T.PkHash) (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hsup : ∀ a b z D, a ≠ anc → ψ (a, b, z, D) = 0) :
    ∀ a b z D, a ≠ anc → implRecUnitary A pv resp r ψ (a, b, z, D) = 0 :=
  fun a b ⟨_, _⟩ D ha => hsup a b _ D ha

/-- Helper building the 5 auxiliary oracle tables (all except `.H_FO` and `.H_ss`) from explicit
tables, completely independent of `HonestSample`. -/
def implOtherTablesRaw (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m) :
    OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO :=
  fun ⟨j, _⟩ => match j with
    | .H_div => hDiv
    | .H_ct => hCt
    | .H_ss => fun _ => 0#m
    | .H_fb => hFb
    | .H_pk => hPk
    | .H_FO => fun _ => 0#m
    | .H_KDF => hKdf

/-- Secret-free, `mStar`-free, `rStar`-free Game 2b state parameterized directly by `(pubKeys,
ctStar, ssStarBits, kStarBits)` and the 7 auxiliary random-oracle tables. -/
noncomputable def implG2bStateRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) : ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let a0 := dummyAnchor cfg
  let foOp := compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
    (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
  let hssOp := implCompHssStepOpt cfg pubKeys hPk none
    (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let recOp := implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg)
  mixedStateAtAux2 A pv a0 (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp recOp
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO a0) qD (le_refl qD)

/-- State before the `(r, n)`-th oracle query in `implG2bStateRaw` (secret-free, `mStar`-free). -/
noncomputable def implG2bStateBeforeRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (ssStarBits kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) (pos : Fin (qD + 1) × ℕ) :
    ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let kdfProg := programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ssStar) kStarBits hKdf
  let ctStarD := decapU12CtStarOracle cfg qStar kStar ssStar kdfProg
  let a0 := dummyAnchor cfg
  let foOp := compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
    (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
  let hssOp := implCompHssStepOpt cfg pubKeys hPk none
    (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let recOp := implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg)
  mixedStateBeforePos A pv a0 (implOtherTablesRaw hDiv hCt hFb hPk kdfProg) foOp hssOp recOp
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO a0) pos

/-- Acceptance probability of secret-free, `mStar`-free Game 2b. -/
private noncomputable def probImplG2b (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          let qStar := smp.challengeQuery cfg b
          let pv : PublicView T M := ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          measProb (implCompOutProj A pv)
            (implG2bStateRaw cfg A b (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
              smp.ssStarBits smp.kStarBits smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))

/-- Helper binding the 7 auxiliary random-oracle tables (`hDiv, hCt, hSs, hFb, hPk, hKdf, hQ`). -/
noncomputable def implBind7Tables {β : Type*} (cfg : HonestQromConfig T M m)
    (f : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
         (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β) : PMF β :=
  let _ := cfg
  (uniform (LiveDivTbl T m)).bind fun hDiv =>
  (uniform (T.Ct → BitVec m)).bind fun hCt =>
  (uniform (LiveSsTbl T m)).bind fun hSs =>
  (uniform (LiveFbTbl T m)).bind fun hFb =>
  (uniform (T.Pk → BitVec m)).bind fun hPk =>
  (uniform (LiveKdfTbl T m)).bind fun hKdf =>
  (uniform (T.Ct → BitVec m)).bind fun hQ =>
    f hDiv hCt hSs hFb hPk hKdf hQ

/-- Born-rule `PMF T.Msg` from measuring the message coordinate of an `.H_FO` or `.H_ss` query
on a unit state `φ`. -/
noncomputable def measureFoSsMsgPMF (j : XiphosOracleId)
    (φ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hφ : ‖φ‖ = 1) : PMF T.Msg := by
  refine ⟨fun msg => ENNReal.ofReal (‖foSsMsgProj msg j φ‖ ^ 2), ?_⟩
  have hsum : ∑ msg : T.Msg, ENNReal.ofReal (‖foSsMsgProj msg j φ‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    have hparseval : ∑ msg : T.Msg, ‖foSsMsgProj msg j φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      let cur := if j = .H_FO then (t.2.2.1.1.1 .H_FO).1.1 else (t.2.2.1.1.1 .H_ss).1.1
      rw [Finset.sum_eq_single cur]
      · simp [foSsMsgProj, cur]
      · intro msg _ hne; simp [foSsMsgProj, cur, hne.symm]
      · simp
    rw [hparseval, hφ, one_pow, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem measureFoSsMsgPMF_eq_toReal (j : XiphosOracleId)
    (φ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hφ : ‖φ‖ = 1) (mStar : T.Msg) :
    ((measureFoSsMsgPMF j φ hφ).map (fun m' => decide (mStar = m')) true).toReal =
      ‖foSsMsgProj mStar j φ‖ ^ 2 := by
  rw [PMF.map_apply, tsum_eq_single mStar]
  · simp only [decide_true, ↓reduceIte, measureFoSsMsgPMF]; exact ENNReal.toReal_ofReal (sq_nonneg _)
  · intro m' hm'; simp [hm'.symm]

/-- Helper predicate matching `.H_FO` and `.H_ss` oracle queries. -/
def isFoOrSs (j : XiphosOracleId) : Bool := (j == .H_FO) || (j == .H_ss)

omit [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Total number of `.H_FO` and `.H_ss` positions in `schedMatchingPos`. -/
theorem schedMatchingPos_foSs_length (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) :
    (schedMatchingPos A pv isFoOrSs).length = A.qRO .H_FO + A.qRO .H_ss := by
  rw [schedMatchingPos_length]
  change ∑ r : Fin (qD + 1), (A.sched r).countP isFoOrSs =
    (∑ r : Fin (qD + 1), (A.sched r).count .H_FO) + (∑ r : Fin (qD + 1), (A.sched r).count .H_ss)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  induction A.sched r with
  | nil => simp
  | cons j l ih =>
    rw [List.countP_cons, List.count_cons, List.count_cons]
    cases j <;> simp [isFoOrSs] at ih ⊢ <;> omega

/-- **Explicit secret-free, `mStar`-free, `rStar`-free, `msgEnum`-free `MKeyOwCpaAdversary`**
measuring a uniformly random `.H_FO` or `.H_ss` query in compressed Game 2b. -/
noncomputable def implOwCpaAdversary {Sample CtU CtTag : Type}
    (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    MKeyOwCpaAdversary T.Seed Sample CtU CtTag T.Msg M := by
  have : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  exact
    { challengeIdx := cfg.challengeIdx
      guess := fun inst ctRaw =>
        let pubKeys := fun j => encodePk (inst.1 j) (inst.2 j)
        let ctStar := encodeCt ctRaw
        (uniform (BitVec m)).bind fun ssStarBits =>
        (uniform (BitVec m)).bind fun kStarBits =>
        implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
          let ssStar := cfg.codec.toSharedSecretEquiv ssStarBits
          let kStar := cfg.codec.toAeadKeyEquiv kStarBits
          let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
          let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
          let hlen := schedMatchingPos_foSs_length A pv
          (uniform (Fin (A.qRO .H_FO + A.qRO .H_ss))).bind fun kIdx =>
            let pos := (schedMatchingPos A pv isFoOrSs)[kIdx.val]'(by omega)
            let j := schedIdAt A pv pos
            let φ := implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
              hDiv hCt hSs hFb hPk hKdf hQ pos
            have hφ : ‖φ‖ = 1 := by
              dsimp only [φ, implG2bStateBeforeRaw]
              rw [mixedStateBeforePos_norm A _ _ _ (compO_isUnitary m)
                (implCompHssStepOpt_isUnitary _ _ _ _ _)
                (fun r => implRecUnitary_isUnitary _ _ _ r),
                norm_mixedInitState_ihq]
            measureFoSsMsgPMF j φ hφ }

/-- Raw `M`-key OW-CPA sampling distribution (8 auxiliary tables, no `hFO` table since `D_FO` is
compressed). -/
private noncomputable def implOwDist {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg) :
    PMF (MLWRInstance T.Seed Sample M × T.Msg × T.FoRand × BitVec m × BitVec m ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m)) :=
  (mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
  (uniform T.Msg).bind fun mStar =>
  (uniform T.FoRand).bind fun rStar =>
  (uniform (BitVec m)).bind fun ssStarBits =>
  (uniform (BitVec m)).bind fun kStarBits =>
  implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
    PMF.pure (inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ)

omit [Fintype T.Msg] [Fintype T.PkHash] [DecidableEq T.Msg] [DecidableEq T.PkHash]
  [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `mixedStateAtAux2` does not read the `.H_ss` slot of `H_rest`. -/
private theorem mixedStateAtAux2_congr_Hss (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) (xStar : T.Msg × T.PkHash)
    (H₁ H₂ : OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO)
    (hH : ∀ j hj, j ≠ .H_ss → H₁ ⟨j, hj⟩ = H₂ ⟨j, hj⟩)
    (foOp hssOp : IOp (T := T) (m := m) (qD := qD) (W := W))
    (recOp : Fin qD → IOp (T := T) (m := m) (qD := qD) (W := W))
    (init : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    ∀ r (hr : r ≤ qD),
      mixedStateAtAux2 A pv xStar H₁ foOp hssOp recOp init r hr =
      mixedStateAtAux2 A pv xStar H₂ foOp hssOp recOp init r hr := by
  have hblk : ∀ (r : Fin (qD + 1)) (n : ℕ) (hn : n ≤ ((A.toInteractiveQAlg pv).sched r).length) φ,
      mixedBlockOpAux2 A pv xStar H₁ foOp hssOp r n hn φ =
      mixedBlockOpAux2 A pv xStar H₂ foOp hssOp r n hn φ := by
    intro r n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hn φ
      simp only [mixedBlockOpAux2, LinearMap.comp_apply, ih (Nat.le_of_succ_le hn)]
      congr 1; unfold mixedOracleStep2
      by_cases hf : ((A.toInteractiveQAlg pv).sched r)[n] = .H_FO
      · simp [hf]
      · by_cases hs : ((A.toInteractiveQAlg pv).sched r)[n] = .H_ss
        · simp [hs]
        · simp [hf, hs, hH _ hf hs]
  intro r; induction r with
  | zero => intro hr; exact hblk _ _ _ _
  | succ r ih => intro hr; dsimp only [mixedStateAtAux2]; rw [hblk, ih (Nat.le_of_succ_le hr)]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- Skipping `xStar` in `decompPubOp` agrees with `none` on states vanishing when `(reg .H_ss).1.1 = xStar.1`. -/
private theorem decompPubOp_some_eq_none_of_ss_zero (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m) (xStar : T.Msg × T.PkHash)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hψ : ∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 → ψ t = 0) :
    decompPubOp cfg pubKeys hPk (some xStar) ψ = decompPubOp cfg pubKeys hPk none ψ := by
  have hzero_at : ∀ (c : ImplPref T m qD W → Option (T.Msg × T.PkHash))
      (χ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 → χ t = 0) →
      ∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 →
        liftImplOp (decompAtDBOpt m c) χ t = 0 := by
    intro c χ hχ ⟨a, b', z, D⟩ hm
    rw [liftImplOp_apply]
    simp only [decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk]
    cases c (a, b', z) with
    | none => exact hχ (a, b', z, D) hm
    | some x =>
      exact Finset.sum_eq_zero fun d' _ =>
        by rw [hχ (a, b', z, Function.update D x d') hm, mul_zero]
  have hstep : ∀ (idx : Fin M) (χ : ISt (T := T) (m := m) (qD := qD) (W := W)),
      (∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 → χ t = 0) →
      liftImplOp (decompAtDBOpt m (pubCoordFn cfg pubKeys hPk (some xStar) idx)) χ =
      liftImplOp (decompAtDBOpt m (pubCoordFn cfg pubKeys hPk none idx)) χ := by
    intro idx χ hχ
    ext ⟨a, b', ⟨⟨reg, w⟩, rc⟩, D⟩
    by_cases hm : (reg .H_ss).1.1 = xStar.1
    · exact (hzero_at _ χ hχ (a, b', ((reg, w), rc), D) hm).trans
        (hzero_at _ χ hχ (a, b', ((reg, w), rc), D) hm).symm
    · have hcoord : pubCoordFn cfg pubKeys hPk (some xStar) idx (a, b', ((reg, w), rc)) =
          pubCoordFn cfg pubKeys hPk none idx (a, b', ((reg, w), rc)) := by
        dsimp only [pubCoordFn]
        have hne : some ((reg .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (pubKeys idx))) ≠ some xStar :=
          fun e => hm (congrArg Prod.fst (Option.some.inj e))
        simp [hne]
      rw [liftImplOp_apply, liftImplOp_apply]
      change (decompAtDBOpt m _ _ _) = (decompAtDBOpt m _ _ _)
      simp only [decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk, hcoord]
  have hgo : ∀ (js : List (Fin M)),
      liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk (some xStar)))) ψ =
      liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk none))) ψ ∧
      ∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 →
        liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk none))) ψ t = 0 := by
    intro js; induction js with
    | nil => exact ⟨rfl, hψ⟩
    | cons idx js ih =>
      refine ⟨?_, hzero_at (pubCoordFn cfg pubKeys hPk none idx) _ ih.2⟩
      simp only [List.map_cons, decompOptList]
      change liftImplOp (decompAtDBOpt m (pubCoordFn cfg pubKeys hPk (some xStar) idx))
          (liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk (some xStar)))) ψ) =
        liftImplOp (decompAtDBOpt m (pubCoordFn cfg pubKeys hPk none idx))
          (liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk none))) ψ)
      rw [ih.1, hstep idx _ ih.2]
  exact (hgo (List.finRange M)).1

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- `decompPubOp` preserves vanishing on `(reg .H_ss).1.1 = xStar.1`. -/
private theorem decompPubOp_preserves_ss_zero (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m) (xStar : T.Msg × T.PkHash)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W))
    (hψ : ∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 → ψ t = 0) :
    ∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 →
      decompPubOp cfg pubKeys hPk none ψ t = 0 := by
  have hgo : ∀ (js : List (Fin M)) (t' : ImplBasis T m qD W),
      (t'.2.2.1.1.1 .H_ss).1.1 = xStar.1 →
      liftImplOp (decompOptList m (js.map (pubCoordFn cfg pubKeys hPk none))) ψ t' = 0 := by
    intro js; induction js with
    | nil => exact hψ
    | cons idx js ih =>
      intro ⟨a, b', z, D⟩ ht'
      simp only [List.map_cons, decompOptList]
      rw [show liftImplOp ((decompAtDBOpt m _).comp _) ψ = liftImplOp (decompAtDBOpt m _)
            (liftImplOp (decompOptList m _) ψ) from rfl, liftImplOp_apply]
      simp only [decompAtDBOpt, LinearMap.coe_mk, AddHom.coe_mk]
      cases pubCoordFn cfg pubKeys hPk none idx (a, b', z) with
      | none => exact ih (a, b', z, D) ht'
      | some x =>
        exact Finset.sum_eq_zero fun d' _ =>
          by rw [ih (a, b', z, Function.update D x d') ht', mul_zero]
  exact fun t ht => hgo (List.finRange M) t ht

private theorem uniform_map_restrict_equiv_ihq {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [Nonempty β]
    {idx : ι → α} (hidx : Function.Injective idx) :
    (uniform (α → β)).map (fun g j => g (idx j)) = uniform (ι → β) := by
  have hreg := restrict_injective_isRegularMap (β := β) hidx
  ext h; rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ g : α → β, if (fun j => g (idx j)) = h then (uniform (α → β)) g else 0) =
      (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) * (Fintype.card (α → β) : ℝ≥0∞)⁻¹ := by
    simp_rw [uniform_apply]
    rw [← Finset.sum_filter, Finset.sum_const, hreg.2 h, nsmul_eq_mul]
  have hcard : (Fintype.card (α → β) : ℝ≥0∞) =
      (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) * (Fintype.card (ι → β) : ℝ≥0∞) := by
    exact_mod_cast hreg.card_eq_mul
  have hne0 : (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hnetop : (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  calc (∑ g : α → β, @ite ℝ≥0∞ (h = fun j => g (idx j)) (Classical.propDecidable _)
          ((uniform (α → β)) g) 0)
      = ∑ g : α → β, if (fun j => g (idx j)) = h then (uniform (α → β)) g else 0 :=
          Finset.sum_congr rfl fun g _ => by
            by_cases e : (fun j => g (idx j)) = h
            · simp [e]
            · simp [e, Ne.symm e]
    _ = (Fintype.card ({a : α // a ∉ Set.range idx} → β) : ℝ≥0∞) * (Fintype.card (α → β) : ℝ≥0∞)⁻¹ := hsum
    _ = (Fintype.card (ι → β) : ℝ≥0∞)⁻¹ := by
          rw [hcard, ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop), ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
    _ = (uniform (ι → β)) h := (uniform_apply h).symm

/-- **Hop G1g_recorded → G2b (unconditional two-oracle O2H + `jensen_sqrt_pmf_le`):**
eliminates `progCompO`, `challengeFoKey`, and `challengeSsKey` simultaneously with zero
`D xStar = none` invariant and zero `msgEnum`, reducing directly to `implOwCpaAdversary`. -/
private theorem impl_compRecorded_to_game2b_ow_le {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
    [Fintype Sample]
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hqPos : 0 < A.qRO .H_FO + A.qRO .H_ss) :
    |probImplCompRecorded cfg A b - probImplG2b cfg A b| ≤
      2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
        Real.sqrt ((((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
          (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
            ((implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqPos).guess inst
              (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
                (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal) := by
  let _ : Nonempty T.Seed := T.nonemptySeed; let _ : Nonempty T.FoRand := T.nonemptyFoRand
  let _ : Nonempty T.Msg := T.nonemptyMsg; let _ : Nonempty T.PkHash := T.nonemptyPkHash
  let _ : Nonempty (Fin (A.qRO .H_FO + A.qRO .H_ss)) := ⟨⟨0, hqPos⟩⟩
  set q := A.qRO .H_FO + A.qRO .H_ss
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPos
  let a0 := dummyAnchor cfg
  let foComp := compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
    (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
  let owSum (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (mStar : T.Msg)
      (ssStarBits kStarBits : BitVec m) (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m)
      (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m)
      (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) : ℝ :=
    let kStar := cfg.codec.toAeadKeyEquiv kStarBits
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let hlen := schedMatchingPos_foSs_length A pv
    ∑ k : Fin q,
      let pos := (schedMatchingPos A pv isFoOrSs)[k.val]'(by omega)
      ‖foSsMsgProj mStar (schedIdAt A pv pos)
        (implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
          hDiv hCt hSs hFb hPk hKdf hQ pos)‖ ^ 2
  -- Pointwise O2H bound for fixed `(smp, hCt, hPk, hQ)`.
  have hpt : ∀ (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hQ : T.Ct → BitVec m),
      let qStar := smp.challengeQuery cfg b
      let pubKeys := fun j => (smp.pubKeys cfg j).2
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
      |measProb (implCompOutProj A pv) (implCompRecState cfg A b smp hCt hPk hQ) -
        measProb (implCompOutProj A pv) (implG2bStateRaw cfg A b pubKeys (smp.challengeCt cfg)
          smp.ssStarBits smp.kStarBits smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)| ≤
      2 * Real.sqrt ((q : ℝ) * owSum pubKeys (smp.challengeCt cfg) smp.mStar
        smp.ssStarBits smp.kStarBits smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ) := by
    intro smp hCt hPk hQ qStar pubKeys pv
    let xStar := smp.challengeFoKey cfg hPk
    let ctStar := smp.challengeCt cfg
    let kdfProg := smp.programHKdf cfg
    let ctStarD := decapU12CtStarOracle cfg qStar (smp.kStar cfg) (smp.ssStar cfg) kdfProg
    let H_rest := implOtherTablesRaw smp.hDiv hCt smp.hFb hPk kdfProg
    have hH_off : ∀ j hj, j ≠ .H_ss → implOtherTables cfg smp hCt hPk hQ ⟨j, hj⟩ = H_rest ⟨j, hj⟩ :=
      fun j hj hs => by cases j with | H_FO => exact absurd rfl hj | H_ss => exact absurd rfl hs | _ => rfl
    let ssRec₁ := ssFnRecOpt cfg pubKeys ctStar hCt hPk smp.hSs hQ
      (some xStar) (some (smp.challengeSsKey cfg hCt, smp.ssStarBits))
    let ssRec₂ := ssFnRecOpt cfg pubKeys ctStar hCt hPk smp.hSs hQ none none
    let fo₁ := progCompO (Z := MixedLivePurifiedReg (xiphosQDom T) (fun _ => m) W
      (DecapQuery T) (U12Outcome T.Note) qD) m xStar smp.rStarBits
    let hss₁ := implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg pubKeys hPk (some xStar) ssRec₁
    let hss₂ := implCompHssStepOpt (T := T) (qD := qD) (W := W) cfg pubKeys hPk none ssRec₂
    let recOp := implRecUnitary A pv (decapRespRec cfg pubKeys qStar ctStarD hQ hPk kdfProg)
    let init₁ := mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO xStar
    let init₂ := mixedInitState (m := m) (A.toInteractiveQAlg pv) .H_FO a0
    let ψ₂_x := mixedStateAtAux2 A pv xStar H_rest foComp hss₂ recOp init₁ qD (le_refl qD)
    let ψ₂_a := mixedStateAtAux2 A pv a0 H_rest foComp hss₂ recOp init₂ qD (le_refl qD)
    have hswap := mixedStateAtAux2_compO_swap_ancilla A pv xStar a0 H_rest hss₂ recOp
      (implCompHssStepOpt_anc_eq cfg pubKeys hPk none ssRec₂)
      (implCompHssStepOpt_anc_sup cfg pubKeys hPk none ssRec₂)
      (fun r => implRecUnitary_anc_eq A pv _ r)
      (fun r => implRecUnitary_anc_sup A pv _ r)
    have hprob_eq : measProb (implCompOutProj A pv) ψ₂_x = measProb (implCompOutProj A pv) ψ₂_a := by
      unfold measProb; rw [QState.norm_sq_eq, QState.norm_sq_eq]
      let e : ImplBasis T m qD W ≃ ImplBasis T m qD W :=
        ⟨fun ⟨a, p⟩ => (swapVal xStar a0 a, p), fun ⟨a, p⟩ => (swapVal xStar a0 a, p),
         fun ⟨a, _⟩ => by simp [swapVal_involutive], fun ⟨a, _⟩ => by simp [swapVal_involutive]⟩
      refine Fintype.sum_equiv e _ _ fun ⟨a, b', z, D⟩ => ?_
      change ‖implCompOutProj A pv ψ₂_x (a, b', z, D)‖ ^ 2 =
        ‖implCompOutProj A pv ψ₂_a (swapVal xStar a0 a, b', z, D)‖ ^ 2
      have hrel := hswap.1 qD (le_refl qD)
      have hv : (WithLp.toLp 2 fun p => ψ₂_x (a, b', p, D)) =
          (WithLp.toLp 2 fun p => ψ₂_a (swapVal xStar a0 a, b', p, D)) := by
        ext p; by_cases ha : a = xStar
        · rw [ha]; change ψ₂_x (xStar, b', p, D) = ψ₂_a (Equiv.swap xStar a0 xStar, b', p, D)
          rw [Equiv.swap_apply_left]; exact hrel.2.2 b' p D
        · by_cases ha0 : a = a0
          · rw [ha0]; change ψ₂_x (a0, b', p, D) = ψ₂_a (Equiv.swap xStar a0 a0, b', p, D)
            rw [Equiv.swap_apply_right]
            have hne_ax : a0 ≠ xStar := fun e => ha (ha0.trans e)
            exact (hrel.1 a0 b' p D hne_ax).trans (hrel.2.1 xStar b' p D (Ne.symm hne_ax)).symm
          · change ψ₂_x (a, b', p, D) = ψ₂_a (Equiv.swap xStar a0 a, b', p, D)
            rw [Equiv.swap_apply_of_ne_of_ne ha ha0]
            exact (hrel.1 a b' p D ha).trans (hrel.2.1 a b' p D ha0).symm
      rw [implCompOutProj, liftAdvOp_apply, liftAdvOp_apply]
      change ‖mixedPurifiedOutProj (A.toInteractiveQAlg pv) (WithLp.toLp 2 fun p => ψ₂_x (a, b', p, D)) z‖ ^ 2 =
        ‖mixedPurifiedOutProj (A.toInteractiveQAlg pv) (WithLp.toLp 2 fun p => ψ₂_a (swapVal xStar a0 a, b', p, D)) z‖ ^ 2
      rw [hv]
    have hkdf_eq : programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar,
          cfg.codec.toSharedSecretEquiv smp.ssStarBits) smp.kStarBits smp.hKdf = kdfProg := by
      funext t
      simp only [kdfProg, HonestSample.programHKdf, HonestSample.challengeKdfKey,
        HonestSample.ssStar, programAt, Function.update_apply]
      by_cases ht : t = (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar,
          cfg.codec.toSharedSecretEquiv smp.ssStarBits)
      · rw [ite_eq_left ht, ite_eq_left ht]
      · rw [ite_eq_right ht, ite_eq_right ht]
    have hG2b_eq : implG2bStateRaw cfg A b pubKeys ctStar smp.ssStarBits smp.kStarBits
        smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ = ψ₂_a := by
      dsimp only [implG2bStateRaw, ψ₂_a, H_rest, recOp, ctStarD, pv, qStar, ctStar, pubKeys]
      rw [hkdf_eq]; rfl
    have hrec_rw : implCompRecState cfg A b smp hCt hPk hQ =
        mixedStateAtAux2 A pv xStar H_rest fo₁ hss₁ recOp init₁ qD (le_refl qD) :=
      mixedStateAtAux2_congr_Hss A pv xStar (implOtherTables cfg smp hCt hPk hQ) H_rest hH_off _ _ _ _ _ _
    rw [hG2b_eq, ← hprob_eq, hrec_rw]
    have hinit_n : ‖init₁‖ = 1 := norm_mixedInitState_ihq (A.toInteractiveQAlg pv) xStar
    have hn1 : ‖mixedStateAtAux2 A pv xStar H_rest fo₁ hss₁ recOp init₁ qD (le_refl qD)‖ = 1 := by
      rw [mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
        (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_n]
    have hn2 : ‖ψ₂_x‖ = 1 := by
      rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
        (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_n]
    refine (abs_measProb_sub_le_of_norm_eq
      (liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _)))
      (hn1.trans hn2.symm) hn1.le).trans ?_
    have ho2h := mixedStateAtAux2_o2h_norm_le A pv xStar H_rest H_rest
      (fo₁ := fo₁) (fo₂ := foComp) (hss₁ := hss₁) (hss₂ := hss₂) (recOp := recOp)
      (progCompO_isUnitary m _ _) (compO_isUnitary m)
      (implCompHssStepOpt_isUnitary _ _ _ _ _) (implCompHssStepOpt_isUnitary _ _ _ _ _)
      (fun r => implRecUnitary_isUnitary _ _ _ r) init₁ isFoOrSs (foSsMsgOrAncProj xStar)
      (fun j φ hj => by
        cases j with
        | H_FO => simp [isFoOrSs] at hj
        | H_ss => simp [isFoOrSs] at hj
        | _ => simp only [mixedOracleStep2, reduceCtorEq, ↓reduceDIte, ↓reduceIte])
      (fun j φ hj => by
        cases j with
        | H_FO =>
          unfold mixedOracleStep2; simp only [↓reduceDIte, LinearMap.comp_apply]
          congr 1
          set χ := φ - foSsMsgOrAncProj xStar .H_FO φ
          set rU := liftAdvOp (m := m) (routeTargetMixed
            (dom := xiphosQDom T) (outBits := fun _ => m) (W := W)
            (Q := DecapQuery T) (Resp := U12Outcome T.Note) (qD := qD) .H_FO rfl xStar)
          have hrU_zero : ∀ y' z' D', rU χ (xStar, y', z', D') = 0 := by
            intro y' ⟨⟨reg, w⟩, rc⟩ D'
            simp only [rU, liftAdvOp_apply, routeTargetMixed, involUnitary_apply,
              swapVal_left, χ, PiLp.sub_apply, foSsMsgOrAncProj, LinearMap.coe_mk,
              AddHom.coe_mk, ↓reduceIte, Function.update_self]
            by_cases hq : (reg .H_FO).1 = xStar
            · have hm : (reg .H_FO).1.1 = xStar.1 := congrArg Prod.fst hq
              simp [hm]
            · simp [hq]
          ext ⟨a, b', z, D⟩
          dsimp only [fo₁, foComp]
          by_cases ha : a = xStar
          · rw [ha]
            have h1 : progCompO m xStar smp.rStarBits (rU χ) (xStar, b', z, D) = 0 := by
              simp only [progCompO, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
              exact hrU_zero _ _ _
            have h2 : compO m (rU χ) (xStar, b', z, D) = 0 := by
              simp only [compO, LinearMap.coe_mk, AddHom.coe_mk]
              have hz : (WithLp.toLp 2 fun p : BitVec m × Option (BitVec m) =>
                  rU χ (xStar, p.1, z, Function.update D xStar p.2)) = 0 := by
                ext ⟨y', d'⟩; exact hrU_zero y' z _
              rw [hz, map_zero]; rfl
            exact h1.trans h2.symm
          · simp only [progCompO, compO, LinearMap.coe_mk, AddHom.coe_mk, ha, ↓reduceIte]
        | H_ss =>
          unfold mixedOracleStep2; simp only [reduceCtorEq, ↓reduceDIte, ↓reduceIte]
          set χ := φ - foSsMsgOrAncProj xStar .H_ss φ
          have hχ_z : ∀ t : ImplBasis T m qD W, (t.2.2.1.1.1 .H_ss).1.1 = xStar.1 → χ t = 0 :=
            fun t ht => by
              simp [χ, foSsMsgOrAncProj, ht]
          have hmid_z := decompPubOp_preserves_ss_zero cfg pubKeys hPk xStar χ hχ_z
          have hss_eq : stdHssXorOpOpt ssRec₁ (decompPubOp cfg pubKeys hPk none χ) =
              stdHssXorOpOpt ssRec₂ (decompPubOp cfg pubKeys hPk none χ) := by
            ext ⟨a, b', ⟨⟨reg, w⟩, rc⟩, D⟩
            by_cases hm : (reg .H_ss).1.1 = xStar.1
            · have h1 : stdHssXorOpOpt ssRec₁ (decompPubOp cfg pubKeys hPk none χ)
                  (a, b', ((reg, w), rc), D) = 0 :=
                hmid_z _ (by simp [Function.update_self, hm])
              have h2 : stdHssXorOpOpt ssRec₂ (decompPubOp cfg pubKeys hPk none χ)
                  (a, b', ((reg, w), rc), D) = 0 :=
                hmid_z _ (by simp [Function.update_self, hm])
              exact h1.trans h2.symm
            · have hfn : ssRec₁ D (reg .H_ss).1 = ssRec₂ D (reg .H_ss).1 := by
                dsimp only [ssRec₁, ssRec₂, ssFnRecOpt]
                have hne_ss : (reg .H_ss).1 ≠ smp.challengeSsKey cfg hCt :=
                  fun e => hm (congrArg Prod.fst e)
                have hidx : firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk (some xStar) D
                      (reg .H_ss).1.1 (reg .H_ss).1.2 =
                    firstPublishedIdxNotCtStarOpt cfg pubKeys ctStar hCt hPk none D
                      (reg .H_ss).1.1 (reg .H_ss).1.2 := by
                  unfold firstPublishedIdxNotCtStarOpt
                  refine congrArg (fun p => (List.finRange M).find? p) (funext fun idx => ?_)
                  dsimp only
                  have hne_fo : some ((reg .H_ss).1.1, cfg.codec.toPkHashEquiv (hPk (pubKeys idx))) ≠ some xStar :=
                    fun e => hm (congrArg Prod.fst (Option.some.inj e))
                  simp [hne_fo]
                simp [hne_ss, hidx]
              change decompPubOp cfg pubKeys hPk none χ
                  (a, b', ((Function.update reg .H_ss ((reg .H_ss).1, (reg .H_ss).2 ^^^ ssRec₁ D (reg .H_ss).1), w), rc), D) =
                decompPubOp cfg pubKeys hPk none χ
                  (a, b', ((Function.update reg .H_ss ((reg .H_ss).1, (reg .H_ss).2 ^^^ ssRec₂ D (reg .H_ss).1), w), rc), D)
              rw [hfn]
          dsimp only [hss₁, hss₂, implCompHssStepOpt, LinearMap.comp_apply]
          rw [decompPubOp_some_eq_none_of_ss_zero cfg pubKeys hPk xStar χ hχ_z, hss_eq]
          refine decompPubOp_some_eq_none_of_ss_zero cfg pubKeys hPk xStar _ fun t ht => ?_
          exact hmid_z _ (by simp [Function.update_self, ht])
        | _ => simp [isFoOrSs] at hj)
    refine ho2h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hcs := list_sum_le_sqrt_mul_sum_sq ((schedMatchingPos A pv isFoOrSs).map fun pos =>
      ‖foSsMsgOrAncProj xStar (schedIdAt A pv pos)
        (mixedStateBeforePos A pv xStar H_rest foComp hss₂ recOp init₁ pos)‖)
    refine hcs.trans ?_
    rw [List.length_map, schedMatchingPos_foSs_length A pv, List.map_map]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _))
    have hsum_fin : ∀ (L : List (Fin (qD + 1) × ℕ)) (hL : L.length = q),
        (L.map fun pos => ‖foSsMsgOrAncProj xStar (schedIdAt A pv pos)
          (mixedStateBeforePos A pv xStar H_rest foComp hss₂ recOp init₁ pos)‖ ^ 2).sum =
        ∑ k : Fin q, ‖foSsMsgProj smp.mStar (schedIdAt A pv (L[k.val]'(by omega)))
          (mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ (L[k.val]'(by omega)))‖ ^ 2 := by
      intro L hL
      have hterm : ∀ pos, ‖foSsMsgOrAncProj xStar (schedIdAt A pv pos)
            (mixedStateBeforePos A pv xStar H_rest foComp hss₂ recOp init₁ pos)‖ ^ 2 =
          ‖foSsMsgProj smp.mStar (schedIdAt A pv pos)
            (mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos)‖ ^ 2 := by
        intro pos
        have hrel := hswap.2 pos
        rw [QState.norm_sq_eq, QState.norm_sq_eq]
        let e : ImplBasis T m qD W ≃ ImplBasis T m qD W :=
          ⟨fun ⟨a, p⟩ => (swapVal xStar a0 a, p), fun ⟨a, p⟩ => (swapVal xStar a0 a, p),
           fun ⟨a, _⟩ => by simp [swapVal_involutive], fun ⟨a, _⟩ => by simp [swapVal_involutive]⟩
        refine Fintype.sum_equiv e _ _ fun ⟨a, b', z, D⟩ => ?_
        by_cases ha : a = xStar
        · rw [ha]
          have hval := hrel.2.2 b' z D
          have hl_eq : foSsMsgOrAncProj xStar (schedIdAt A pv pos)
              (mixedStateBeforePos A pv xStar H_rest foComp hss₂ recOp init₁ pos) (xStar, b', z, D) =
            foSsMsgProj smp.mStar (schedIdAt A pv pos)
              (mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos) (a0, b', z, D) := by
            simp only [foSsMsgOrAncProj, foSsMsgProj, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hval]
            by_cases hf : schedIdAt A pv pos = .H_FO <;>
              simp [hf, xStar, HonestSample.challengeFoKey] <;> rfl
          have he_eq : e (xStar, b', z, D) = (a0, b', z, D) := by
            change (Equiv.swap xStar a0 xStar, b', z, D) = (a0, b', z, D)
            rw [Equiv.swap_apply_left]
          rw [he_eq, hl_eq]
        · have hz1 := hrel.1 a b' z D ha
          have hz2 : mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos
              (swapVal xStar a0 a, b', z, D) = 0 := by
            by_cases ha0 : a = a0
            · rw [ha0]; change mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos
                (Equiv.swap xStar a0 a0, b', z, D) = 0
              rw [Equiv.swap_apply_right]; exact hrel.2.1 xStar b' z D (fun e => ha (ha0.trans e.symm))
            · change mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos
                (Equiv.swap xStar a0 a, b', z, D) = 0
              rw [Equiv.swap_apply_of_ne_of_ne ha ha0]; exact hrel.2.1 a b' z D ha0
          change ‖foSsMsgOrAncProj xStar (schedIdAt A pv pos)
              (mixedStateBeforePos A pv xStar H_rest foComp hss₂ recOp init₁ pos) (a, b', z, D)‖ ^ 2 =
            ‖foSsMsgProj smp.mStar (schedIdAt A pv pos)
              (mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos) (swapVal xStar a0 a, b', z, D)‖ ^ 2
          have hl : foSsMsgOrAncProj xStar (schedIdAt A pv pos)
              (mixedStateBeforePos A pv xStar H_rest foComp hss₂ recOp init₁ pos) (a, b', z, D) = 0 := by
            simp only [foSsMsgOrAncProj, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hz1]; split_ifs <;> rfl
          have hr : foSsMsgProj smp.mStar (schedIdAt A pv pos)
              (mixedStateBeforePos A pv a0 H_rest foComp hss₂ recOp init₂ pos) (swapVal xStar a0 a, b', z, D) = 0 := by
            simp only [foSsMsgProj, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hz2]; split_ifs <;> rfl
          rw [hl, hr]
      have hmap_f : ∀ (xs : List (Fin (qD + 1) × ℕ)) (f : Fin (qD + 1) × ℕ → ℝ),
          (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := fun xs f => by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons]
          change f x + (xs.map f).sum = ∑ i : Fin (xs.length + 1), f (x :: xs)[i.val]
          rw [Fin.sum_univ_succ]
          exact congrArg (f x + ·) (by simpa only [List.getElem_cons_succ, Fin.val_succ] using ih)
      rw [hmap_f]
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => hterm (L[i.val]))
    exact (hsum_fin (schedMatchingPos A pv isFoOrSs) (schedMatchingPos_foSs_length A pv)).trans <|
      Finset.sum_congr rfl fun _ _ => by
        dsimp only [implG2bStateBeforeRaw, H_rest, recOp, ctStarD, pv, qStar, ctStar, pubKeys]
        rw [hkdf_eq]; rfl
  -- Average over `honestSampleDist × (hCt, hPk, hQ)` and push to `implOwDist`, then apply Jensen.
  let P := HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Ct → BitVec m)
  let μFull : PMF P :=
    (honestSampleDist cfg).bind fun smp =>
    (uniform (T.Ct → BitVec m)).bind fun hCt =>
    (uniform (T.Pk → BitVec m)).bind fun hPk =>
    (uniform (T.Ct → BitVec m)).bind fun hQ =>
      PMF.pure (smp, hCt, hPk, hQ)
  let F1 (p : P) : ℝ :=
    if pkHashNoColl cfg p.1 p.2.2.1 then
      measProb (implCompOutProj A (honestView cfg p.1 b))
        (implCompRecState cfg A b p.1 p.2.1 p.2.2.1 p.2.2.2)
    else 0
  let F2 (p : P) : ℝ :=
    if pkHashNoColl cfg p.1 p.2.2.1 then
      let qStar := p.1.challengeQuery cfg b
      let pubKeys := fun j => (p.1.pubKeys cfg j).2
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
      measProb (implCompOutProj A pv)
        (implG2bStateRaw cfg A b pubKeys (p.1.challengeCt cfg)
          p.1.ssStarBits p.1.kStarBits p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
    else 0
  let OwF (p : P) : ℝ :=
    owSum (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg) p.1.mStar
      p.1.ssStarBits p.1.kStarBits p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2
  have hF1 : ∀ p, 0 ≤ F1 p ∧ F1 p ≤ 1 := fun p => by
    dsimp only [F1]; split_ifs
    · refine ⟨measProb_nonneg _ _, measProb_le_one
        (liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _))) ?_⟩
      rw [implCompRecState, mixedStateAtAux2_norm A _ _ _ (progCompO_isUnitary m _ _)
        (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
        norm_mixedInitState_ihq]
    · exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ p, 0 ≤ F2 p ∧ F2 p ≤ 1 := fun p => by
    dsimp only [F2]; split_ifs
    · refine ⟨measProb_nonneg _ _, measProb_le_one
        (liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _))) ?_⟩
      rw [implG2bStateRaw, mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
        (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
        norm_mixedInitState_ihq]
    · exact ⟨le_rfl, zero_le_one⟩
  have hOw_nn : ∀ p, 0 ≤ OwF p := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOw_le : ∀ p, OwF p ≤ (q : ℝ) := fun p => by
    dsimp only [OwF, owSum]
    refine (Finset.sum_le_sum (g := fun _ : Fin q => (1 : ℝ)) fun k _ => ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
    refine (measProb_le_one
      (⟨by ext ψ t; simp only [LinearMap.comp_apply, foSsMsgProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl,
        fun ψ φ => by
          simp only [QState.inner_eq_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          simp only [foSsMsgProj, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> simp⟩) ?_)
    refine le_of_eq ?_
    rw [implG2bStateBeforeRaw, mixedStateBeforePos_norm A _ _ _ (compO_isUnitary m)
      (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
      norm_mixedInitState_ihq]
  have havg_eq : ∀ (F : P → ℝ), (∀ p, 0 ≤ F p ∧ F p ≤ 1) →
      honestSampleAvg cfg (fun smp =>
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          (∑ hQ : T.Ct → BitVec m, F (smp, hCt, hPk, hQ)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) =
      ∑' p : P, (μFull p).toReal * F p := fun F hF => by
    unfold honestSampleAvg
    have hsum_inner : ∀ smp,
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          (∑ hQ : T.Ct → BitVec m, F (smp, hCt, hPk, hQ)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)) /
        ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) =
        (((uniform (T.Ct → BitVec m)).bind fun hCt =>
          (uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Ct → BitVec m)).bind fun hQ =>
            bernoulliPMF (F (smp, hCt, hPk, hQ)) (hF _).1 (hF _).2) true).toReal := fun smp => by
      have hpos : ∀ {α : Type} [Fintype α] [Nonempty α],
          (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hmid : ∀ hCt, (((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Ct → BitVec m)).bind fun hQ =>
            bernoulliPMF (F (smp, hCt, hPk, hQ)) (hF _).1 (hF _).2) true).toReal =
          (∑ hPk, (∑ hQ, F (smp, hCt, hPk, hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)) /
            (Fintype.card (T.Pk → BitVec m) : ℝ) := fun hCt => by
        rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
        simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          pmfBind_bernoulli_true_toReal _ _ (fun hQ => hF _),
          uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ← Finset.mul_sum, inv_mul_eq_div]
        exact congrArg (· / _) (Finset.sum_div _ _ _)
      simp_rw [hmid, ← Finset.mul_sum, inv_mul_eq_div, ← Finset.sum_div, div_div, mul_comm]
    have h1 : ∑' smp, (honestSampleDist cfg smp).toReal *
        (((uniform (T.Ct → BitVec m)).bind fun hCt =>
          (uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Ct → BitVec m)).bind fun hQ =>
            bernoulliPMF (F (smp, hCt, hPk, hQ)) (hF _).1 (hF _).2) true).toReal =
        ((μFull.bind fun p => bernoulliPMF (F p) (hF p).1 (hF p).2) true).toReal := by
      have hbind : μFull.bind (fun p => bernoulliPMF (F p) (hF p).1 (hF p).2) =
          (honestSampleDist cfg).bind fun smp =>
          (uniform (T.Ct → BitVec m)).bind fun hCt =>
          (uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Ct → BitVec m)).bind fun hQ =>
            bernoulliPMF (F (smp, hCt, hPk, hQ)) (hF _).1 (hF _).2 := by
        simp only [μFull, PMF.bind_bind, PMF.pure_bind]
      rw [hbind, PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun smp => by rw [ENNReal.toReal_mul]
    rw [show (∑' smp, (honestSampleDist cfg smp).toReal * _) = _ from
      tsum_congr fun smp => congrArg ((honestSampleDist cfg smp).toReal * ·) (hsum_inner smp), h1,
      PMF.bind_apply, ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    exact tsum_congr fun p => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
  have h1_eq : probImplCompRecorded cfg A b = ∑' p : P, (μFull p).toReal * F1 p := by
    rw [← havg_eq F1 hF1]; unfold probImplCompRecorded honestSampleAvg
    exact tsum_congr fun smp => congrArg _ (congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
      Finset.sum_congr rfl fun hPk _ => by
        dsimp only [F1]; split_ifs <;> simp))
  have h2_eq : probImplG2b cfg A b = ∑' p : P, (μFull p).toReal * F2 p := by
    rw [← havg_eq F2 hF2]; unfold probImplG2b honestSampleAvg
    exact tsum_congr fun smp => congrArg _ (congrArg (· / _) (Finset.sum_congr rfl fun hCt _ =>
      Finset.sum_congr rfl fun hPk _ => by
        dsimp only [F2]; split_ifs <;> simp))
  rw [h1_eq, h2_eq]
  have hdiff_le : |(∑' p : P, (μFull p).toReal * F1 p) - (∑' p : P, (μFull p).toReal * F2 p)| ≤
      ∑' p : P, (μFull p).toReal * (2 * Real.sqrt ((q : ℝ) * OwF p)) := by
    have hsF : ∀ H : P → ℝ, (∀ p, 0 ≤ H p ∧ H p ≤ 1) →
        Summable fun p => (μFull p).toReal * H p := fun H hH =>
      (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (ENNReal.tsum_le_tsum fun p => by
          simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH p).2) (μFull p)).trans_eq
          μFull.tsum_coe)).congr fun p => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH p).1]
    have hOwS : Summable fun p => (μFull p).toReal * (2 * Real.sqrt ((q : ℝ) * OwF p)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun p => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hOw_le p) (Nat.cast_nonneg _))).trans_eq
            (Real.sqrt_mul_self (Nat.cast_nonneg _))) (by norm_num)) ENNReal.toReal_nonneg)
        ((ENNReal.summable_toReal (by rw [μFull.tsum_coe]; exact ENNReal.one_ne_top)).mul_right _)
    rw [← (hsF F1 hF1).tsum_sub (hsF F2 hF2)]
    have hpt_f : ∀ p : P, |F1 p - F2 p| ≤ 2 * Real.sqrt ((q : ℝ) * OwF p) := fun p => by
      dsimp only [F1, F2, OwF]
      by_cases hnc : pkHashNoColl cfg p.1 p.2.2.1
      · simp only [hnc, ↓reduceIte]; exact hpt p.1 p.2.1 p.2.2.1 p.2.2.2
      · simp only [hnc, ↓reduceIte, sub_self, abs_zero]; positivity
    have hsub := (hsF F1 hF1).sub (hsF F2 hF2)
    calc |∑' p, ((μFull p).toReal * F1 p - (μFull p).toReal * F2 p)|
        ≤ ∑' p, (μFull p).toReal * |F1 p - F2 p| :=
          (le_of_eq (Real.norm_eq_abs _).symm).trans
            ((norm_tsum_le_tsum_norm hsub.norm).trans_eq (tsum_congr fun p => by
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]))
      _ ≤ ∑' p, (μFull p).toReal * (2 * Real.sqrt ((q : ℝ) * OwF p)) :=
          Summable.tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left (hpt_f p) ENNReal.toReal_nonneg)
            (hsub.norm.congr fun p => by
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
            hOwS
  -- Push `μFull` to `implOwDist` and apply `jensen_sqrt_pmf_le`.
  let φ : P → MLWRInstance T.Seed Sample M × T.Msg × T.FoRand × BitVec m × BitVec m ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m) := fun ⟨smp, hCt, hPk, hQ⟩ =>
    (⟨fun j => smp.rhoOf (cfg.diversifiers j),
      fun j => br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers j)))
        (br.secretEquiv smp.secretVec)⟩,
      smp.mStar, smp.rStar cfg, smp.ssStarBits, smp.kStarBits,
      smp.hDiv, hCt, smp.hSs, smp.hFb, hPk, smp.hKdf, hQ)
  have hmap : μFull.map φ = implOwDist cfg br := by
    unfold μFull honestSampleDist implOwDist implBind7Tables mlwrRealDist MLWRConfig.ofSeeded
    rw [br.secretDist_eq]
    simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
    refine congrArg (cfg.secretDist.bind ·) (funext fun s => ?_)
    have hrho := uniform_map_restrict_equiv_ihq (β := T.Seed) cfg.diversifiers_injective
    have hunif_eq : ∀ {α : Type} [Nonempty α] (i₁ i₂ : Fintype α),
        @uniform α i₁ _ = @uniform α i₂ _ := fun i₁ i₂ => by
      ext x; simp only [uniform_apply]
      exact congrArg (· ⁻¹) (congrArg Nat.cast ((@Fintype.card_eq _ _ i₁ i₂).mpr ⟨Equiv.refl _⟩))
    rw [hunif_eq _ _, ← hrho, PMF.bind_map]
    refine congrArg ((uniform (T.Div → T.Seed)).bind ·) (funext fun rhoOf => ?_)
    rw [hunif_eq _ _]
    refine congrArg ((uniform T.Msg).bind ·) (funext fun mStar => ?_)
    have hunif_map_eq : uniform T.FoRand = (uniform (BitVec m)).map cfg.codec.toFoRandEquiv := by
      ext r; rw [PMF.map_apply, tsum_eq_single (cfg.codec.toFoRandEquiv.symm r)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, uniform_apply]
        exact congrArg (· ⁻¹) (congrArg Nat.cast
          (Fintype.card_congr cfg.codec.toFoRandEquiv).symm)
      · intro b' hb'; simp [show r ≠ cfg.codec.toFoRandEquiv b' from
          fun e => hb' (cfg.codec.toFoRandEquiv.injective (by simp [e]))]
    rw [hunif_eq _ _, hunif_map_eq, PMF.bind_map]
    refine congrArg ((uniform (BitVec m)).bind ·) (funext fun rBits =>
      congrArg ((uniform (BitVec m)).bind ·) (funext fun ssBits =>
        congrArg ((uniform (BitVec m)).bind ·) (funext fun kBits => ?_)))
    rw [hunif_eq _ _]
    refine congrArg ((uniform (LiveDivTbl T m)).bind ·) (funext fun hDiv => ?_)
    trans ((uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          PMF.pure (φ (⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩,
            hCt, hPk, hQ)))
    · refine pmf_bind_unif_congr_ihq _ _ fun _ =>
        pmf_bind_unif_congr_ihq _ _ fun _ =>
        pmf_bind_unif_congr_ihq _ _ fun _ =>
        pmf_bind_unif_congr_ihq _ _ fun _ =>
        pmf_bind_unif_congr_ihq _ _ fun _ =>
        pmf_bind_unif_congr_ihq _ _ fun _ => rfl
    · exact pmf_bind_reorder6_ihq
        (uniform (LiveSsTbl T m)) (uniform (LiveFbTbl T m)) (uniform (LiveKdfTbl T m))
        (uniform (T.Ct → BitVec m)) (uniform (T.Pk → BitVec m)) (uniform (T.Ct → BitVec m))
        fun hSs hFb hKdf hCt hPk hQ =>
          PMF.pure (φ (⟨s, rhoOf, mStar, rBits, ssBits, kBits, hDiv, hSs, hFb, hKdf⟩,
            hCt, hPk, hQ))
  let fRaw (x : MLWRInstance T.Seed Sample M × T.Msg × T.FoRand × BitVec m × BitVec m ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m)) : ℝ :=
    let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ⟩ := x
    owSum (fun j => br.encodePk (inst.1 j) (inst.2 j))
      (br.encodeCt (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
        (br.genSecret rStar) mStar))
      mStar ssStarBits kStarBits hDiv hCt hSs hFb hPk hKdf hQ
  have hf_nn : ∀ x, 0 ≤ fRaw x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hOw_eq : ∀ p : P, OwF p = fRaw (φ p) := fun ⟨smp, hCt, hPk, hQ⟩ => by
    have hpk : (fun j => br.encodePk (smp.rhoOf (cfg.diversifiers j))
        (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers j)))
          (br.secretEquiv smp.secretVec))) = fun j => (smp.pubKeys cfg j).2 :=
      funext fun j => (br.derivePk_eq_encodePk smp.secretVec (smp.rhoOf (cfg.diversifiers j))).symm
    have hct : br.encodeCt (br.pke.encrypt (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
        (br.pke.keyCfg.roundProd (br.genMat (smp.rhoOf (cfg.diversifiers cfg.challengeIdx)))
          (br.secretEquiv smp.secretVec)) (br.genSecret (smp.rStar cfg)) smp.mStar) =
        smp.challengeCt cfg :=
      (br.encrypt_eq_pkeEncrypt smp.secretVec (smp.rhoOf (cfg.diversifiers cfg.challengeIdx))
        (smp.rStar cfg) smp.mStar).symm
    dsimp only [OwF, fRaw, φ]; rw [hpk, hct]
  have hpush : ∑' p : P, (μFull p).toReal * (2 * Real.sqrt ((q : ℝ) * OwF p)) =
      2 * Real.sqrt (q : ℝ) * ∑' x, (implOwDist cfg br x).toReal * Real.sqrt (fRaw x) := by
    have hg : ∀ p : P, (μFull p).toReal * (2 * Real.sqrt ((q : ℝ) * OwF p)) =
        2 * Real.sqrt (q : ℝ) * ((μFull p).toReal * Real.sqrt (fRaw (φ p))) := fun p => by
      rw [hOw_eq p, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    simp_rw [hg, tsum_mul_left]; congr 1
    rw [← hmap]
    have hL : ∑' p : P, (μFull p).toReal * Real.sqrt (fRaw (φ p)) =
        (∑' p : P, μFull p * ENNReal.ofReal (Real.sqrt (fRaw (φ p)))).toReal := by
      rw [ENNReal.tsum_toReal_eq fun p => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ p)) ENNReal.ofReal_ne_top]
      exact tsum_congr fun p => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    have hR : ∑' x, (μFull.map φ x).toReal * Real.sqrt (fRaw x) =
        (∑' x, (μFull.map φ x) * ENNReal.ofReal (Real.sqrt (fRaw x))).toReal := by
      rw [ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ x)) ENNReal.ofReal_ne_top]
      exact tsum_congr fun x => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rw [hL, hR]; congr 1
    let _ := Classical.decEq (MLWRInstance T.Seed Sample M × T.Msg × T.FoRand × BitVec m × BitVec m ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m))
    have hterm_map : ∀ x, (μFull.map φ x) * ENNReal.ofReal (Real.sqrt (fRaw x)) =
        ∑' p : P, (if x = φ p then μFull p else 0) * ENNReal.ofReal (Real.sqrt (fRaw x)) := fun x => by
      rw [PMF.map_apply, ENNReal.tsum_mul_right]
    simp_rw [hterm_map]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun p => ?_
    rw [tsum_eq_single (φ p)]
    · rw [ite_eq_left rfl]
    · intro x hx; rw [ite_eq_right hx, zero_mul]
  have hwin : (((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
          ((implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqPos).guess inst
            (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal =
      (∑' x, (implOwDist cfg br x).toReal * fRaw x) / (q : ℝ) := by
    have hrew : ((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
          ((implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqPos).guess inst
            (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) =
      (implOwDist cfg br).bind fun x =>
        let ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ⟩ := x
        let pubKeys := fun j => br.encodePk (inst.1 j) (inst.2 j)
        let ctStar := br.encodeCt (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx))
          (inst.2 cfg.challengeIdx) (br.genSecret rStar) mStar)
        let kStar := cfg.codec.toAeadKeyEquiv kStarBits
        let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
        let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
        let hlen := schedMatchingPos_foSs_length A pv
        (uniform (Fin q)).bind fun kIdx =>
          let pos := (schedMatchingPos A pv isFoOrSs)[kIdx.val]'(by omega)
          let φ := implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
            hDiv hCt hSs hFb hPk hKdf hQ pos
          (measureFoSsMsgPMF (schedIdAt A pv pos) φ (by
            dsimp only [φ, implG2bStateBeforeRaw]
            rw [mixedStateBeforePos_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])).map fun m' => decide (mStar = m') := by
      unfold implOwDist implOwCpaAdversary implBind7Tables
      simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind]; rfl
    rw [hrew, PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true)), ← tsum_div_const]
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul, mul_div_assoc]; congr 1
    rcases x with ⟨inst, mStar, rStar, ssStarBits, kStarBits, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ⟩
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    let pubKeys := fun j => br.encodePk (inst.1 j) (inst.2 j)
    let ctStar := br.encodeCt (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx))
      (inst.2 cfg.challengeIdx) (br.genSecret rStar) mStar)
    let kStar := cfg.codec.toAeadKeyEquiv kStarBits
    let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let hlen := schedMatchingPos_foSs_length A pv
    have hk_eq : ∀ kIdx : Fin q,
        let pos := (schedMatchingPos A pv isFoOrSs)[kIdx.val]'(by omega)
        let φ := implG2bStateBeforeRaw cfg A b pubKeys ctStar ssStarBits kStarBits
          hDiv hCt hSs hFb hPk hKdf hQ pos
        ((uniform (Fin q)) kIdx *
          ((measureFoSsMsgPMF (schedIdAt A pv pos) φ (by
            dsimp only [φ, implG2bStateBeforeRaw]
            rw [mixedStateBeforePos_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])).map (fun m' => decide (mStar = m')) true)).toReal =
        (q : ℝ)⁻¹ * ‖foSsMsgProj mStar (schedIdAt A pv pos) φ‖ ^ 2 := fun kIdx => by
      dsimp only
      rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fin, measureFoSsMsgPMF_eq_toReal]
    rw [Finset.sum_congr rfl fun kIdx _ => hk_eq kIdx, ← Finset.mul_sum, inv_mul_eq_div]
  refine hdiff_le.trans (hpush.trans_le ?_)
  have hcs_jensen : ∑' x, (implOwDist cfg br x).toReal * Real.sqrt (fRaw x) ≤
      Real.sqrt (∑' x, (implOwDist cfg br x).toReal * fRaw x) := by
    let _ : Fintype (MLWRInstance T.Seed Sample M × T.Msg × T.FoRand × BitVec m × BitVec m ×
        LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
        (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m)) := by
      have : Fintype (LiveDivTbl T m) := Pi.instFintype
      have : Fintype (T.Ct → BitVec m) := Pi.instFintype
      have : Fintype (LiveSsTbl T m) := Pi.instFintype
      have : Fintype (LiveFbTbl T m) := Pi.instFintype
      have : Fintype (T.Pk → BitVec m) := Pi.instFintype
      have : Fintype (LiveKdfTbl T m) := @Pi.instFintype _ _ _ _ (fun _ => inferInstance)
      exact instFintypeProd _ _
    rw [tsum_fintype, tsum_fintype]
    exact jensen_sqrt_pmf_le (implOwDist cfg br) fRaw hf_nn
  refine (mul_le_mul_of_nonneg_left hcs_jensen (by positivity)).trans_eq ?_
  rw [hwin, Real.sqrt_div (tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hf_nn x))]
  have hsqrt_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hmul_sq : (q : ℝ) / Real.sqrt (q : ℝ) = Real.sqrt (q : ℝ) := by
    rw [div_eq_iff hsqrt_ne]; exact (Real.mul_self_sqrt hq_pos.le).symm
  calc 2 * Real.sqrt (q : ℝ) * Real.sqrt (∑' x, (implOwDist cfg br x).toReal * fRaw x)
      = 2 * ((q : ℝ) / Real.sqrt (q : ℝ)) * Real.sqrt (∑' x, (implOwDist cfg br x).toReal * fRaw x) := by
          rw [hmul_sq]
    _ = 2 * (q : ℝ) * (Real.sqrt (∑' x, (implOwDist cfg br x).toReal * fRaw x) / Real.sqrt (q : ℝ)) := by
          ring

/-- Decap response in Game 2d_clean: guards different-`epk` challenge forgeries and reads
unprogrammed `hKdf` everywhere else (100% `ssStar`-free). -/
noncomputable def decapRespG2d (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (qStar : DecapQuery T) (kStar : T.AeadKey) (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hKdf : LiveKdfTbl T m) (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m) : U12Outcome T.Note :=
  if q.ctX = qStar.ctX then
    if q.epk = qStar.epk then
      if q.aeadCt = qStar.aeadCt then .botStage1
      else match cfg.alg.aeadDecrypt kStar q.aeadCt with
      | none => .botStage1
      | some pt =>
        if cfg.alg.extractDiv pt = cfg.diversifiers cfg.challengeIdx then
          match cfg.alg.checkNote cfg.ivkC q.epk pt with
          | none => .botStage2
          | some n => .note n
        else .botStage1
    else .botStage1
  else implicitHqRecordedOracle cfg pubKeys qStar hQ hPk hKdf D q

/-- Decap response in Game 3: rejects every `q.ctX = qStar.ctX` with `.botStage1` and runs
secret-free, `kStar`-free, `ssStar`-free `implicitHqRecordedOracle` elsewhere. -/
noncomputable def decapRespG3 (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (qStar : DecapQuery T) (hQ : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
    (hKdf : LiveKdfTbl T m) (q : DecapQuery T) (D : DB (T.Msg × T.PkHash) m) : U12Outcome T.Note :=
  if q.ctX = qStar.ctX then .botStage1
  else implicitHqRecordedOracle cfg pubKeys qStar hQ hPk hKdf D q

/-- Raw Game 2d_clean state (100% `ssStar`-free, `secretVec`-free, `mStar`-free, `rStar`-free). -/
noncomputable def implG2dStateRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (kStarBits : BitVec m)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) : ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let kStar := cfg.codec.toAeadKeyEquiv kStarBits
  let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let a0 := dummyAnchor cfg
  let foOp := compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
    (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
  let hssOp := implCompHssStepOpt cfg pubKeys hPk none
    (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let recOp := implRecUnitary A pv (decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf)
  mixedStateAtAux2 A pv a0 (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp hssOp recOp
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO a0) qD (le_refl qD)

/-- Raw Game 3 state (100% `kStar`-free, `ssStar`-free, `secretVec`-free, `mStar`-free,
`rStar`-free, `msgEnum`-free). -/
noncomputable def implG3StateRaw (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt)
    (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
    (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hKdf : LiveKdfTbl T m)
    (hQ : T.Ct → BitVec m) : ISt (T := T) (m := m) (qD := qD) (W := W) :=
  let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
  let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
  let a0 := dummyAnchor cfg
  let foOp := compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
    (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
  let hssOp := implCompHssStepOpt cfg pubKeys hPk none
    (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
  let recOp := implRecUnitary A pv (decapRespG3 cfg pubKeys qStar hQ hPk hKdf)
  mixedStateAtAux2 A pv a0 (implOtherTablesRaw hDiv hCt hFb hPk hKdf) foOp hssOp recOp
    (mixedInitState (A.toInteractiveQAlg pv) .H_FO a0) qD (le_refl qD)

/-- Acceptance probability of `ssStar`-free Game 2d_clean. -/
private noncomputable def probImplG2dClean (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          let qStar := smp.challengeQuery cfg b
          let pv : PublicView T M := ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          measProb (implCompOutProj A pv)
            (implG2dStateRaw cfg A b (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
              smp.kStarBits smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))

/-- Acceptance probability of Game 3 (completely secret-free, `mStar`-free, `rStar`-free,
`ssStar`-free, `kStar`-free, `msgEnum`-free oracle simulation). -/
noncomputable def probImplG3 (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  honestSampleAvg cfg fun smp =>
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          let qStar := smp.challengeQuery cfg b
          let pv : PublicView T M := ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC, qStar⟩
          measProb (implCompOutProj A pv)
            (implG3StateRaw cfg A (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
              (smp.challengeAeadCt cfg b) smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) /
    ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem compO_recPred_comm
    (P : (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) → Prop) [DecidablePred P]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    compO m (recPredOp P ψ) = recPredOp P (compO m ψ) := by
  ext ⟨x, y, ⟨s, rc⟩, D⟩
  change compOLocal m (WithLp.toLp 2 fun p =>
      if P rc then ψ (x, p.1, (s, rc), Function.update D x p.2) else 0) (y, D x) =
    if P rc then compOLocal m (WithLp.toLp 2 fun p =>
      ψ (x, p.1, (s, rc), Function.update D x p.2)) (y, D x) else 0
  by_cases h : P rc
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hz : (WithLp.toLp 2 fun _ : BitVec m × Option (BitVec m) => (0 : ℂ)) = 0 := rfl
    rw [hz, map_zero]; rfl

/-- Zero out `hKdf` entries whose shared-secret slot equals `ss`. -/
private def maskSsStar (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m) : LiveKdfTbl T m :=
  fun t => if t.2.2 = ss then 0#m else hKdf t

/-- Public-key-only formulation of `pkHashNoColl` (no `secretVec` dependency). -/
def pkHashNoCollPub (cfg : HonestQromConfig T M m) (pubKeys : Fin M → T.Pk)
    (hPk : T.Pk → BitVec m) : Prop :=
  Function.Injective fun j : Fin M =>
    cfg.codec.toPkHashEquiv (hPk (pubKeys j))

instance instDecidablePkHashNoCollPub (cfg : HonestQromConfig T M m)
    (pubKeys : Fin M → T.Pk) (hPk : T.Pk → BitVec m) :
    Decidable (pkHashNoCollPub cfg pubKeys hPk) :=
  letI : DecidableEq T.PkHash := T.decEqPkHash
  inferInstanceAs (Decidable (Function.Injective _))

omit [Fintype T.Div] [Fintype T.Ct] [Fintype T.Pk] [Fintype T.ClassicalSS] [Fintype T.Epk]
  [Fintype T.AeadCt] [Fintype T.Note] [Fintype W] [DecidableEq W]
  [Fintype T.Msg] [Fintype T.PkHash] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Msg] [DecidableEq T.PkHash] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem pkHashNoColl_iff_pub (cfg : HonestQromConfig T M m) (smp : HonestSample T m)
    (hPk : T.Pk → BitVec m) :
    pkHashNoColl cfg smp hPk ↔ pkHashNoCollPub cfg (fun j => (smp.pubKeys cfg j).2) hPk :=
  Iff.rfl

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [Fintype T.SharedSecret] [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk]
  [DecidableEq T.CtHash] in
private theorem recHitProj_isProj (Bad : DecapQuery T → Prop) [DecidablePred Bad] :
    IsProj (recHitProj (T := T) (m := m) (qD := qD) (W := W) Bad) :=
  recPredOp_isProj (fun rc => ∃ r : Fin qD, ∃ p, rc r = some p ∧ Bad p.1)

omit [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
/-- The lifted output measurement projector `implCompOutProj A pv` is an orthogonal projector. -/
theorem implCompOutProj_isProj (A : InteractiveXiphosQAdv T M m qD W)
    (pv : PublicView T M) :
    IsProj (implCompOutProj A pv) :=
  liftAdvOp_isProj (liftRight2_isProj (mixedPurifiedOutProj_isProj _))

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem recHitProj_or_le (B₁ B₂ : DecapQuery T → Prop) [DecidablePred B₁] [DecidablePred B₂]
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) :
    measProb (recHitProj (fun q => B₁ q ∨ B₂ q)) ψ ≤
      measProb (recHitProj B₁) ψ + measProb (recHitProj B₂) ψ := by
  unfold measProb; simp_rw [QState.norm_sq_eq]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  change ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ (B₁ p.1 ∨ B₂ p.1) then ψ t else 0)‖ ^ 2 ≤
    ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ B₁ p.1 then ψ t else 0)‖ ^ 2 +
    ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ B₂ p.1 then ψ t else 0)‖ ^ 2
  by_cases h1 : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ B₁ p.1
  · have h12 : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ (B₁ p.1 ∨ B₂ p.1) :=
      let ⟨r, p, hr, hb⟩ := h1; ⟨r, p, hr, Or.inl hb⟩
    rw [ite_eq_left h1, ite_eq_left h12]; linarith [sq_nonneg ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ B₂ p.1 then ψ t else 0)‖]
  · by_cases h2 : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ B₂ p.1
    · have h12 : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ (B₁ p.1 ∨ B₂ p.1) :=
        let ⟨r, p, hr, hb⟩ := h2; ⟨r, p, hr, Or.inr hb⟩
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h12, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    · have h12 : ¬ ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ (B₁ p.1 ∨ B₂ p.1) :=
        fun ⟨r, p, hr, hb⟩ => hb.elim (fun ha => h1 ⟨r, p, hr, ha⟩) (fun ha => h2 ⟨r, p, hr, ha⟩)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem recHitProj_avg_ss_le (qStar : DecapQuery T) (hQ : T.Ct → BitVec m)
    (χ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hχ : ‖χ‖ = 1) :
    (∑ ssB : BitVec m,
      measProb (recHitProj (fun q => q.ctX ≠ qStar.ctX ∧ hQ q.ctX = ssB)) χ) / (2 ^ m : ℝ) ≤
      (qD : ℝ) / (2 ^ m : ℝ) := by
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold measProb; simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
  calc ∑ t, ∑ ssB : BitVec m,
          ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ (p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB)
            then χ t else 0)‖ ^ 2
      ≤ ∑ t, (qD : ℝ) * ‖χ t‖ ^ 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        let rc := t.2.2.1.2
        have hind : ∀ ssB : BitVec m,
            ‖(if ∃ r : Fin qD, ∃ p, rc r = some p ∧ (p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB)
              then χ t else 0)‖ ^ 2 ≤
            (∑ r : Fin qD, match rc r with
              | none => (0 : ℝ)
              | some p => if p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB then 1 else 0) * ‖χ t‖ ^ 2 := by
          intro ssB
          by_cases h : ∃ r : Fin qD, ∃ p, rc r = some p ∧ (p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB)
          · rcases h with ⟨r0, p0, hr0, hp0⟩
            have hge1 : (1 : ℝ) ≤ ∑ r : Fin qD, match rc r with
                | none => (0 : ℝ)
                | some p => if p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB then 1 else 0 := by
              have hle := Finset.single_le_sum (s := Finset.univ)
                (f := fun r : Fin qD => match rc r with
                  | none => (0 : ℝ)
                  | some p => if p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB then 1 else 0)
                (fun r _ => by cases rc r with | none => rfl | some p => dsimp only; split_ifs <;> norm_num)
                (Finset.mem_univ r0)
              simpa [hr0, hp0] using hle
            rw [ite_eq_left ⟨r0, p0, hr0, hp0⟩]
            nlinarith [sq_nonneg ‖χ t‖]
          · rw [ite_eq_right h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
            exact mul_nonneg (Finset.sum_nonneg fun r _ => by
              cases rc r with | none => rfl | some p => dsimp only; split_ifs <;> norm_num) (sq_nonneg _)
        refine (Finset.sum_le_sum fun ssB _ => hind ssB).trans ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [Finset.sum_comm]
        calc ∑ r : Fin qD, ∑ ssB : BitVec m, (match rc r with
                | none => (0 : ℝ)
                | some p => if p.1.ctX ≠ qStar.ctX ∧ hQ p.1.ctX = ssB then 1 else 0)
            ≤ ∑ _r : Fin qD, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
              cases rc r with
              | none => simp
              | some p =>
                by_cases hct : p.1.ctX ≠ qStar.ctX
                · simp [hct]
                · simp [hct]
          _ = (qD : ℝ) := by simp
    _ = (qD : ℝ) * ‖χ‖ ^ 2 := by rw [← Finset.mul_sum, QState.norm_sq_eq]
    _ = (qD : ℝ) := by rw [hχ, one_pow, mul_one]

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.CtHash] in
private theorem recHitProj_avg_hOn_le (cfg : HonestQromConfig T M m) (qStar : DecapQuery T)
    {εFresh : ℝ} (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh)
    (hε_nn : 0 ≤ εFresh) (χ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hχ : ‖χ‖ = 1) :
    (∑ hOn : T.ClassicalSS × T.Epk → BitVec m,
      measProb (recHitProj (fun q => isDiffEpkForgery qStar q ∧
        (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hOn (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk)))
          q.aeadCt).isSome)) χ) /
      (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ) ≤ (qD : ℝ) * εFresh := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have heval_avg : ∀ (u : T.ClassicalSS × T.Epk) (c : T.AeadCt),
      (∑ hOn : T.ClassicalSS × T.Epk → BitVec m,
        if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hOn u)) c).isSome then (1 : ℝ) else 0) /
        (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ) ≤ εFresh := fun u c => by
    let e : (T.ClassicalSS × T.Epk → BitVec m) ≃
        BitVec m × ({x : T.ClassicalSS × T.Epk // x ≠ u} → BitVec m) :=
      ⟨fun f => (f u, fun x => f x.1),
       fun p x => if h : x = u then p.1 else p.2 ⟨x, h⟩,
       fun f => by funext x; dsimp only; split_ifs with h; exact h ▸ rfl; rfl,
       fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by simp [hx])⟩
    have hsum : (∑ hOn : T.ClassicalSS × T.Epk → BitVec m,
        if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hOn u)) c).isSome then (1 : ℝ) else 0) =
        (Fintype.card ({x : T.ClassicalSS × T.Epk // x ≠ u} → BitVec m) : ℝ) *
        (∑ v : BitVec m,
          if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv v) c).isSome then (1 : ℝ) else 0) := by
      rw [Fintype.sum_equiv e
        (fun hOn => if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (hOn u)) c).isSome then (1 : ℝ) else 0)
        (fun p => if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv p.1) c).isSome then (1 : ℝ) else 0)
        fun _ => rfl, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun v _ => ?_).trans (Finset.mul_sum _ _ _).symm
      rw [show (∑ y : {x : T.ClassicalSS × T.Epk // x ≠ u} → BitVec m,
            if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv (v, y).1) c).isSome then (1 : ℝ) else 0) =
          ∑ _y : {x : T.ClassicalSS × T.Epk // x ≠ u} → BitVec m,
            if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv v) c).isSome then (1 : ℝ) else 0 from rfl,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_eq : (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ) =
        (Fintype.card (BitVec m) : ℝ) *
          (Fintype.card ({x : T.ClassicalSS × T.Epk // x ≠ u} → BitVec m) : ℝ) := by
      exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
    have hrest_ne : (Fintype.card ({x : T.ClassicalSS × T.Epk // x ≠ u} → BitVec m) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have hkey_eq : (∑ v : BitVec m,
        if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv v) c).isSome then (1 : ℝ) else 0) /
        (Fintype.card (BitVec m) : ℝ) = aeadFreshAcceptProb cfg.alg c := by
      let _ : Fintype T.AeadKey := T.fintypeAeadKey
      have hsum_k : (∑ v : BitVec m,
          if (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv v) c).isSome then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun k : T.AeadKey => (cfg.alg.aeadDecrypt k c).isSome).card : ℝ) := by
        rw [Fintype.sum_equiv cfg.codec.toAeadKeyEquiv _
          (fun k : T.AeadKey => if (cfg.alg.aeadDecrypt k c).isSome then (1 : ℝ) else 0)
          fun _ => rfl]
        simp [Finset.sum_boole]
      rw [hsum_k, Fintype.card_congr cfg.codec.toAeadKeyEquiv]; rfl
    rw [hsum, hcard_eq, mul_comm (Fintype.card (BitVec m) : ℝ),
      mul_div_mul_left _ _ hrest_ne, hkey_eq]
    exact hfresh c
  unfold measProb; simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm, Finset.sum_div]
  calc ∑ t, (∑ hOn : T.ClassicalSS × T.Epk → BitVec m,
          ‖(if ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧ (isDiffEpkForgery qStar p.1 ∧
              (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                (hOn (cfg.alg.kaAgree cfg.ivkC p.1.epk, p.1.epk))) p.1.aeadCt).isSome)
            then χ t else 0)‖ ^ 2) / (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ)
      ≤ ∑ t, ((qD : ℝ) * εFresh) * ‖χ t‖ ^ 2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        let rc := t.2.2.1.2
        let ind (hOn : T.ClassicalSS × T.Epk → BitVec m) (r : Fin qD) : ℝ :=
          match rc r with
          | none => 0
          | some p => if isDiffEpkForgery qStar p.1 ∧
              (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                (hOn (cfg.alg.kaAgree cfg.ivkC p.1.epk, p.1.epk))) p.1.aeadCt).isSome then 1 else 0
        have hind_le : ∀ hOn, ‖(if ∃ r : Fin qD, ∃ p, rc r = some p ∧ (isDiffEpkForgery qStar p.1 ∧
              (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                (hOn (cfg.alg.kaAgree cfg.ivkC p.1.epk, p.1.epk))) p.1.aeadCt).isSome)
            then χ t else 0)‖ ^ 2 ≤ (∑ r : Fin qD, ind hOn r) * ‖χ t‖ ^ 2 := fun hOn => by
          by_cases h : ∃ r : Fin qD, ∃ p, rc r = some p ∧ (isDiffEpkForgery qStar p.1 ∧
              (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                (hOn (cfg.alg.kaAgree cfg.ivkC p.1.epk, p.1.epk))) p.1.aeadCt).isSome)
          · rcases h with ⟨r0, p0, hr0, hp0⟩
            have hge1 : (1 : ℝ) ≤ ∑ r : Fin qD, ind hOn r := by
              have hle := Finset.single_le_sum (s := Finset.univ) (f := ind hOn)
                (fun r _ => by dsimp only [ind]; cases rc r with | none => rfl | some p => dsimp only; split_ifs <;> norm_num)
                (Finset.mem_univ r0)
              simpa [ind, hr0, hp0] using hle
            rw [ite_eq_left ⟨r0, p0, hr0, hp0⟩]; nlinarith [sq_nonneg ‖χ t‖]
          · rw [ite_eq_right h, norm_zero, zero_pow (by decide : 2 ≠ 0)]
            exact mul_nonneg (Finset.sum_nonneg fun r _ => by
              dsimp only [ind]; cases rc r with | none => rfl | some p => dsimp only; split_ifs <;> norm_num) (sq_nonneg _)
        calc (∑ hOn, _) / (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ)
            ≤ (∑ hOn, (∑ r : Fin qD, ind hOn r) * ‖χ t‖ ^ 2) /
                (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun hOn _ => hind_le hOn) hcard_pos.le
          _ = ((∑ r : Fin qD, ∑ hOn, ind hOn r) /
                (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ)) * ‖χ t‖ ^ 2 := by
              rw [← Finset.sum_mul, mul_div_right_comm, Finset.sum_comm]
          _ ≤ ((qD : ℝ) * εFresh) * ‖χ t‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [Finset.sum_div]
              calc ∑ r : Fin qD, (∑ hOn, ind hOn r) / (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ)
                  ≤ ∑ _r : Fin qD, εFresh := Finset.sum_le_sum fun r _ => by
                    dsimp only [ind]
                    cases rc r with
                    | none => simpa using hε_nn
                    | some p =>
                      by_cases hdf : isDiffEpkForgery qStar p.1
                      · simpa [hdf] using heval_avg (cfg.alg.kaAgree cfg.ivkC p.1.epk, p.1.epk) p.1.aeadCt
                      · simpa [hdf] using hε_nn
                _ = (qD : ℝ) * εFresh := by simp
    _ = ((qD : ℝ) * εFresh) * ‖χ‖ ^ 2 := by rw [← Finset.mul_sum, QState.norm_sq_eq]
    _ = (qD : ℝ) * εFresh := by rw [hχ, one_pow, mul_one]

omit [Fintype T.Seed] [Fintype T.FoRand] [Fintype T.CtHash]
  [DecidableEq T.CtHash] in
/-- **Hop G2b → G2d_clean:** guards different-`epk` challenge forgeries and decouples `ss*` from
`A`'s `.H_KDF` queries with zero `matchCap`, costing at most
`2 * qD / 2^m + qD * εFresh + 10 * q_KDF / √(2^m)`. -/
private theorem impl_game2b_to_game2d_prob_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) {εFresh : ℝ}
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    |probImplG2b cfg A b - probImplG2dClean cfg A b| ≤
      2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
        10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.SharedSecret := T.decEqSharedSecret
  have hε_nn : 0 ≤ εFresh :=
    (aeadFreshAcceptProb_mem_Icc cfg.alg (cfg.alg.aeadEncrypt (Classical.arbitrary T.AeadKey)
      (cfg.challengePt b))).1.trans (hfresh _)
  have hcard_ss : Fintype.card T.SharedSecret = 2 ^ m := by
    rw [← Fintype.card_congr cfg.codec.toSharedSecretEquiv, card_bitVec]
  have hsqrt_ss : Real.sqrt (Fintype.card T.SharedSecret : ℝ) = Real.sqrt (2 ^ m : ℝ) := by
    rw [hcard_ss]; norm_cast
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 ^ m : ℝ) := Real.sqrt_pos.mpr h2m_pos
  have hkdf_card_pos : (0 : ℝ) < (Fintype.card (LiveKdfTbl T m) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Core averaged bound for fixed `(pubKeys, ctStar, kStarBits, hDiv, hCt, hSs, hFb, hPk, hQ)`.
  have hcore : ∀ (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (kStarBits : BitVec m)
      (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m) (hSs : LiveSsTbl T m)
      (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m),
      let kStar := cfg.codec.toAeadKeyEquiv kStarBits
      let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
      |(∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m,
          measProb (implCompOutProj A pv)
            (implG2bStateRaw cfg A b pubKeys ctStar ssB kStarBits
              hDiv hCt hSs hFb hPk hKdf hQ)) /
          ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ)) -
        (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m,
          measProb (implCompOutProj A pv)
            (implG2dStateRaw cfg A b pubKeys ctStar kStarBits
              hDiv hCt hSs hFb hPk hKdf hQ)) /
          ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ))| ≤
      2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
        10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
    intro pubKeys ctStar kStarBits hDiv hCt hSs hFb hPk hQ kStar qStar pv
    let a0 := dummyAnchor cfg
    let foOp : IOp (T := T) (m := m) (qD := qD) (W := W) :=
      compO (X := T.Msg × T.PkHash) (Z := MixedLivePurifiedReg (xiphosQDom T)
        (fun _ => m) W (DecapQuery T) (U12Outcome T.Note) qD) m
    let hssOp : IOp (T := T) (m := m) (qD := qD) (W := W) :=
      implCompHssStepOpt cfg pubKeys hPk none
        (ssFnRecOpt cfg pubKeys ctStar hCt hPk hSs hQ none none)
    let init : ISt (T := T) (m := m) (qD := qD) (W := W) :=
      mixedInitState (A.toInteractiveQAlg pv) .H_FO a0
    have hfo_u : IsUnitary foOp := compO_isUnitary m
    have hhss_u : IsUnitary hssOp := implCompHssStepOpt_isUnitary _ _ _ _ _
    have hinit_n : ‖init‖ = 1 := norm_mixedInitState_ihq _ _
    have hinit_e : ∀ a' b' s' rc' D', rc' ≠ (fun _ => none) → init (a', b', (s', rc'), D') = 0 :=
      fun _ _ _ rc' _ hne => by
        simp [init, mixedInitState, tensorDB_apply, ancillaEmbed, mixedPurifiedInit]
        intro _ _ hrc; exact absurd hrc hne
    have hM_proj : IsProj (implCompOutProj A pv) := implCompOutProj_isProj A pv
    have hM_comm := implCompOutProj_comm_recPredOp A pv
    let setKdf (tbl : LiveKdfTbl T m) :
        OtherTables XiphosOracleId (xiphosQDom T) (fun _ => m) .H_FO :=
      fun ⟨j, hj⟩ => match j with | .H_KDF => tbl | j' => implOtherTablesRaw hDiv hCt hFb hPk tbl ⟨j', hj⟩
    have hset_eq : ∀ tbl, setKdf tbl = implOtherTablesRaw hDiv hCt hFb hPk tbl := fun tbl => by
      funext ⟨j, hj⟩; cases j <;> rfl
    let progK (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m) : LiveKdfTbl T m :=
      programAt (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ss) kStarBits hKdf
    let Bad₁ (ss : T.SharedSecret) (q : DecapQuery T) : Prop :=
      q.ctX ≠ qStar.ctX ∧ hQ q.ctX = cfg.codec.toSharedSecretEquiv.symm ss
    let Bad₂ (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m) (q : DecapQuery T) : Prop :=
      isDiffEpkForgery qStar q ∧
        (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
          (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt).isSome
    let ψMid (kdfTbl recTbl : LiveKdfTbl T m) : ISt (T := T) (m := m) (qD := qD) (W := W) :=
      mixedStateAtAux2 A pv a0 (setKdf kdfTbl) foOp hssOp
        (implRecUnitary A pv (decapRespG2d cfg pubKeys qStar kStar hQ hPk recTbl)) init qD (le_refl qD)
    let ψG2b (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m) : ISt (T := T) (m := m) (qD := qD) (W := W) :=
      let kdfP := progK ss hKdf
      mixedStateAtAux2 A pv a0 (setKdf kdfP) foOp hssOp
        (implRecUnitary A pv (decapRespRec cfg pubKeys qStar
          (decapU12CtStarOracle cfg qStar kStar ss kdfP) hQ hPk kdfP)) init qD (le_refl qD)
    have hψG2b_eq : ∀ ssB hKdf,
        implG2bStateRaw cfg A b pubKeys ctStar ssB kStarBits hDiv hCt hSs hFb hPk hKdf hQ =
          ψG2b (cfg.codec.toSharedSecretEquiv ssB) hKdf := fun ssB hKdf =>
      congrArg (fun H => mixedStateAtAux2 A pv a0 H foOp hssOp _ init qD (le_refl qD))
        (hset_eq _).symm
    have hψG2d_eq : ∀ hKdf,
        implG2dStateRaw cfg A b pubKeys ctStar kStarBits hDiv hCt hSs hFb hPk hKdf hQ =
          ψMid hKdf hKdf := fun hKdf =>
      congrArg (fun H => mixedStateAtAux2 A pv a0 H foOp hssOp _ init qD (le_refl qD))
        (hset_eq _).symm
    -- Agreement helper for replacing `decapU12CtStarOracle` with `decapRespG2d`.
    have hagree1 : ∀ (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m) (q : DecapQuery T) D,
        ¬ (Bad₁ ss q ∨ Bad₂ ss hKdf q) →
        decapRespRec cfg pubKeys qStar (decapU12CtStarOracle cfg qStar kStar ss (progK ss hKdf))
          hQ hPk (progK ss hKdf) q D =
        decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf q D := fun ss hKdf q D hnb => by
      have hnb1 : ¬ Bad₁ ss q := fun h => hnb (Or.inl h)
      have hnb2 : ¬ Bad₂ ss hKdf q := fun h => hnb (Or.inr h)
      unfold decapRespRec decapRespG2d
      by_cases hct : q.ctX = qStar.ctX
      · simp only [hct, ↓reduceIte]
        by_cases hepk : q.epk = qStar.epk
        · simp only [decapU12CtStarOracle, hepk, ↓reduceIte]
          by_cases hae : q.aeadCt = qStar.aeadCt
          · have hqq : q = qStar := by
              rcases q with ⟨a1, a2, a3⟩; rcases qStar with ⟨b1, b2, b3⟩
              dsimp only at hct hepk hae; rw [hepk, hae, hct]
            rw [ite_eq_left hqq, ite_eq_left hae]
          · have hqq : q ≠ qStar := fun e => hae (congrArg DecapQuery.aeadCt e)
            rw [ite_eq_right hqq, ite_eq_right hae]
        · simp only [decapU12CtStarOracle, hepk, ↓reduceIte]
          have hne_k : (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss) ≠
              (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ss) :=
            fun e => hepk (congrArg (·.2.1) e)
          have hk_eq : progK ss hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss) =
              hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss) := by
            simp [progK, programAt, hne_k]
          rw [hk_eq]
          have hdec : cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
              (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt = none := by
            cases hd : cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                (hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, ss))) q.aeadCt with
            | none => rfl
            | some pt => exact absurd ⟨⟨hct, hepk⟩, by simp [hd]⟩ hnb2
          simp [hdec]
      · simp only [hct, ↓reduceIte]
        have hss_ne : cfg.codec.toSharedSecretEquiv (hQ q.ctX) ≠ ss := fun e =>
          hnb1 ⟨hct, by rw [← e, Equiv.symm_apply_apply]⟩
        unfold implicitHqRecordedOracle
        simp only [hct, ↓reduceIte]
        have hne_k : (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk, cfg.codec.toSharedSecretEquiv (hQ q.ctX)) ≠
            (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ss) :=
          fun e => hss_ne (congrArg (·.2.2) e)
        have hk_eq : progK ss hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
            cfg.codec.toSharedSecretEquiv (hQ q.ctX)) =
            hKdf (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk,
              cfg.codec.toSharedSecretEquiv (hQ q.ctX)) := by
          simp [progK, programAt, hne_k]
        rw [hk_eq]
    -- Agreement helper for masking the `ss*` fiber of `hKdf`.
    have hagree2 : ∀ (ss : T.SharedSecret) (hKdf : LiveKdfTbl T m) (q : DecapQuery T) D,
        ¬ Bad₁ ss q →
        decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf q D =
        decapRespG2d cfg pubKeys qStar kStar hQ hPk (maskSsStar ss hKdf) q D :=
      fun ss hKdf q D hnb => by
        unfold decapRespG2d
        by_cases hct : q.ctX = qStar.ctX
        · simp [hct]
        · simp only [hct, ↓reduceIte]
          unfold implicitHqRecordedOracle
          simp only [hct, ↓reduceIte]
          have hne : cfg.codec.toSharedSecretEquiv (hQ q.ctX) ≠ ss := fun e =>
            hnb ⟨hct, by rw [← e, Equiv.symm_apply_apply]⟩
          simp [maskSsStar, hne]
    -- Random-`ss*` collision bound on `Bad₁` for any fixed `hKdf`.
    have hstep3 : ∀ hKdf : LiveKdfTbl T m,
        (∑ ss : T.SharedSecret, measProb (recHitProj (Bad₁ ss)) (ψMid hKdf hKdf)) /
          (Fintype.card T.SharedSecret : ℝ) ≤ (qD : ℝ) / (2 ^ m : ℝ) := fun hKdf => by
      rw [hcard_ss, Nat.cast_pow, Nat.cast_ofNat]
      refine (congrArg (· / (2 ^ m : ℝ))
        (Fintype.sum_equiv cfg.codec.toSharedSecretEquiv.symm
          (fun ss => measProb (recHitProj (Bad₁ ss)) (ψMid hKdf hKdf))
          (fun ssB : BitVec m => measProb (recHitProj (fun q => q.ctX ≠ qStar.ctX ∧ hQ q.ctX = ssB))
            (ψMid hKdf hKdf)) fun _ => rfl)).trans_le ?_
      exact recHitProj_avg_ss_le qStar hQ (ψMid hKdf hKdf)
        (by rw [mixedStateAtAux2_norm A _ _ _ hfo_u hhss_u (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_n])
    -- Fiber-averaging helper shared by the `progK` and `maskSsStar` decoupling bounds.
    have hfib_mid : ∀ (hKdf : LiveKdfTbl T m) (G : T.SharedSecret → LiveKdfTbl T m)
        (_ : ∀ ss t, t.2.2 ≠ ss → G ss t = hKdf t)
        (P : T.SharedSecret → IOp (T := T) (m := m) (qD := qD) (W := W))
        (_ : ∀ ss, IsProj (P ss)),
        |((∑ ss : T.SharedSecret, measProb (P ss) (ψMid (G ss) hKdf)) /
            (Fintype.card T.SharedSecret : ℝ)) -
          ((∑ ss : T.SharedSecret, measProb (P ss) (ψMid hKdf hKdf)) /
            (Fintype.card T.SharedSecret : ℝ))| ≤
          2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
      intro hKdf G hG P hP
      have h := mixed_kdf_hidden_fiber_le A pv a0 (setKdf hKdf) G hKdf hG
        hfo_u hhss_u
        (fun r => implRecUnitary_isUnitary A pv (decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf) r)
        init hinit_n P hP
      dsimp only at h
      have heq_s : ∀ tbl : LiveKdfTbl T m,
          mixedStateAtAux2 A pv a0
            (fun ⟨j, hj⟩ => match j with | .H_KDF => tbl | j' => setKdf hKdf ⟨j', hj⟩)
            foOp hssOp (implRecUnitary A pv (decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf))
            init qD (le_refl qD) = ψMid tbl hKdf := fun tbl =>
        congrArg (fun H => mixedStateAtAux2 A pv a0 H foOp hssOp
          (implRecUnitary A pv (decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf))
          init qD (le_refl qD))
          (by funext ⟨j, hj⟩; cases j <;> rfl)
      rw [hsqrt_ss] at h
      simpa only [heq_s] using h
    -- Masking, guard, and fresh-AEAD average bound on `Bad₂` over `(hKdf, ss)`.
    have hstep4 :
        (∑ hKdf : LiveKdfTbl T m,
          (∑ ss : T.SharedSecret, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid hKdf hKdf)) /
            (Fintype.card T.SharedSecret : ℝ)) / (Fintype.card (LiveKdfTbl T m) : ℝ) ≤
        (qD : ℝ) * εFresh + (qD : ℝ) / (2 ^ m : ℝ) +
          4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
      have h4a : ∀ hKdf : LiveKdfTbl T m,
          (∑ ss : T.SharedSecret, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid hKdf hKdf)) /
            (Fintype.card T.SharedSecret : ℝ) ≤
          (∑ ss : T.SharedSecret,
            measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) /
            (Fintype.card T.SharedSecret : ℝ) +
          (qD : ℝ) / (2 ^ m : ℝ) + 4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := fun hKdf => by
        have hfib1 := hfib_mid hKdf (fun ss => maskSsStar ss hKdf)
          (fun ss t ht => by simp [maskSsStar, ht])
          (fun ss => recHitProj (Bad₁ ss)) (fun ss => recHitProj_isProj _)
        have hfib2 := hfib_mid hKdf (fun ss => maskSsStar ss hKdf)
          (fun ss t ht => by simp [maskSsStar, ht])
          (fun ss => recHitProj (Bad₂ ss hKdf)) (fun ss => recHitProj_isProj _)
        have h4b : ∀ ss : T.SharedSecret,
            measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) hKdf) ≤
            measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf)) +
            measProb (recHitProj (Bad₁ ss)) (ψMid (maskSsStar ss hKdf) hKdf) := fun ss => by
          have hg := abs_measProb_mixed_sub_guarded_le_hitProb_gen A pv a0
            (setKdf (maskSsStar ss hKdf)) hfo_u hhss_u compO_recPred_comm
            (implCompHssStepOpt_recPred_comm cfg pubKeys hPk none _)
            (Bad₁ ss)
            (decapRespG2d cfg pubKeys qStar kStar hQ hPk (maskSsStar ss hKdf))
            (decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf)
            (fun q D h => (hagree2 ss hKdf q D h).symm) init hinit_e hinit_n
            (recHitProj_isProj (Bad₂ ss hKdf)) (fun P _ ψ => recHitProj_comm_recPredOp (Bad₂ ss hKdf) P ψ)
          linarith [(abs_le.mp hg).1]
        have h4b_avg : (∑ ss : T.SharedSecret,
            measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) hKdf)) /
              (Fintype.card T.SharedSecret : ℝ) ≤
            (∑ ss : T.SharedSecret,
              measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) /
              (Fintype.card T.SharedSecret : ℝ) +
            (∑ ss : T.SharedSecret,
              measProb (recHitProj (Bad₁ ss)) (ψMid (maskSsStar ss hKdf) hKdf)) /
              (Fintype.card T.SharedSecret : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right
            (by rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun ss _ => h4b ss)
            (Nat.cast_nonneg _)
        have h4 : 4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) =
            2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) +
            2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by ring
        linarith [(abs_le.mp hfib1).2, (abs_le.mp hfib2).1, h4b_avg, hstep3 hKdf]
      have h4c : ∀ ss : T.SharedSecret,
          (∑ hKdf : LiveKdfTbl T m,
            measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) /
            (Fintype.card (LiveKdfTbl T m) : ℝ) ≤ (qD : ℝ) * εFresh := fun ss => by
        let eK : LiveKdfTbl T m ≃
            ({t : T.ClassicalSS × T.Epk × T.SharedSecret // t.2.2 ≠ ss} → BitVec m) ×
              (T.ClassicalSS × T.Epk → BitVec m) :=
          ⟨fun f => (fun t => f t.1, fun u => f (u.1, u.2, ss)),
           fun p t => if h : t.2.2 = ss then p.2 (t.1, t.2.1) else p.1 ⟨t, h⟩,
           fun f => by funext ⟨c, ep, s'⟩; dsimp only; split_ifs with h; exact h ▸ rfl; rfl,
           fun ⟨g, h⟩ => Prod.ext (funext fun ⟨t, ht⟩ => by simp [ht]) (funext fun u => by simp)⟩
        have hmask_indep : ∀ hOff hOn,
            maskSsStar ss (eK.symm (hOff, hOn)) =
              fun t => if h : t.2.2 ≠ ss then hOff ⟨t, h⟩ else 0#m := fun hOff hOn => by
          funext t; dsimp only [maskSsStar, eK, Equiv.coe_fn_symm_mk]
          by_cases h : t.2.2 = ss <;> simp [h]
        have hbad_eq : ∀ hOff hOn,
            Bad₂ ss (eK.symm (hOff, hOn)) =
              fun q => isDiffEpkForgery qStar q ∧
                (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                  (hOn (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk))) q.aeadCt).isSome := by
          intro hOff hOn; funext q; dsimp only [Bad₂, eK, Equiv.coe_fn_symm_mk]; simp
        have hcard_eq : (Fintype.card (LiveKdfTbl T m) : ℝ) =
            (Fintype.card ({t : T.ClassicalSS × T.Epk × T.SharedSecret // t.2.2 ≠ ss} → BitVec m) : ℝ) *
            (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ) := by
          exact_mod_cast (Fintype.card_congr eK).trans (Fintype.card_prod _ _)
        have hrew : (∑ hKdf : LiveKdfTbl T m,
            measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) =
            ∑ hOff : {t : T.ClassicalSS × T.Epk × T.SharedSecret // t.2.2 ≠ ss} → BitVec m,
            ∑ hOn : T.ClassicalSS × T.Epk → BitVec m,
              measProb (recHitProj (fun q => isDiffEpkForgery qStar q ∧
                (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv
                  (hOn (cfg.alg.kaAgree cfg.ivkC q.epk, q.epk))) q.aeadCt).isSome))
                (ψMid (fun t => if h : t.2.2 ≠ ss then hOff ⟨t, h⟩ else 0#m)
                      (fun t => if h : t.2.2 ≠ ss then hOff ⟨t, h⟩ else 0#m)) := by
          rw [Fintype.sum_equiv eK _ (fun p =>
            measProb (recHitProj (Bad₂ ss (eK.symm p)))
              (ψMid (maskSsStar ss (eK.symm p)) (maskSsStar ss (eK.symm p))))
            (fun hKdf => by simp), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun hOff _ => Finset.sum_congr rfl fun hOn _ => ?_
          have hbe := hbad_eq hOff hOn
          have hme := hmask_indep hOff hOn
          simp only [hbe, hme]
        rw [hrew, hcard_eq, mul_comm, div_mul_eq_div_div, Finset.sum_div]
        have hcard_off_pos : (0 : ℝ) <
            (Fintype.card ({t : T.ClassicalSS × T.Epk × T.SharedSecret // t.2.2 ≠ ss} → BitVec m) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        refine (div_le_iff₀ hcard_off_pos).mpr ?_
        calc ∑ hOff, (∑ hOn, _) / (Fintype.card (T.ClassicalSS × T.Epk → BitVec m) : ℝ)
            ≤ ∑ _hOff, (qD : ℝ) * εFresh := Finset.sum_le_sum fun hOff _ =>
              recHitProj_avg_hOn_le cfg qStar hfresh hε_nn _
                (by rw [mixedStateAtAux2_norm A _ _ _ hfo_u hhss_u (fun r => implRecUnitary_isUnitary _ _ _ r), hinit_n])
          _ = (qD : ℝ) * εFresh *
                (Fintype.card ({t : T.ClassicalSS × T.Epk × T.SharedSecret // t.2.2 ≠ ss} → BitVec m) : ℝ) := by
              simp [mul_comm]
      calc (∑ hKdf, (∑ ss, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid hKdf hKdf)) /
              (Fintype.card T.SharedSecret : ℝ)) / (Fintype.card (LiveKdfTbl T m) : ℝ)
          ≤ (∑ hKdf, ((∑ ss, measProb (recHitProj (Bad₂ ss hKdf))
                (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) /
                (Fintype.card T.SharedSecret : ℝ) +
              (qD : ℝ) / (2 ^ m : ℝ) + 4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ))) /
              (Fintype.card (LiveKdfTbl T m) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun hKdf _ => h4a hKdf) hkdf_card_pos.le
        _ = (∑ ss : T.SharedSecret,
              (∑ hKdf, measProb (recHitProj (Bad₂ ss hKdf))
                (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) /
                (Fintype.card (LiveKdfTbl T m) : ℝ)) / (Fintype.card T.SharedSecret : ℝ) +
            (qD : ℝ) / (2 ^ m : ℝ) + 4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              add_div, mul_div_cancel_left₀ _ hkdf_card_pos.ne']
            congr 2
            rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div, div_right_comm]
        _ ≤ (qD : ℝ) * εFresh + (qD : ℝ) / (2 ^ m : ℝ) +
              4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
            have hss_pos : (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) :=
              Nat.cast_pos.mpr Fintype.card_pos
            have h1 : (∑ ss : T.SharedSecret,
                (∑ hKdf, measProb (recHitProj (Bad₂ ss hKdf))
                  (ψMid (maskSsStar ss hKdf) (maskSsStar ss hKdf))) /
                  (Fintype.card (LiveKdfTbl T m) : ℝ)) / (Fintype.card T.SharedSecret : ℝ) ≤
                (qD : ℝ) * εFresh :=
              (div_le_iff₀ hss_pos).mpr <|
                (Finset.sum_le_sum fun ss _ => h4c ss).trans_eq (by simp [mul_comm])
            linarith
    -- Steps 1+2 for each fixed `hKdf`.
    have hstep12 : ∀ hKdf : LiveKdfTbl T m,
        |(∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
            (Fintype.card T.SharedSecret : ℝ) -
          measProb (implCompOutProj A pv) (ψMid hKdf hKdf)| ≤
        (qD : ℝ) / (2 ^ m : ℝ) +
          (∑ ss : T.SharedSecret, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid hKdf hKdf)) /
            (Fintype.card T.SharedSecret : ℝ) +
          6 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := fun hKdf => by
      have hss_pos : (0 : ℝ) < (Fintype.card T.SharedSecret : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have h1 : |(∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
            (Fintype.card T.SharedSecret : ℝ) -
          (∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψMid (progK ss hKdf) hKdf)) /
            (Fintype.card T.SharedSecret : ℝ)| ≤
          (∑ ss : T.SharedSecret, measProb (recHitProj (Bad₁ ss)) (ψMid (progK ss hKdf) hKdf)) /
            (Fintype.card T.SharedSecret : ℝ) +
          (∑ ss : T.SharedSecret, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid (progK ss hKdf) hKdf)) /
            (Fintype.card T.SharedSecret : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos hss_pos, ← Finset.sum_sub_distrib, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hss_pos.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ss _ => ?_
        have hg := abs_measProb_mixed_sub_guarded_le_hitProb_gen A pv a0
          (setKdf (progK ss hKdf)) hfo_u hhss_u compO_recPred_comm
          (implCompHssStepOpt_recPred_comm cfg pubKeys hPk none _)
          (fun q => Bad₁ ss q ∨ Bad₂ ss hKdf q)
          (decapRespRec cfg pubKeys qStar (decapU12CtStarOracle cfg qStar kStar ss (progK ss hKdf))
            hQ hPk (progK ss hKdf))
          (decapRespG2d cfg pubKeys qStar kStar hQ hPk hKdf)
          (hagree1 ss hKdf) init hinit_e hinit_n hM_proj hM_comm
        exact hg.trans (recHitProj_or_le (Bad₁ ss) (Bad₂ ss hKdf) _)
      have hprog_eq : ∀ ss t, t.2.2 ≠ ss → progK ss hKdf t = hKdf t := fun ss t ht => by
        have : t ≠ (cfg.alg.kaAgree cfg.ivkC cfg.epkStar, cfg.epkStar, ss) :=
          fun e => ht (congrArg (·.2.2) e)
        simp [progK, programAt, this]
      have hfib_out := hfib_mid hKdf (fun ss => progK ss hKdf) hprog_eq
        (fun _ => implCompOutProj A pv) (fun _ => hM_proj)
      have hfib_b1 := hfib_mid hKdf (fun ss => progK ss hKdf) hprog_eq
        (fun ss => recHitProj (Bad₁ ss)) (fun ss => recHitProj_isProj _)
      have hfib_b2 := hfib_mid hKdf (fun ss => progK ss hKdf) hprog_eq
        (fun ss => recHitProj (Bad₂ ss hKdf)) (fun ss => recHitProj_isProj _)
      have hout_eq : (∑ _ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψMid hKdf hKdf)) /
          (Fintype.card T.SharedSecret : ℝ) = measProb (implCompOutProj A pv) (ψMid hKdf hKdf) := by
        simp [Finset.sum_const, mul_div_cancel_left₀ _ hss_pos.ne']
      rw [hout_eq] at hfib_out
      have h6 : 6 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) =
          2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) +
          2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) +
          2 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by ring
      linarith [h1, (abs_le.mp hfib_out).1, (abs_le.mp hfib_out).2,
        (abs_le.mp hfib_b1).2, (abs_le.mp hfib_b2).2, hstep3 hKdf,
        abs_sub_le ((∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
            (Fintype.card T.SharedSecret : ℝ))
          ((∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψMid (progK ss hKdf) hKdf)) /
            (Fintype.card T.SharedSecret : ℝ))
          (measProb (implCompOutProj A pv) (ψMid hKdf hKdf))]
    -- Rewrite sums over `ssB : BitVec m` to `ss : T.SharedSecret` and average over `hKdf`.
    have hrew1 : ∀ hKdf, (∑ ssB : BitVec m, measProb (implCompOutProj A pv)
        (implG2bStateRaw cfg A b pubKeys ctStar ssB kStarBits hDiv hCt hSs hFb hPk hKdf hQ)) /
          (2 ^ m : ℝ) =
        (∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
          (Fintype.card T.SharedSecret : ℝ) := fun hKdf => by
      simp_rw [hψG2b_eq]; rw [hcard_ss, Nat.cast_pow, Nat.cast_ofNat]
      exact congrArg (· / (2 ^ m : ℝ))
        (Fintype.sum_equiv cfg.codec.toSharedSecretEquiv
          (fun ssB => measProb (implCompOutProj A pv) (ψG2b (cfg.codec.toSharedSecretEquiv ssB) hKdf))
          (fun ss => measProb (implCompOutProj A pv) (ψG2b ss hKdf)) fun _ => rfl)
    have hrew2 : ∀ hKdf, (∑ _ssB : BitVec m, measProb (implCompOutProj A pv)
        (implG2dStateRaw cfg A b pubKeys ctStar kStarBits hDiv hCt hSs hFb hPk hKdf hQ)) /
          (2 ^ m : ℝ) = measProb (implCompOutProj A pv) (ψMid hKdf hKdf) := fun hKdf => by
      simp_rw [hψG2d_eq]
      rw [Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2m_pos.ne']
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    have hL_eq : (∑ hKdf, ∑ ssB : BitVec m, measProb (implCompOutProj A pv)
          (implG2bStateRaw cfg A b pubKeys ctStar ssB kStarBits hDiv hCt hSs hFb hPk hKdf hQ)) /
            (Fintype.card (LiveKdfTbl T m) : ℝ) / (2 ^ m : ℝ) =
        (∑ hKdf, (∑ ss : T.SharedSecret, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
          (Fintype.card T.SharedSecret : ℝ)) / (Fintype.card (LiveKdfTbl T m) : ℝ) := by
      rw [div_right_comm, Finset.sum_div]
      exact congrArg (· / (Fintype.card (LiveKdfTbl T m) : ℝ))
        (Finset.sum_congr rfl fun hKdf _ => hrew1 hKdf)
    have hR_eq : (∑ hKdf, ∑ _ssB : BitVec m, measProb (implCompOutProj A pv)
          (implG2dStateRaw cfg A b pubKeys ctStar kStarBits hDiv hCt hSs hFb hPk hKdf hQ)) /
            (Fintype.card (LiveKdfTbl T m) : ℝ) / (2 ^ m : ℝ) =
        (∑ hKdf, measProb (implCompOutProj A pv) (ψMid hKdf hKdf)) /
          (Fintype.card (LiveKdfTbl T m) : ℝ) := by
      rw [div_right_comm, Finset.sum_div]
      exact congrArg (· / (Fintype.card (LiveKdfTbl T m) : ℝ))
        (Finset.sum_congr rfl fun hKdf _ => hrew2 hKdf)
    rw [hL_eq, hR_eq]
    rw [← sub_div, abs_div, abs_of_pos hkdf_card_pos, ← Finset.sum_sub_distrib]
    calc |∑ hKdf, ((∑ ss, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
              (Fintype.card T.SharedSecret : ℝ) -
            measProb (implCompOutProj A pv) (ψMid hKdf hKdf))| / (Fintype.card (LiveKdfTbl T m) : ℝ)
        ≤ (∑ hKdf, |(∑ ss, measProb (implCompOutProj A pv) (ψG2b ss hKdf)) /
              (Fintype.card T.SharedSecret : ℝ) -
            measProb (implCompOutProj A pv) (ψMid hKdf hKdf)|) / (Fintype.card (LiveKdfTbl T m) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hkdf_card_pos.le
      _ ≤ (∑ hKdf, ((qD : ℝ) / (2 ^ m : ℝ) +
              (∑ ss, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid hKdf hKdf)) /
                (Fintype.card T.SharedSecret : ℝ) +
              6 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ))) /
            (Fintype.card (LiveKdfTbl T m) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun hKdf _ => hstep12 hKdf) hkdf_card_pos.le
      _ = (qD : ℝ) / (2 ^ m : ℝ) +
            (∑ hKdf, (∑ ss, measProb (recHitProj (Bad₂ ss hKdf)) (ψMid hKdf hKdf)) /
              (Fintype.card T.SharedSecret : ℝ)) / (Fintype.card (LiveKdfTbl T m) : ℝ) +
            6 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hkdf_card_pos.ne']
      _ ≤ 2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
            10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by
          have h1 : 2 * (qD : ℝ) / (2 ^ m : ℝ) = (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) / (2 ^ m : ℝ) := by ring
          have h2 : 10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) =
              4 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) +
              6 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ) := by ring
          linarith [hstep4]
  -- Integrate `hcore` over `honestSampleDist` × `(hCt, hPk, hQ)`.
  let B := 2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
    10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  let S_noKdf := T.SecretVec × (T.Div → T.Seed) × T.Msg × BitVec m × BitVec m ×
    LiveDivTbl T m × LiveSsTbl T m × LiveFbTbl T m
  let μ0 : PMF S_noKdf :=
    cfg.secretDist.bind fun s => (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar => (uniform (BitVec m)).bind fun rBits =>
    (uniform (BitVec m)).bind fun kBits => (uniform (LiveDivTbl T m)).bind fun hDiv =>
    (uniform (LiveSsTbl T m)).bind fun hSs => (uniform (LiveFbTbl T m)).bind fun hFb =>
      PMF.pure (s, rhoOf, mStar, rBits, kBits, hDiv, hSs, hFb)
  let mkSmp (x : S_noKdf) (ssB : BitVec m) (hKdf : LiveKdfTbl T m) : HonestSample T m :=
    ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, ssB, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
     x.2.2.2.2.2.2.2, hKdf⟩
  have havg_split : ∀ (F : HonestSample T m → ℝ),
      (∀ smp, 0 ≤ F smp ∧ F smp ≤ 1) →
      honestSampleAvg cfg F =
        ∑' x : S_noKdf, (μ0 x).toReal *
          ((∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m, F (mkSmp x ssB hKdf)) /
            ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ))) := fun F hF => by
    unfold honestSampleAvg
    have hrew_μ : honestSampleDist cfg =
        μ0.bind fun x => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
          (uniform (BitVec m)).bind fun ssB => PMF.pure (mkSmp x ssB hKdf) := by
      unfold honestSampleDist μ0
      simp only [PMF.bind_bind, PMF.pure_bind]
      refine pmf_bind_congr_ihq rfl fun s =>
        pmf_bind_congr_ihq (pmf_uniform_eq_ihq _ _) fun rhoOf =>
        pmf_bind_congr_ihq (pmf_uniform_eq_ihq _ _) fun mStar =>
        pmf_bind_congr_ihq rfl fun rBits => ?_
      have hcomm1 : ∀ (kBits : BitVec m) (hDiv : LiveDivTbl T m) (hSs : LiveSsTbl T m)
          (hFb : LiveFbTbl T m),
          ((uniform (BitVec m)).bind fun ssB => (uniform (LiveKdfTbl T m)).bind fun hKdf =>
            PMF.pure (⟨s, rhoOf, mStar, rBits, ssB, kBits, hDiv, hSs, hFb, hKdf⟩ : HonestSample T m)) =
          (uniform (LiveKdfTbl T m)).bind fun hKdf => (uniform (BitVec m)).bind fun ssB =>
            PMF.pure ⟨s, rhoOf, mStar, rBits, ssB, kBits, hDiv, hSs, hFb, hKdf⟩ :=
        fun _ _ _ _ => PMF.bind_comm _ _ _
      trans ((uniform (BitVec m)).bind fun ssB =>
          (uniform (BitVec m)).bind fun kBits =>
          (uniform (LiveDivTbl T m)).bind fun hDiv =>
          (uniform (LiveSsTbl T m)).bind fun hSs =>
          (uniform (LiveFbTbl T m)).bind fun hFb =>
          (uniform (LiveKdfTbl T m)).bind fun hKdf =>
            PMF.pure (⟨s, rhoOf, mStar, rBits, ssB, kBits, hDiv, hSs, hFb, hKdf⟩ : HonestSample T m))
      · refine pmf_bind_unif_congr_ihq _ _ fun ssB =>
          pmf_bind_unif_congr_ihq _ _ fun kBits =>
          pmf_bind_unif_congr_ihq _ _ fun hDiv =>
          pmf_bind_unif_congr_ihq _ _ fun hSs =>
          pmf_bind_unif_congr_ihq _ _ fun hFb =>
          pmf_bind_unif_congr_ihq _ _ fun hKdf => rfl
      rw [PMF.bind_comm]
      refine pmf_bind_congr_ihq rfl fun kBits => ?_
      rw [PMF.bind_comm]
      refine pmf_bind_congr_ihq rfl fun hDiv => ?_
      rw [PMF.bind_comm]
      refine pmf_bind_congr_ihq rfl fun hSs => ?_
      rw [PMF.bind_comm]
      refine pmf_bind_congr_ihq rfl fun hFb => ?_
      exact hcomm1 kBits hDiv hSs hFb
    have hL : (∑' smp, (honestSampleDist cfg smp).toReal * F smp) =
        (((honestSampleDist cfg).bind fun smp => bernoulliPMF (F smp) (hF smp).1 (hF smp).2) true).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun smp => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun smp => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
    rw [hL, hrew_μ, PMF.bind_bind, PMF.bind_apply,
      ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul]; congr 1
    simp only [PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      pmfBind_bernoulli_true_toReal _ _ (fun ssB => hF (mkSmp x ssB _)),
      uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_bitVec,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, inv_mul_eq_div, div_div, mul_comm (2 ^ m : ℝ)]
  let F1 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC,
            smp.challengeQuery cfg b⟩)
            (implG2bStateRaw cfg A b (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
              smp.ssStarBits smp.kStarBits smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  let F2 (smp : HonestSample T m) : ℝ :=
    (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
      if pkHashNoColl cfg smp hPk then
        (∑ hQ : T.Ct → BitVec m,
          measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC,
            smp.challengeQuery cfg b⟩)
            (implG2dStateRaw cfg A b (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
              smp.kStarBits smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)) /
          (Fintype.card (T.Ct → BitVec m) : ℝ)
      else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))
  have hF_Icc : ∀ (f : HonestSample T m → (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Ct → BitVec m) → ℝ),
      (∀ smp hCt hPk hQ, 0 ≤ f smp hCt hPk hQ ∧ f smp hCt hPk hQ ≤ 1) →
      ∀ smp, 0 ≤ (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          if pkHashNoColl cfg smp hPk then (∑ hQ : T.Ct → BitVec m, f smp hCt hPk hQ) /
            (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ∧
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          if pkHashNoColl cfg smp hPk then (∑ hQ : T.Ct → BitVec m, f smp hCt hPk hQ) /
            (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) ≤ 1 :=
    fun f hf smp => ⟨div_nonneg (Finset.sum_nonneg fun hCt _ => Finset.sum_nonneg fun hPk _ => by
      split_ifs; exact div_nonneg (Finset.sum_nonneg fun hQ _ => (hf _ _ _ _).1) (Nat.cast_nonneg _); rfl)
      (by positivity),
      (div_le_one (by positivity)).mpr <|
        (Finset.sum_le_sum fun hCt _ => Finset.sum_le_sum fun hPk _ => by
          split_ifs
          · exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
              ((Finset.sum_le_sum fun hQ _ => (hf smp hCt hPk hQ).2).trans_eq (by simp))
          · norm_num).trans_eq (by simp)⟩
  have hF1 : ∀ smp, 0 ≤ F1 smp ∧ F1 smp ≤ 1 := hF_Icc _ fun smp hCt hPk hQ =>
    ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A _) (by
      dsimp only [implG2bStateRaw]
      rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
        (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
        norm_mixedInitState_ihq])⟩
  have hF2 : ∀ smp, 0 ≤ F2 smp ∧ F2 smp ≤ 1 := hF_Icc _ fun smp hCt hPk hQ =>
    ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A _) (by
      dsimp only [implG2dStateRaw]
      rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
        (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
        norm_mixedInitState_ihq])⟩
  change |honestSampleAvg cfg F1 - honestSampleAvg cfg F2| ≤ B
  rw [havg_split F1 hF1, havg_split F2 hF2]
  have havg_Icc : ∀ (F : HonestSample T m → ℝ), (∀ smp, 0 ≤ F smp ∧ F smp ≤ 1) → ∀ x : S_noKdf,
      0 ≤ (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m, F (mkSmp x ssB hKdf)) /
          ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ)) ∧
      (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m, F (mkSmp x ssB hKdf)) /
          ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ)) ≤ 1 := fun F hF x =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF _).1) (by positivity),
     (div_le_one (by positivity)).mpr <| by
       calc ∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m, F (mkSmp x ssB hKdf)
           ≤ ∑ _hKdf : LiveKdfTbl T m, ∑ _ssB : BitVec m, (1 : ℝ) :=
             Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (hF _).2
         _ = (Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ) := by
             rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
               Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul, mul_one,
               Nat.cast_pow, Nat.cast_ofNat]⟩
  refine abs_pmf_tsum_sub_le_ihq μ0 _ _ B (havg_Icc F1 hF1) (havg_Icc F2 hF2) fun x => ?_
  · have hct_pk_pos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) *
        (Fintype.card (T.Pk → BitVec m) : ℝ) := by positivity
    have hq_pos : (0 : ℝ) < (Fintype.card (T.Ct → BitVec m) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsw : ∀ (f : (T.Ct → BitVec m) → (T.Pk → BitVec m) → (T.Ct → BitVec m) →
        LiveKdfTbl T m → BitVec m → ℝ),
        (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m,
          (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
            if pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk then
              (∑ hQ : T.Ct → BitVec m, f hCt hPk hQ hKdf ssB) / (Fintype.card (T.Ct → BitVec m) : ℝ)
            else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) /
            ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ)) =
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          if pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk then
            (∑ hQ : T.Ct → BitVec m, (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m,
              f hCt hPk hQ hKdf ssB) / ((Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ))) /
              (Fintype.card (T.Ct → BitVec m) : ℝ)
          else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
      intro f
      let c1 := (Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)
      let c2 := (Fintype.card (LiveKdfTbl T m) : ℝ) * (2 ^ m : ℝ)
      have hL : (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m,
            (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
              if pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk then
                (∑ hQ : T.Ct → BitVec m, f hCt hPk hQ hKdf ssB) / (Fintype.card (T.Ct → BitVec m) : ℝ)
              else 0) / c1) / c2 =
          (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m, ∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
            if pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk then
              (∑ hQ : T.Ct → BitVec m, f hCt hPk hQ hKdf ssB) / (Fintype.card (T.Ct → BitVec m) : ℝ)
            else 0) / c1 / c2 := by
        simp_rw [← Finset.sum_div]
      rw [hL, div_right_comm]
      have hswap1 : (∑ hKdf : LiveKdfTbl T m, ∑ ssB : BitVec m, ∑ hCt : T.Ct → BitVec m,
            ∑ hPk : T.Pk → BitVec m,
              (if pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk then
                (∑ hQ, f hCt hPk hQ hKdf ssB) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0)) =
          ∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m, ∑ hKdf : LiveKdfTbl T m,
            ∑ ssB : BitVec m,
              (if pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk then
                (∑ hQ, f hCt hPk hQ hKdf ssB) / (Fintype.card (T.Ct → BitVec m) : ℝ) else 0) := by
        calc ∑ hKdf, ∑ ssB, ∑ hCt, ∑ hPk, _
            = ∑ hKdf, ∑ hCt, ∑ ssB, ∑ hPk, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ hCt, ∑ hKdf, ∑ ssB, ∑ hPk, _ := Finset.sum_comm
          _ = ∑ hCt, ∑ hKdf, ∑ hPk, ∑ ssB, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ hCt, ∑ hPk, ∑ hKdf, ∑ ssB, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap1]
      refine congrArg (· / c1) ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun hCt _ => ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun hPk _ => ?_
      by_cases hnc : pkHashNoCollPub cfg (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk
      · simp only [hnc, ↓reduceIte, ← Finset.sum_div]
        rw [div_right_comm _ c2]
        refine congrArg (· / c2) (congrArg (· / (Fintype.card (T.Ct → BitVec m) : ℝ)) ?_)
        calc ∑ hKdf, ∑ ssB, ∑ hQ, f hCt hPk hQ hKdf ssB
            = ∑ hKdf, ∑ hQ, ∑ ssB, f hCt hPk hQ hKdf ssB :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ hQ, ∑ hKdf, ∑ ssB, f hCt hPk hQ hKdf ssB := Finset.sum_comm
      · simp [hnc]
    have h1 := hsw fun hCt hPk hQ hKdf ssB =>
      measProb (implCompOutProj A ⟨cfg.diversifiers,
        fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j)), cfg.ivkC,
        (mkSmp x ssB hKdf).challengeQuery cfg b⟩)
        (implG2bStateRaw cfg A b (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j)))
          ((mkSmp x ssB hKdf).challengeCt cfg) ssB x.2.2.2.2.1
          x.2.2.2.2.2.1 hCt x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 hPk hKdf hQ)
    have h2 := hsw fun hCt hPk hQ hKdf ssB =>
      measProb (implCompOutProj A ⟨cfg.diversifiers,
        fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j)), cfg.ivkC,
        (mkSmp x ssB hKdf).challengeQuery cfg b⟩)
        (implG2dStateRaw cfg A b (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j)))
          ((mkSmp x ssB hKdf).challengeCt cfg) x.2.2.2.2.1
          x.2.2.2.2.2.1 hCt x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 hPk hKdf hQ)
    change |((∑ hKdf, ∑ ssB, F1 (mkSmp x ssB hKdf)) / _) -
      ((∑ hKdf, ∑ ssB, F2 (mkSmp x ssB hKdf)) / _)| ≤ B
    rw [show (∑ hKdf, ∑ ssB, F1 (mkSmp x ssB hKdf)) / _ = _ from h1,
      show (∑ hKdf, ∑ ssB, F2 (mkSmp x ssB hKdf)) / _ = _ from h2]
    rw [← sub_div, abs_div, abs_of_pos hct_pk_pos, ← Finset.sum_sub_distrib]
    refine (div_le_iff₀ hct_pk_pos).mpr ?_
    calc |∑ hCt, (∑ hPk, _ - ∑ hPk, _)|
        ≤ ∑ hCt, |∑ hPk, _ - ∑ hPk, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _hCt : T.Ct → BitVec m, ∑ _hPk : T.Pk → BitVec m, B := by
          refine Finset.sum_le_sum fun hCt _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun hPk _ => ?_)
          by_cases hnc : pkHashNoCollPub cfg
              (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j))) hPk
          · simp only [hnc, ↓reduceIte, ← sub_div, abs_div, abs_of_pos hq_pos, ← Finset.sum_sub_distrib]
            refine (div_le_iff₀ hq_pos).mpr ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            simp_rw [Finset.sum_sub_distrib, sub_div]
            calc ∑ hQ : T.Ct → BitVec m, _
                ≤ ∑ _hQ : T.Ct → BitVec m, B := Finset.sum_le_sum fun hQ _ =>
                    hcore (fun j => cfg.alg.derivePk x.1 (x.2.1 (cfg.diversifiers j)))
                      ((mkSmp x 0#m (fun _ => 0#m)).challengeCt cfg) x.2.2.2.2.1
                      x.2.2.2.2.2.1 hCt x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 hPk hQ
              _ = B * (Fintype.card (T.Ct → BitVec m) : ℝ) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
          · simpa [hnc] using hB_nn
      _ = B * ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Pointwise-bounded triangle inequality for `PMF`-weighted expectations over `[0, 1]`. -/
private theorem abs_pmf_tsum_sub_le_pt_ihq {α : Type*} (μ : PMF α) (F G D : α → ℝ)
    (hF : ∀ a, 0 ≤ F a ∧ F a ≤ 1) (hG : ∀ a, 0 ≤ G a ∧ G a ≤ 1)
    (hD : ∀ a, 0 ≤ D a ∧ D a ≤ 1) (hdiff : ∀ a, |F a - G a| ≤ D a) :
    |(∑' a, (μ a).toReal * F a) - (∑' a, (μ a).toReal * G a)| ≤
      ∑' a, (μ a).toReal * D a := by
  have hsum : ∀ H : α → ℝ, (∀ a, 0 ≤ H a ∧ H a ≤ 1) → Summable fun a => (μ a).toReal * H a :=
    fun H hH => (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (ENNReal.tsum_le_tsum fun a => by
        simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hH a).2) (μ a)).trans_eq
        μ.tsum_coe)).congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH a).1]
  have hone : ∀ H₁ H₂ : α → ℝ, (∀ a, 0 ≤ H₁ a ∧ H₁ a ≤ 1) → (∀ a, 0 ≤ H₂ a ∧ H₂ a ≤ 1) →
      (∀ a, H₁ a - H₂ a ≤ D a) →
      (∑' a, (μ a).toReal * H₁ a) - (∑' a, (μ a).toReal * H₂ a) ≤ ∑' a, (μ a).toReal * D a :=
    fun H₁ H₂ h1 h2 hd => by
      rw [← (hsum H₁ h1).tsum_sub (hsum H₂ h2)]
      exact ((hsum H₁ h1).sub (hsum H₂ h2)).tsum_le_tsum (fun a => by
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd a) ENNReal.toReal_nonneg) (hsum D hD)
  exact abs_sub_le_iff.mpr ⟨hone F G hF hG fun a => (le_abs_self _).trans (hdiff a),
    hone G F hG hF fun a => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff a)⟩

/-- Born-rule `PMF` from measuring the classical decap record `rc` of a unit state `ψ`. -/
noncomputable def measureRcPMF
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hψ : ‖ψ‖ = 1) :
    PMF (Fin qD → Option (DecapQuery T × U12Outcome T.Note)) := by
  refine ⟨fun rc => ENNReal.ofReal (‖recPredOp (· = rc) ψ‖ ^ 2), ?_⟩
  have hsum : ∑ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
      ENNReal.ofReal (‖recPredOp (· = rc) ψ‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    have hparseval : ∑ rc, ‖recPredOp (· = rc) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp_rw [QState.norm_sq_eq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.2.2.1.2]
      · simp [recPredOp]
      · intro rc _ hne; simp [recPredOp, hne.symm]
      · simp
    rw [hparseval, hψ, one_pow, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _

/-- Born-rule `PMF (List T.AeadCt)` obtained by measuring the decryption transcript register `rc`
of a unit state `ψ` and collecting all same-`epk` challenge-forgery AEAD ciphertexts. -/
noncomputable def measureRecForgeriesPMF (qStar : DecapQuery T)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hψ : ‖ψ‖ = 1) : PMF (List T.AeadCt) :=
  letI : DecidableEq T.Ct := T.decEqCt
  letI : DecidableEq T.Epk := T.decEqEpk
  letI : DecidableEq T.AeadCt := T.decEqAeadCt
  (measureRcPMF ψ hψ).map fun rc =>
    (List.finRange qD).filterMap fun r =>
      match rc r with
      | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
      | none => none

omit [DecidableEq W] [Fintype T.Seed] [Fintype T.FoRand]
  [Fintype T.CtHash] [Fintype T.SharedSecret]
  [DecidableEq T.Ct] [DecidableEq T.Div] [DecidableEq T.Epk] [DecidableEq T.CtHash] in
private theorem measureRecForgeriesPMF_win_toReal (cfg : HonestQromConfig T M m)
    (qStar : DecapQuery T) (kStar : T.AeadKey)
    (ψ : ISt (T := T) (m := m) (qD := qD) (W := W)) (hψ : ‖ψ‖ = 1) :
    ((measureRecForgeriesPMF qStar ψ hψ).map (fun L =>
      decide (∃ c' ∈ L, c' ≠ qStar.aeadCt ∧ (cfg.alg.aeadDecrypt kStar c').isSome)) true).toReal =
    measProb (recHitProj (fun q => isSameEpkForgery qStar q ∧
      (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome)) ψ := by
  unfold measureRecForgeriesPMF
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  have hterm : ∀ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
      (if true = decide (∃ c' ∈ (List.finRange qD).filterMap (fun r =>
          match rc r with
          | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
          | none => none), c' ≠ qStar.aeadCt ∧ (cfg.alg.aeadDecrypt kStar c').isSome)
        then (measureRcPMF ψ hψ) rc else 0) =
      ENNReal.ofReal (if ∃ r : Fin qD, ∃ p, rc r = some p ∧
          (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)
        then ‖recPredOp (· = rc) ψ‖ ^ 2 else 0) := fun rc => by
    have hiff : (∃ c' ∈ (List.finRange qD).filterMap (fun r =>
          match rc r with
          | some (q, _) => if isSameEpkForgery qStar q then some q.aeadCt else none
          | none => none), c' ≠ qStar.aeadCt ∧ (cfg.alg.aeadDecrypt kStar c').isSome) ↔
        (∃ r : Fin qD, ∃ p, rc r = some p ∧
          (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)) := by
      constructor
      · rintro ⟨c', hc', _, hd⟩
        rcases List.mem_filterMap.mp hc' with ⟨r, _, hr⟩
        cases hrc : rc r with
        | none => simp [hrc] at hr
        | some p =>
          simp only [hrc] at hr
          by_cases hf : isSameEpkForgery qStar p.1
          · simp only [hf, ↓reduceIte, Option.some.injEq] at hr
            exact ⟨r, p, hrc, hf, hr ▸ hd⟩
          · simp [hf] at hr
      · rintro ⟨r, p, hrc, hf, hd⟩
        exact ⟨p.1.aeadCt, List.mem_filterMap.mpr ⟨r, List.mem_finRange r, by simp [hrc, hf]⟩,
          hf.2.2, hd⟩
    by_cases h : ∃ r : Fin qD, ∃ p, rc r = some p ∧
        (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)
    · rw [decide_eq_true (hiff.mpr h), ite_eq_left rfl, ite_eq_left h]; rfl
    · rw [decide_eq_false (mt hiff.mp h), ite_eq_right (by decide : ¬ (true = false)),
        ite_eq_right h, ENNReal.ofReal_zero]
  dsimp only [Function.comp_apply]
  rw [show (∑ b : Fin qD → Option (DecapQuery T × U12Outcome T.Note), _) = _ from
    (Finset.sum_congr rfl fun rc _ => by convert hterm rc)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by split_ifs <;> positivity,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)]
  unfold measProb; simp_rw [QState.norm_sq_eq]
  have hpush : ∀ rc : Fin qD → Option (DecapQuery T × U12Outcome T.Note),
      (if ∃ r : Fin qD, ∃ p, rc r = some p ∧
          (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)
        then ∑ t, ‖(if t.2.2.1.2 = rc then ψ t else 0)‖ ^ 2 else 0) =
      ∑ t, if t.2.2.1.2 = rc ∧ ∃ r : Fin qD, ∃ p, rc r = some p ∧
          (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)
        then ‖ψ t‖ ^ 2 else 0 := fun rc => by
    by_cases h : ∃ r : Fin qD, ∃ p, rc r = some p ∧
        (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)
    · simp only [h, ↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    · simp only [h, ↓reduceIte, and_false, Finset.sum_const_zero]
  change (∑ rc, if ∃ r : Fin qD, ∃ p, rc r = some p ∧
        (isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome)
      then ∑ t, ‖(if t.2.2.1.2 = rc then ψ t else 0)‖ ^ 2 else 0) = _
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t.2.2.1.2]
  · change (if t.2.2.1.2 = t.2.2.1.2 ∧ _ then ‖ψ t‖ ^ 2 else 0) =
      ‖(if _ then ψ t else 0)‖ ^ 2
    dsimp only
    by_cases h : ∃ r : Fin qD, ∃ p, t.2.2.1.2 r = some p ∧
        isSameEpkForgery qStar p.1 ∧ (cfg.alg.aeadDecrypt kStar p.1.aeadCt).isSome = true
    · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun hc => h hc.2), ite_eq_right h, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
  · intro rc _ hne; simp [Ne.symm hne]
  · simp

/-- Explicit `kStar`-free, `ssStar`-free, `msgEnum`-free `AeadIntCtxtAdversary` (with
secret-free `O_dec`) measuring the decryption transcript of Game 3. -/
noncomputable def implIntCtxtAdversary (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) : AeadIntCtxtAdversary T.AeadCt where
  forge cStar :=
    cfg.secretDist.bind fun s =>
    (uniform (T.Div → T.Seed)).bind fun rhoOf =>
    (uniform T.Msg).bind fun mStar =>
    (uniform (BitVec m)).bind fun rBits =>
    implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
      let pubKeys := fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))
      let ctStar := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits)
        (pubKeys cfg.challengeIdx) mStar
      let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
      if pkHashNoCollPub cfg pubKeys hPk then
        measureRecForgeriesPMF qStar
          (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
          (by
            dsimp only [implG3StateRaw]
            rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])
      else PMF.pure []
  maxQueries := qD
  forge_len_le := fun cStar L hL => by
    unfold implBind7Tables at hL
    simp only [PMF.mem_support_bind_iff] at hL
    rcases hL with ⟨s, _, rhoOf, _, mStar, _, rBits, _, hDiv, _, hCt, _, hSs, _, hFb, _,
      hPk, _, hKdf, _, hQ, _, hL'⟩
    split_ifs at hL' with hnc
    · unfold measureRecForgeriesPMF at hL'
      obtain ⟨rc, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hL'
      exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
    · rw [PMF.mem_support_pure_iff] at hL'; simp [hL']

omit [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.PkHash] [Fintype T.FoRand]
  [DecidableEq T.PkHash] in
/-- Distribution reordering relating `honestSampleDist` plus `(hCt, hPk, hQ)` to
`implIntCtxtAdversary`'s sampling order (`kBits` outside, `ssBits` dropped, tables via
`implBind7Tables`). -/
private theorem impl_game2d_to_game3_dist_eq {β : Type} (cfg : HonestQromConfig T M m)
    (winBody : T.SecretVec → (T.Div → T.Seed) → T.Msg → BitVec m → BitVec m →
      LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
      (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β) :
    ((honestSampleDist cfg).bind fun smp =>
      (uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (T.Ct → BitVec m)).bind fun hQ =>
        winBody smp.secretVec smp.rhoOf smp.mStar smp.rStarBits smp.kStarBits
          smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ) =
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (uniform T.AeadKey).bind fun kStar =>
      cfg.secretDist.bind fun s =>
      (uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun mStar =>
      (uniform (BitVec m)).bind fun rBits =>
      implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
        winBody s rhoOf mStar rBits (cfg.codec.toAeadKeyEquiv.symm kStar)
          hDiv hCt hSs hFb hPk hKdf hQ := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  have hkey_eq : (uniform T.AeadKey) = (uniform (BitVec m)).map cfg.codec.toAeadKeyEquiv := by
    ext k; rw [PMF.map_apply, tsum_eq_single (cfg.codec.toAeadKeyEquiv.symm k)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, uniform_apply]
      exact congrArg (· ⁻¹) (congrArg Nat.cast (Fintype.card_congr cfg.codec.toAeadKeyEquiv).symm)
    · intro b' hb'; simp [show k ≠ cfg.codec.toAeadKeyEquiv b' from
        fun e => hb' (cfg.codec.toAeadKeyEquiv.injective (by simp [e]))]
  rw [hkey_eq, PMF.bind_map]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  unfold honestSampleDist
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hreorder_tbl : ∀ (body : LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m →
      LiveFbTbl T m → (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β),
      ((uniform (BitVec m)).bind fun _ssB =>
        (uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          body hDiv hCt hSs hFb hPk hKdf hQ) =
      implBind7Tables cfg body := fun body => by
    have hdrop : ((uniform (BitVec m)).bind fun _ssB =>
        (uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          body hDiv hCt hSs hFb hPk hKdf hQ) =
      (uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          body hDiv hCt hSs hFb hPk hKdf hQ := by
      ext u; rw [PMF.bind_apply, ENNReal.tsum_mul_right, (uniform (BitVec m)).tsum_coe, one_mul]
    refine hdrop.trans ?_
    unfold implBind7Tables
    exact congrArg ((uniform (LiveDivTbl T m)).bind ·) (funext fun _ => pmf_bind_reorder6_ihq _ _ _ _ _ _ _)
  have hmove_k : ∀ {α₁ α₂ α₃ α₄ α₅ α₆ : Type}
      (p₁ : PMF α₁) (p₂ : PMF α₂) (p₃ : PMF α₃) (p₄ : PMF α₄) (p₅ : PMF α₅) (p₆ : PMF α₆)
      (f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → PMF β),
      (p₆.bind fun a₆ => p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ =>
        p₄.bind fun a₄ => p₅.bind fun a₅ => f a₁ a₂ a₃ a₄ a₅ a₆) =
      (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ => p₄.bind fun a₄ =>
        p₅.bind fun a₅ => p₆.bind fun a₆ => f a₁ a₂ a₃ a₄ a₅ a₆) :=
    fun p₁ p₂ p₃ p₄ p₅ p₆ f => by
      refine (PMF.bind_comm _ _ _).trans (congrArg (p₁.bind ·) (funext fun _ => ?_))
      refine (PMF.bind_comm _ _ _).trans (congrArg (p₂.bind ·) (funext fun _ => ?_))
      refine (PMF.bind_comm _ _ _).trans (congrArg (p₃.bind ·) (funext fun _ => ?_))
      refine (PMF.bind_comm _ _ _).trans (congrArg (p₄.bind ·) (funext fun _ => ?_))
      exact PMF.bind_comm _ _ _
  trans (cfg.secretDist.bind fun s =>
      (uniform (T.Div → T.Seed)).bind fun rhoOf =>
      (uniform T.Msg).bind fun mStar =>
      (uniform (BitVec m)).bind fun rBits =>
      (uniform (BitVec m)).bind fun _ssB =>
      (uniform (BitVec m)).bind fun kBits =>
      (uniform (LiveDivTbl T m)).bind fun hDiv =>
      (uniform (LiveSsTbl T m)).bind fun hSs =>
      (uniform (LiveFbTbl T m)).bind fun hFb =>
      (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      (uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (T.Ct → BitVec m)).bind fun hQ =>
        winBody s rhoOf mStar rBits kBits hDiv hCt hSs hFb hPk hKdf hQ)
  · refine pmf_bind_congr_ihq rfl fun s =>
      pmf_bind_unif_congr_ihq _ _ fun rhoOf =>
      pmf_bind_unif_congr_ihq _ _ fun mStar =>
      pmf_bind_unif_congr_ihq _ _ fun rBits =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun kBits =>
      pmf_bind_unif_congr_ihq _ _ fun hDiv =>
      pmf_bind_unif_congr_ihq _ _ fun hSs =>
      pmf_bind_unif_congr_ihq _ _ fun hFb =>
      pmf_bind_unif_congr_ihq _ _ fun hKdf =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ => rfl
  refine (hmove_k cfg.secretDist (uniform (T.Div → T.Seed)) (uniform T.Msg)
    (uniform (BitVec m)) (uniform (BitVec m)) (uniform (BitVec m))
    fun s rhoOf mStar rBits _ssB kBits =>
      (uniform (LiveDivTbl T m)).bind fun hDiv =>
      (uniform (LiveSsTbl T m)).bind fun hSs =>
      (uniform (LiveFbTbl T m)).bind fun hFb =>
      (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      (uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (T.Ct → BitVec m)).bind fun hQ =>
        winBody s rhoOf mStar rBits kBits hDiv hCt hSs hFb hPk hKdf hQ).symm.trans ?_
  refine pmf_bind_congr_ihq rfl fun kBits =>
    pmf_bind_congr_ihq rfl fun s =>
    pmf_bind_congr_ihq rfl fun rhoOf =>
    pmf_bind_congr_ihq rfl fun mStar =>
    pmf_bind_congr_ihq rfl fun rBits =>
      hreorder_tbl (winBody s rhoOf mStar rBits kBits)

omit [Fintype T.FoRand] in
/-- **Hop G2d_clean → G3:** guards same-`epk` challenge forgeries, eliminating `kStar` completely
and reducing directly to `aeadIntCtxtAdvantage` of `implIntCtxtAdversary` (zero `LiveHop12Witness`). -/
private theorem impl_game2d_to_game3_intCtxt_le (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    |probImplG2dClean cfg A b - probImplG3 cfg A b| ≤
      (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (implIntCtxtAdversary cfg A)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let _ : DecidableEq T.AeadCt := T.decEqAeadCt
  let SameEpk (qStar : DecapQuery T) (kStar : T.AeadKey) (q : DecapQuery T) : Prop :=
    isSameEpkForgery qStar q ∧ (cfg.alg.aeadDecrypt kStar q.aeadCt).isSome
  -- Pointwise guard bound for fixed `(smp, hCt, hPk, hQ)`.
  have hpt : ∀ (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hQ : T.Ct → BitVec m),
      let pubKeys := fun j => (smp.pubKeys cfg j).2
      let qStar := smp.challengeQuery cfg b
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
      |(if pkHashNoColl cfg smp hPk then
          measProb (implCompOutProj A pv)
            (implG2dStateRaw cfg A b pubKeys (smp.challengeCt cfg) smp.kStarBits
              smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ) else 0) -
        (if pkHashNoColl cfg smp hPk then
          measProb (implCompOutProj A pv)
            (implG3StateRaw cfg A pubKeys (smp.challengeCt cfg) (smp.challengeAeadCt cfg b)
              smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ) else 0)| ≤
      if pkHashNoColl cfg smp hPk then
        measProb (recHitProj (SameEpk qStar (smp.kStar cfg)))
          (implG3StateRaw cfg A pubKeys (smp.challengeCt cfg) (smp.challengeAeadCt cfg b)
            smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)
      else 0 := by
    intro smp hCt hPk hQ pubKeys qStar pv
    by_cases hnc : pkHashNoColl cfg smp hPk
    · rw [ite_eq_left hnc, ite_eq_left hnc, ite_eq_left hnc]
      exact abs_measProb_mixed_sub_guarded_le_hitProb_gen A pv (dummyAnchor cfg)
        (implOtherTablesRaw smp.hDiv hCt smp.hFb hPk smp.hKdf)
        (compO_isUnitary m) (implCompHssStepOpt_isUnitary _ _ _ _ _)
        compO_recPred_comm (implCompHssStepOpt_recPred_comm cfg pubKeys hPk none _)
        (SameEpk qStar (smp.kStar cfg))
        (decapRespG2d cfg pubKeys qStar (smp.kStar cfg) hQ hPk smp.hKdf)
        (decapRespG3 cfg pubKeys qStar hQ hPk smp.hKdf)
        (fun q _ hnb => by
          unfold decapRespG2d decapRespG3
          by_cases hct : q.ctX = qStar.ctX
          · rw [ite_eq_left hct, ite_eq_left hct]
            by_cases hepk : q.epk = qStar.epk
            · rw [ite_eq_left hepk]
              by_cases hae : q.aeadCt = qStar.aeadCt
              · rw [ite_eq_left hae]
              · rw [ite_eq_right hae]
                have hdec : cfg.alg.aeadDecrypt (smp.kStar cfg) q.aeadCt = none := by
                  cases hd : cfg.alg.aeadDecrypt (smp.kStar cfg) q.aeadCt with
                  | none => rfl
                  | some pt => exact absurd ⟨⟨hct, hepk, hae⟩, by simp [hd]⟩ hnb
                simp [hdec]
            · rw [ite_eq_right hepk]
          · rw [ite_eq_right hct, ite_eq_right hct])
        (mixedInitState (A.toInteractiveQAlg pv) .H_FO (dummyAnchor cfg))
        (fun _ _ _ rc' _ hne => by
          simp [mixedInitState, tensorDB_apply, ancillaEmbed, mixedPurifiedInit]
          intro _ _ hrc; exact absurd hrc hne)
        (norm_mixedInitState_ihq _ _)
        (implCompOutProj_isProj A pv) (implCompOutProj_comm_recPredOp A pv)
    · rw [ite_eq_right hnc, ite_eq_right hnc, ite_eq_right hnc, sub_self, abs_zero]
  let P := HonestSample T m × (T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Ct → BitVec m)
  let μFull : PMF P :=
    (honestSampleDist cfg).bind fun smp => (uniform (T.Ct → BitVec m)).bind fun hCt =>
    (uniform (T.Pk → BitVec m)).bind fun hPk => (uniform (T.Ct → BitVec m)).bind fun hQ =>
      PMF.pure (smp, hCt, hPk, hQ)
  have havg_eq : ∀ (F : P → ℝ), (∀ p, 0 ≤ F p ∧ F p ≤ 1) →
      honestSampleAvg cfg (fun smp =>
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          (∑ hQ : T.Ct → BitVec m, F (smp, hCt, hPk, hQ)) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) =
      ∑' p : P, (μFull p).toReal * F p := fun F hF => by
    let cCt : ℝ := (Fintype.card (T.Ct → BitVec m) : ℝ)
    let cPk : ℝ := (Fintype.card (T.Pk → BitVec m) : ℝ)
    have hμ_val : ∀ (smp : HonestSample T m) (hCt : T.Ct → BitVec m)
        (hPk : T.Pk → BitVec m) (hQ : T.Ct → BitVec m),
        (μFull (smp, hCt, hPk, hQ)).toReal =
          (honestSampleDist cfg smp).toReal * (cCt⁻¹ * cPk⁻¹ * cCt⁻¹) := by
      intro smp hCt hPk hQ
      have he : μFull (smp, hCt, hPk, hQ) =
          honestSampleDist cfg smp * (uniform (T.Ct → BitVec m) hCt *
            (uniform (T.Pk → BitVec m) hPk * uniform (T.Ct → BitVec m) hQ)) := by
        have hstep : ∀ {α β : Type} (p : PMF α) (g : α → PMF β) (a : α) (b : β),
            (∀ a', a' ≠ a → g a' b = 0) → (p.bind g) b = p a * g a b :=
          fun p g a b h0 => by
            rw [PMF.bind_apply, tsum_eq_single a (fun a' hne => by rw [h0 a' hne, mul_zero])]
        have hzero : ∀ {α : Type} (p : PMF α) (f : α → ENNReal),
            (∀ a, f a = 0) → ∑' a, p a * f a = 0 :=
          fun p f hf => by simp_rw [hf, mul_zero, tsum_zero]
        dsimp only [μFull]
        rw [hstep _ _ smp _ (fun smp' hne => by
          rw [PMF.bind_apply]; refine hzero _ _ fun hCt' => ?_
          rw [PMF.bind_apply]; refine hzero _ _ fun hPk' => ?_
          rw [PMF.bind_apply]; refine hzero _ _ fun hQ' => ?_
          rw [PMF.pure_apply, ite_eq_right (fun h => hne (congrArg Prod.fst h).symm)])]
        congr 1
        rw [hstep _ _ hCt _ (fun hCt' hne => by
          rw [PMF.bind_apply]; refine hzero _ _ fun hPk' => ?_
          rw [PMF.bind_apply]; refine hzero _ _ fun hQ' => ?_
          rw [PMF.pure_apply, ite_eq_right (fun h => hne (congrArg (fun x => x.2.1) h).symm)])]
        congr 1
        rw [hstep _ _ hPk _ (fun hPk' hne => by
          rw [PMF.bind_apply]; refine hzero _ _ fun hQ' => ?_
          rw [PMF.pure_apply, ite_eq_right (fun h => hne (congrArg (fun x => x.2.2.1) h).symm)])]
        congr 1
        rw [hstep _ _ hQ _ (fun hQ' hne => by
          rw [PMF.pure_apply, ite_eq_right (fun h => hne (congrArg (fun x => x.2.2.2) h).symm)])]
        simp [PMF.pure_apply]
      rw [he]
      simp only [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, cCt, cPk]
      ring
    have hsum_F : Summable fun p : P => (μFull p).toReal * F p :=
      (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (ENNReal.tsum_le_tsum fun p => by
          simpa using mul_le_mul_right (ENNReal.ofReal_le_one.mpr (hF p).2) (μFull p)).trans_eq
          μFull.tsum_coe)).congr fun p => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hF p).1]
    have hsum_prod : Summable fun x : HonestSample T m ×
        ((T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Ct → BitVec m)) =>
        (μFull (x.1, x.2)).toReal * F (x.1, x.2) := hsum_F
    rw [show (∑' p : P, (μFull p).toReal * F p) =
        ∑' smp : HonestSample T m,
          ∑' r : (T.Ct → BitVec m) × (T.Pk → BitVec m) × (T.Ct → BitVec m),
            (μFull (smp, r)).toReal * F (smp, r) from
      hsum_prod.tsum_prod]
    unfold honestSampleAvg
    refine tsum_congr fun smp => ?_
    rw [tsum_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hμ_val smp, mul_assoc, ← Finset.mul_sum]
    congr 1
    dsimp only [cCt, cPk]
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun hCt _ =>
      Finset.sum_congr rfl fun hPk _ =>
        Finset.sum_congr rfl fun hQ _ => by ring
  let F1 (p : P) : ℝ :=
    if pkHashNoColl cfg p.1 p.2.2.1 then
      measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (p.1.pubKeys cfg j).2, cfg.ivkC,
        p.1.challengeQuery cfg b⟩)
        (implG2dStateRaw cfg A b (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
          p.1.kStarBits p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
    else 0
  let F2 (p : P) : ℝ :=
    if pkHashNoColl cfg p.1 p.2.2.1 then
      measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (p.1.pubKeys cfg j).2, cfg.ivkC,
        p.1.challengeQuery cfg b⟩)
        (implG3StateRaw cfg A (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
          (p.1.challengeAeadCt cfg b) p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
    else 0
  let HitF (p : P) : ℝ :=
    if pkHashNoColl cfg p.1 p.2.2.1 then
      measProb (recHitProj (SameEpk (p.1.challengeQuery cfg b) (p.1.kStar cfg)))
        (implG3StateRaw cfg A (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
          (p.1.challengeAeadCt cfg b) p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
    else 0
  have hF1 : ∀ p, 0 ≤ F1 p ∧ F1 p ≤ 1 := fun p => by
    dsimp only [F1]; split_ifs
    · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A _) (by
        dsimp only [implG2dStateRaw]
        rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
          norm_mixedInitState_ihq])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hF2 : ∀ p, 0 ≤ F2 p ∧ F2 p ≤ 1 := fun p => by
    dsimp only [F2]; split_ifs
    · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A _) (by
        dsimp only [implG3StateRaw]
        rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
          norm_mixedInitState_ihq])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hHit : ∀ p, 0 ≤ HitF p ∧ HitF p ≤ 1 := fun p => by
    dsimp only [HitF]; split_ifs
    · exact ⟨measProb_nonneg _ _, measProb_le_one (recHitProj_isProj _) (by
        dsimp only [implG3StateRaw]
        rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
          (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
          norm_mixedInitState_ihq])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hpush_ite : ∀ (f : P → ℝ),
      honestSampleAvg cfg (fun smp =>
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          if pkHashNoColl cfg smp hPk then
            (∑ hQ : T.Ct → BitVec m, f (smp, hCt, hPk, hQ)) / (Fintype.card (T.Ct → BitVec m) : ℝ)
          else 0) / ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) =
      honestSampleAvg cfg (fun smp =>
        (∑ hCt : T.Ct → BitVec m, ∑ hPk : T.Pk → BitVec m,
          (∑ hQ : T.Ct → BitVec m, if pkHashNoColl cfg smp hPk then f (smp, hCt, hPk, hQ) else 0) /
            (Fintype.card (T.Ct → BitVec m) : ℝ)) /
          ((Fintype.card (T.Ct → BitVec m) : ℝ) * (Fintype.card (T.Pk → BitVec m) : ℝ))) := fun f =>
    congrArg (honestSampleAvg cfg) (funext fun smp => congrArg (· / _) <|
      Finset.sum_congr rfl fun hCt _ => Finset.sum_congr rfl fun hPk _ => by
        by_cases h : pkHashNoColl cfg smp hPk <;> simp [h])
  have h1_eq : probImplG2dClean cfg A b = ∑' p : P, (μFull p).toReal * F1 p :=
    (hpush_ite (fun p =>
      measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (p.1.pubKeys cfg j).2, cfg.ivkC,
        p.1.challengeQuery cfg b⟩)
        (implG2dStateRaw cfg A b (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
          p.1.kStarBits p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2))).trans
      (havg_eq F1 hF1)
  have h2_eq : probImplG3 cfg A b = ∑' p : P, (μFull p).toReal * F2 p :=
    (hpush_ite (fun p =>
      measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (p.1.pubKeys cfg j).2, cfg.ivkC,
        p.1.challengeQuery cfg b⟩)
        (implG3StateRaw cfg A (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
          (p.1.challengeAeadCt cfg b) p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2))).trans
      (havg_eq F2 hF2)
  have hle : |probImplG2dClean cfg A b - probImplG3 cfg A b| ≤ ∑' p : P, (μFull p).toReal * HitF p := by
    rw [h1_eq, h2_eq]
    exact abs_pmf_tsum_sub_le_pt_ihq μFull F1 F2 HitF hF1 hF2 hHit
      (fun ⟨smp, hCt, hPk, hQ⟩ => hpt smp hCt hPk hQ)
  have heq_hit : (∑' p : P, (μFull p).toReal * HitF p) =
        (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (implIntCtxtAdversary cfg A)).toReal := by
    have hR : (∑' p : P, (μFull p).toReal * HitF p) =
        ((μFull.bind fun p => bernoulliPMF (HitF p) (hHit p).1 (hHit p).2) true).toReal := by
      rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      exact tsum_congr fun _ => by rw [ENNReal.toReal_mul, bernoulliPMF_true_toReal]
    rw [hR]; congr 1
    unfold aeadIntCtxtAdvantage implIntCtxtAdversary
    have hL : (μFull.bind fun p => bernoulliPMF (HitF p) (hHit p).1 (hHit p).2) true =
        (μFull.bind fun p =>
          let kStar := p.1.kStar cfg
          let qStar := p.1.challengeQuery cfg b
          let pubKeys := fun j => (p.1.pubKeys cfg j).2
          (if pkHashNoCollPub cfg pubKeys p.2.2.1 then
            measureRecForgeriesPMF qStar
              (implG3StateRaw cfg A pubKeys (p.1.challengeCt cfg) (p.1.challengeAeadCt cfg b)
                p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
              (by
                dsimp only [implG3StateRaw]
                rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
                  (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
                  norm_mixedInitState_ihq])
          else PMF.pure []).map fun L =>
            decide (∃ c' ∈ L, c' ≠ p.1.challengeAeadCt cfg b ∧
              (cfg.alg.aeadDecrypt kStar c').isSome)) true := by
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun p => congrArg (μFull p * ·) ?_
      by_cases hnc : pkHashNoColl cfg p.1 p.2.2.1
      · have hncp : pkHashNoCollPub cfg (fun j => (p.1.pubKeys cfg j).2) p.2.2.1 := hnc
        simp only [HitF, hnc, hncp, ↓reduceIte]
        have hw := measureRecForgeriesPMF_win_toReal cfg (p.1.challengeQuery cfg b) (p.1.kStar cfg)
          (implG3StateRaw cfg A (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
            (p.1.challengeAeadCt cfg b) p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
          (by
            dsimp only [implG3StateRaw]
            rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])
        change ENNReal.ofReal (measProb (recHitProj (SameEpk (p.1.challengeQuery cfg b) (p.1.kStar cfg))) _) = _
        rw [← hw, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
        rfl
      · have hncp : ¬ pkHashNoCollPub cfg (fun j => (p.1.pubKeys cfg j).2) p.2.2.1 := hnc
        simp only [HitF, hnc, hncp, ↓reduceIte, PMF.pure_map]
        change ENNReal.ofReal 0 = (PMF.pure false) true
        simp [PMF.pure_apply]
    rw [hL]
    let winBody (s : T.SecretVec) (rhoOf : T.Div → T.Seed) (mStar : T.Msg)
        (rBits kBits : BitVec m) (hDiv : LiveDivTbl T m) (hCt : T.Ct → BitVec m)
        (hSs : LiveSsTbl T m) (hFb : LiveFbTbl T m) (hPk : T.Pk → BitVec m)
        (hKdf : LiveKdfTbl T m) (hQ : T.Ct → BitVec m) : PMF Bool :=
      let pubKeys := fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j))
      let ctStar := cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits) (pubKeys cfg.challengeIdx) mStar
      let cStar := cfg.alg.aeadEncrypt (cfg.codec.toAeadKeyEquiv kBits) (cfg.challengePt b)
      let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
      (if pkHashNoCollPub cfg pubKeys hPk then
        measureRecForgeriesPMF qStar
          (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
          (by
            dsimp only [implG3StateRaw]
            rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])
      else PMF.pure []).map fun L =>
        decide (∃ c' ∈ L, c' ≠ cStar ∧
          (cfg.alg.aeadDecrypt (cfg.codec.toAeadKeyEquiv kBits) c').isSome)
    have hd := impl_game2d_to_game3_dist_eq cfg winBody
    have hlhs : ((μFull.bind fun p =>
        (if pkHashNoCollPub cfg (fun j => (p.1.pubKeys cfg j).2) p.2.2.1 then
          measureRecForgeriesPMF (p.1.challengeQuery cfg b)
            (implG3StateRaw cfg A (fun j => (p.1.pubKeys cfg j).2) (p.1.challengeCt cfg)
              (p.1.challengeAeadCt cfg b) p.1.hDiv p.2.1 p.1.hSs p.1.hFb p.2.2.1 p.1.hKdf p.2.2.2)
            (by
              dsimp only [implG3StateRaw]
              rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
                (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
                norm_mixedInitState_ihq])
        else PMF.pure []).map fun L =>
          decide (∃ c' ∈ L, c' ≠ p.1.challengeAeadCt cfg b ∧
            (cfg.alg.aeadDecrypt (p.1.kStar cfg) c').isSome))) =
        ((honestSampleDist cfg).bind fun smp =>
          (uniform (T.Ct → BitVec m)).bind fun hCt =>
          (uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Ct → BitVec m)).bind fun hQ =>
            winBody smp.secretVec smp.rhoOf smp.mStar smp.rStarBits smp.kStarBits
              smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ) := by
      dsimp only [μFull]
      simp only [PMF.bind_bind, PMF.pure_bind]
      rfl
    have hrhs : (uniform T.AeadKey).bind (fun kStar =>
        cfg.secretDist.bind fun s =>
        (uniform (T.Div → T.Seed)).bind fun rhoOf =>
        (uniform T.Msg).bind fun mStar =>
        (uniform (BitVec m)).bind fun rBits =>
        implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
          winBody s rhoOf mStar rBits (cfg.codec.toAeadKeyEquiv.symm kStar)
            hDiv hCt hSs hFb hPk hKdf hQ) =
        (uniform T.AeadKey).bind fun kStar =>
          ((implIntCtxtAdversary cfg A).forge (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))).map
            fun L => decide (∃ c' ∈ L, c' ≠ cfg.alg.aeadEncrypt kStar (cfg.challengePt b) ∧
              (cfg.alg.aeadDecrypt kStar c').isSome) := by
      refine pmf_bind_congr_ihq rfl fun kStar => ?_
      dsimp only [implIntCtxtAdversary, winBody, implBind7Tables]
      simp only [PMF.map_bind, Equiv.apply_symm_apply]
    exact congrArg (· true) (hlhs.trans (hd.trans hrhs))
  exact hle.trans_eq heq_hit

/-! ## Section 4: Milestone 4 — MLWR, AEAD IND-CPA, and Public Capstone -/

section Milestone4

variable {Secret EncSecret Matrix Sample CtU CtMask CtTag : Type}
  [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag]

/-- Mapping `uniform` along an equivalence yields `uniform` on the target type. -/
private theorem uniform_map_equiv_ihq {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniform α).map e = uniform β := by
  ext y; rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, uniform_apply]
    exact congrArg (· ⁻¹) (congrArg Nat.cast (Fintype.card_congr e))
  · intro x hx; simp [show y ≠ e x from fun h => hx (e.injective (by simp [h]))]

omit [Fintype T.AeadCt] [Fintype T.Note] [Fintype T.PkHash] [Fintype T.FoRand]
  [DecidableEq T.PkHash] in
/-- Commuting an independent `PMF` bind across `implBind7Tables`. -/
private theorem bind_implBind7Tables_comm {α β : Type} (cfg : HonestQromConfig T M m)
    (p : PMF α)
    (f : α → LiveDivTbl T m → (T.Ct → BitVec m) → LiveSsTbl T m → LiveFbTbl T m →
         (T.Pk → BitVec m) → LiveKdfTbl T m → (T.Ct → BitVec m) → PMF β) :
    (p.bind fun a => implBind7Tables cfg (f a)) =
      implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
        p.bind fun a => f a hDiv hCt hSs hFb hPk hKdf hQ := by
  unfold implBind7Tables
  refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => ?_)
  refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => ?_)
  refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => ?_)
  refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => ?_)
  refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => ?_)
  refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => ?_)
  exact PMF.bind_comm _ _ _

/-- One execution of the Game 3 secret-free oracle simulator over uniformly sampled
auxiliary tables `(hDiv, hCt, hSs, hFb, hPk, hKdf, hQ)`. -/
noncomputable def implSampleRun (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (pubKeys : Fin M → T.Pk) (ctStar : T.Ct) (cStar : T.AeadCt) : PMF Bool :=
  let _ := b
  implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
    let qStar : DecapQuery T := ⟨cfg.epkStar, cStar, ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let p : ℝ := if pkHashNoCollPub cfg pubKeys hPk then
      measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cStar hDiv hCt hSs hFb hPk hKdf hQ)
      else 0
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      dsimp only [p]; split_ifs
      · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
          dsimp only [implG3StateRaw]
          rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
            (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
            norm_mixedInitState_ihq])⟩
      · exact ⟨le_rfl, zero_le_one⟩
    bernoulliPMF p hp.1 hp.2

/-- Acceptance probability of Game 3 with `HonestMlwrBridge` public keys and challenge ciphertext
expanded from `rStar ← uniform T.FoRand`. -/
noncomputable def probImplG3Gen (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (genSecret : T.FoRand → EncSecret)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
    (uniform T.FoRand).bind fun rStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          (genSecret rStar) mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) true).toReal

/-- Acceptance probability of Game 3 after replacing `genSecret rStar` with `pke.encSecretDist`. -/
noncomputable def probImplG3Mlwr (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (((mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
    (uniform T.Msg).bind fun mStar =>
    pke.encSecretDist.bind fun rStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          rStar mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) true).toReal

/-- Acceptance probability of Game 4 with uniform `(inst, u, v)` and real AEAD encryption of
`cfg.challengePt b`. -/
noncomputable def probImplG4Mlwr (cfg : HonestQromConfig T M m)
    (A : InteractiveXiphosQAdv T M m qD W)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct) (b : Bool) : ℝ :=
  letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
  (((mlwrUniformDist T.Seed Sample M).bind fun inst =>
    (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (u, v))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) true).toReal

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **Exact bridge `probImplG3 = probImplG3Gen` (zero error):** pushes `(secretDist, rhoOf)` to
the seeded MLWR distribution via `br.secretDist_eq` and `uniform_map_restrict_equiv_ihq`, drops
the unused `ssStarBits`, and aligns table ordering via `pmf_bind_reorder6_ihq`. -/
theorem probImplG3_eq_game3Gen (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    probImplG3 cfg A b =
      probImplG3Gen cfg br.pke br.genMat br.genSecret br.encodePk br.encodeCt A b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  -- Express `probImplG3` as a `PMF Bool` true-probability over `honestSampleDist × (hCt, hPk, hQ)`.
  let g3p (smp : HonestSample T m) (hCt : T.Ct → BitVec m) (hPk : T.Pk → BitVec m)
      (hQ : T.Ct → BitVec m) : ℝ :=
    if pkHashNoCollPub cfg (fun j => (smp.pubKeys cfg j).2) hPk then
      measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2, cfg.ivkC,
        smp.challengeQuery cfg b⟩)
        (implG3StateRaw cfg A (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
          (smp.challengeAeadCt cfg b) smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)
    else 0
  have hg3p : ∀ smp hCt hPk hQ, 0 ≤ g3p smp hCt hPk hQ ∧ g3p smp hCt hPk hQ ≤ 1 :=
    fun smp hCt hPk hQ => by
      dsimp only [g3p]; split_ifs
      · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A _) (by
          dsimp only [implG3StateRaw]
          rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
            (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
            norm_mixedInitState_ihq])⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have h3_eq_bind : probImplG3 cfg A b =
      (((honestSampleDist cfg).bind fun smp =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          bernoulliPMF (g3p smp hCt hPk hQ) (hg3p _ _ _ _).1 (hg3p _ _ _ _).2) true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    unfold probImplG3 honestSampleAvg
    refine tsum_congr fun smp => ?_
    rw [ENNReal.toReal_mul]; congr 1
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
    have hmid : ∀ hCt : T.Ct → BitVec m,
        (((uniform (T.Pk → BitVec m)).bind fun hPk =>
          (uniform (T.Ct → BitVec m)).bind fun hQ =>
            bernoulliPMF (g3p smp hCt hPk hQ) (hg3p _ _ _ _).1 (hg3p _ _ _ _).2) true).toReal =
        (∑ hPk : T.Pk → BitVec m,
          (if pkHashNoColl cfg smp hPk then
            (∑ hQ : T.Ct → BitVec m,
              measProb (implCompOutProj A ⟨cfg.diversifiers, fun j => (smp.pubKeys cfg j).2,
                cfg.ivkC, smp.challengeQuery cfg b⟩)
                (implG3StateRaw cfg A (fun j => (smp.pubKeys cfg j).2) (smp.challengeCt cfg)
                  (smp.challengeAeadCt cfg b) smp.hDiv hCt smp.hSs smp.hFb hPk smp.hKdf hQ)) /
              (Fintype.card (T.Ct → BitVec m) : ℝ)
          else 0)) / (Fintype.card (T.Pk → BitVec m) : ℝ) := fun hCt => by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ true))]
      simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        pmfBind_bernoulli_true_toReal _ _ (fun hQ => hg3p smp hCt _ hQ),
        uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ← Finset.mul_sum, inv_mul_eq_div]
      rw [Finset.sum_div]
      refine congrArg (· / _) (Finset.sum_congr rfl fun hPk _ => ?_)
      by_cases hnc : pkHashNoColl cfg smp hPk
      · have hncp : pkHashNoCollPub cfg (fun j => (smp.pubKeys cfg j).2) hPk := hnc
        simp only [g3p, hnc, hncp, ↓reduceIte]
      · have hncp : ¬ pkHashNoCollPub cfg (fun j => (smp.pubKeys cfg j).2) hPk := hnc
        simp only [g3p, hnc, hncp, ↓reduceIte, Finset.sum_const_zero, zero_div]
    simp_rw [ENNReal.toReal_mul, uniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hmid, ← Finset.mul_sum, inv_mul_eq_div, ← Finset.sum_div, div_div, mul_comm]
  rw [h3_eq_bind]; unfold probImplG3Gen; congr 1; congr 1
  unfold honestSampleDist mlwrRealDist MLWRConfig.ofSeeded
  rw [br.secretDist_eq]
  simp only [PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  refine pmf_bind_congr_ihq rfl fun s => ?_
  -- Pull `rhoOf` out on the RHS via `uniform_map_restrict_equiv_ihq`.
  have hrho := uniform_map_restrict_equiv_ihq (β := T.Seed) cfg.diversifiers_injective
  have hrhs_rho :
      ((uniform (Fin M → T.Seed)).bind fun A_seed =>
        (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          implSampleRun cfg A b
            (fun j => br.encodePk (A_seed j) (br.pke.keyCfg.roundProd (br.genMat (A_seed j)) (br.secretEquiv s)))
            (br.encodeCt (br.pke.encrypt (br.genMat (A_seed cfg.challengeIdx))
              (br.pke.keyCfg.roundProd (br.genMat (A_seed cfg.challengeIdx)) (br.secretEquiv s))
              (br.genSecret rStar) mStar))
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) =
      ((uniform (T.Div → T.Seed)).bind fun rhoOf =>
        (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          implSampleRun cfg A b
            (fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
            (cfg.alg.pkeEncrypt rStar (cfg.alg.derivePk s (rhoOf (cfg.diversifiers cfg.challengeIdx))) mStar)
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))) := by
    rw [← hrho, PMF.bind_map]
    refine pmf_bind_congr_ihq rfl fun rhoOf =>
      pmf_bind_congr_ihq rfl fun mStar =>
      pmf_bind_congr_ihq rfl fun rStar =>
      pmf_bind_congr_ihq rfl fun kStar => ?_
    simp_rw [← br.derivePk_eq_encodePk, ← br.encrypt_eq_pkeEncrypt]
  rw [hrhs_rho]
  refine pmf_bind_unif_congr_ihq _ _ fun rhoOf =>
    pmf_bind_unif_congr_ihq _ _ fun mStar => ?_
  rw [← uniform_map_equiv_ihq cfg.codec.toFoRandEquiv, PMF.bind_map]
  refine pmf_bind_unif_congr_ihq _ _ fun rBits => ?_
  -- Drop unused `ssBits`, decode `kBits` via `toAeadKeyEquiv`, and reorder the 7 tables.
  have hinner : ∀ (kBits : BitVec m),
      ((uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          let smp : HonestSample T m := ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩
          bernoulliPMF (g3p smp hCt hPk hQ) (hg3p _ _ _ _).1 (hg3p _ _ _ _).2) =
      implSampleRun cfg A b
        (fun j => cfg.alg.derivePk s (rhoOf (cfg.diversifiers j)))
        (cfg.alg.pkeEncrypt (cfg.codec.toFoRandEquiv rBits)
          (cfg.alg.derivePk s (rhoOf (cfg.diversifiers cfg.challengeIdx))) mStar)
        (cfg.alg.aeadEncrypt (cfg.codec.toAeadKeyEquiv kBits) (cfg.challengePt b)) := fun kBits => by
    unfold implSampleRun implBind7Tables
    refine pmf_bind_unif_congr_ihq _ _ fun hDiv => ?_
    exact pmf_bind_reorder6_ihq (uniform (LiveSsTbl T m)) (uniform (LiveFbTbl T m))
      (uniform (LiveKdfTbl T m)) (uniform (T.Ct → BitVec m)) (uniform (T.Pk → BitVec m))
      (uniform (T.Ct → BitVec m)) fun hSs hFb hKdf hCt hPk hQ =>
        bernoulliPMF (g3p ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hQ)
          (hg3p _ _ _ _).1 (hg3p _ _ _ _).2
  dsimp only [Function.comp_apply]
  rw [← uniform_map_equiv_ihq cfg.codec.toAeadKeyEquiv, PMF.bind_map]
  dsimp only [Function.comp_def]
  trans ((uniform (BitVec m)).bind fun ssB =>
      (uniform (BitVec m)).bind fun kBits =>
      (uniform (LiveDivTbl T m)).bind fun hDiv =>
      (uniform (LiveSsTbl T m)).bind fun hSs =>
      (uniform (LiveFbTbl T m)).bind fun hFb =>
      (uniform (LiveKdfTbl T m)).bind fun hKdf =>
      (uniform (T.Ct → BitVec m)).bind fun hCt =>
      (uniform (T.Pk → BitVec m)).bind fun hPk =>
      (uniform (T.Ct → BitVec m)).bind fun hQ =>
        bernoulliPMF (g3p ⟨s, rhoOf, mStar, rBits, ssB, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hQ)
          (hg3p _ _ _ _).1 (hg3p _ _ _ _).2)
  · refine pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ =>
      pmf_bind_unif_congr_ihq _ _ fun _ => rfl
  have hdrop : ((uniform (BitVec m)).bind fun ssB =>
        (uniform (BitVec m)).bind fun kBits =>
        (uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          bernoulliPMF (g3p ⟨s, rhoOf, mStar, rBits, ssB, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hQ)
            (hg3p _ _ _ _).1 (hg3p _ _ _ _).2) =
      (uniform (BitVec m)).bind fun kBits =>
        (uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          bernoulliPMF (g3p ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hQ)
            (hg3p _ _ _ _).1 (hg3p _ _ _ _).2 := by
    ext u; rw [PMF.bind_apply]
    trans ∑' _ss : BitVec m, (uniform (BitVec m)) _ss *
      ((uniform (BitVec m)).bind fun kBits =>
        (uniform (LiveDivTbl T m)).bind fun hDiv =>
        (uniform (LiveSsTbl T m)).bind fun hSs =>
        (uniform (LiveFbTbl T m)).bind fun hFb =>
        (uniform (LiveKdfTbl T m)).bind fun hKdf =>
        (uniform (T.Ct → BitVec m)).bind fun hCt =>
        (uniform (T.Pk → BitVec m)).bind fun hPk =>
        (uniform (T.Ct → BitVec m)).bind fun hQ =>
          bernoulliPMF (g3p ⟨s, rhoOf, mStar, rBits, 0#m, kBits, hDiv, hSs, hFb, hKdf⟩ hCt hPk hQ)
            (hg3p _ _ _ _).1 (hg3p _ _ _ _).2) u
    · exact tsum_congr fun _ => rfl
    · rw [ENNReal.tsum_mul_right, (uniform (BitVec m)).tsum_coe, one_mul]
  exact hdrop.trans (pmf_bind_unif_congr_ihq _ _ fun kBits => hinner kBits)

/-- Distinguisher for the `genSecret` hop (`probImplG3Gen → probImplG3Mlwr`). -/
noncomputable def implGame3GenSecretDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) : EncSecret → PMF Bool :=
  fun rStar =>
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
      (uniform T.Msg).bind fun mStar =>
      (uniform T.AeadKey).bind fun kStar =>
        implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
          (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
            rStar mStar))
          (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

omit [Fintype Matrix] [Nonempty Matrix] [Fintype Sample] [Nonempty Sample]
  [Fintype CtU] [Nonempty CtU] [Fintype CtMask] [Nonempty CtMask]
  [Fintype CtTag] [Nonempty CtTag] in
/-- **`genSecret` hop (`probImplG3Gen → probImplG3Mlwr`).** -/
theorem impl_hop3_genSecret_prob_le (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (genSecret : T.FoRand → EncSecret)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    |probImplG3Gen cfg pke genMat genSecret encodePk encodeCt A b -
      probImplG3Mlwr cfg pke genMat encodePk encodeCt A b| ≤
      (samplerDistAdvantage genSecret pke.encSecretDist
        (implGame3GenSecretDist cfg pke genMat encodePk encodeCt A b)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  unfold probImplG3Gen probImplG3Mlwr
  have h1 : ((uniform T.FoRand).map genSecret).bind
        (implGame3GenSecretDist cfg pke genMat encodePk encodeCt A b) =
      (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
        (uniform T.FoRand).bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (genSecret rStar) mStar))
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) := by
    unfold implGame3GenSecretDist
    rw [PMF.bind_map]
    refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => PMF.bind_comm _ _ _)
  have h2 : pke.encSecretDist.bind
        (implGame3GenSecretDist cfg pke genMat encodePk encodeCt A b) =
      (mlwrRealDist (pke.keyCfg.ofSeeded genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar =>
        pke.encSecretDist.bind fun rStar =>
        (uniform T.AeadKey).bind fun kStar =>
          implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
            (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              rStar mStar))
            (cfg.alg.aeadEncrypt kStar (cfg.challengePt b)) := by
    unfold implGame3GenSecretDist
    refine (PMF.bind_comm _ _ _).trans (pmf_bind_congr_ihq rfl fun _ => PMF.bind_comm _ _ _)
  rw [← h1, ← h2]
  exact (pmfDist_toReal_eq_abs _ _).le

/-- One-shot `M`-block seeded MLWR distinguisher replacing all `M` public keys. -/
noncomputable def implGame34KeysDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    MLWRDistinguisher T.Seed Sample M where
  run inst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (uniform T.Msg).bind fun mStar =>
    pke.encSecretDist.bind fun rStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j))
        (encodeCt (pke.encrypt (genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
          rStar mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

/-- Single-secret (`1`-block) seeded MLWR distinguisher replacing `ct*` after keys are uniform. -/
noncomputable def implGame34CtDist (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    MLWRDistinguisher (T.Seed × Sample) (CtU × CtMask) 1 where
  run ctInst :=
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    (mlwrUniformDist T.Seed Sample M).bind fun bg =>
    (uniform T.Msg).bind fun mStar =>
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRun cfg A b
        (fun j => encodePk (Function.update bg.1 cfg.challengeIdx (ctInst.1 0).1 j)
          (Function.update bg.2 cfg.challengeIdx (ctInst.1 0).2 j))
        (encodeCt ((ctInst.2 0).1, pke.maskMsg (ctInst.2 0).2 mStar))
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))

omit [Fintype T.FoRand] [Fintype Matrix] [Nonempty Matrix] in
/-- **One-shot Hop `G3Mlwr → G4Mlwr` seeded MLWR reduction.** -/
theorem impl_hop34_mlwr_prob_le (cfg : HonestQromConfig T M m)
    (pke : MKeyPkeScheme Secret EncSecret Matrix Sample CtU CtMask CtTag T.Msg)
    (genMat : T.Seed → Matrix) (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    |probImplG3Mlwr cfg pke genMat encodePk encodeCt A b -
      probImplG4Mlwr cfg A encodePk encodeCt b| ≤
      (mlwrAdvantage (pke.ofSeeded genMat).keyCfg M
        (implGame34KeysDist cfg pke genMat encodePk encodeCt A b)).toReal +
      (mlwrAdvantage (pke.ofSeeded genMat).encMlwrConfig 1
        (implGame34CtDist cfg pke encodePk encodeCt A b)).toReal := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  let spke := pke.ofSeeded genMat
  let body (inst : MLWRInstance T.Seed Sample M) (ctRaw : CtU × CtTag) (_ : T.Msg) : PMF Bool :=
    (uniform T.AeadKey).bind fun kStar =>
      implSampleRun cfg A b (fun j => encodePk (inst.1 j) (inst.2 j)) (encodeCt ctRaw)
        (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
  let μMid := (mlwrUniformDist T.Seed Sample M).bind
    (implGame34KeysDist cfg pke genMat encodePk encodeCt A b).run
  let μMid' := (mlwrRealDist spke.encMlwrConfig 1).bind
    (implGame34CtDist cfg pke encodePk encodeCt A b).run
  let μ4' := (mlwrUniformDist (T.Seed × Sample) (CtU × CtMask) 1).bind
    (implGame34CtDist cfg pke encodePk encodeCt A b).run
  have hM : μMid = μMid' := mlwr_replace_keys_and_ct_bridge spke cfg.challengeIdx body
  have h4eq : (μ4' true).toReal = probImplG4Mlwr cfg A encodePk encodeCt b := by
    have he : μ4' = (mlwrUniformDist T.Seed Sample M).bind fun inst =>
        (uniform CtU).bind fun u => (uniform CtTag).bind fun v =>
          body inst (u, v) (Classical.arbitrary T.Msg) := by
      have hi : μ4' = (mlwrUniformDist T.Seed Sample M).bind fun inst =>
          (uniform CtU).bind fun u => (uniform CtTag).bind fun v =>
            (uniform T.Msg).bind fun mStar => body inst (u, v) mStar :=
        mlwr_replace_keys_and_ct_ideal spke cfg.challengeIdx body
      rw [hi]
      refine pmf_bind_congr_ihq rfl fun inst => pmf_bind_congr_ihq rfl fun u =>
        pmf_bind_congr_ihq rfl fun v => ?_
      ext x; rw [PMF.bind_apply]
      change ∑' _ : T.Msg, (uniform T.Msg) _ * (body inst (u, v) (Classical.arbitrary T.Msg)) x = _
      rw [ENNReal.tsum_mul_right, (uniform T.Msg).tsum_coe, one_mul]
    rw [he]; rfl
  have h1 : |probImplG3Mlwr cfg pke genMat encodePk encodeCt A b - (μMid true).toReal| ≤
      (mlwrAdvantage spke.keyCfg M
        (implGame34KeysDist cfg pke genMat encodePk encodeCt A b)).toReal := by
    unfold probImplG3Mlwr; rw [pmfDist_toReal_eq_abs]; rfl
  have h2 : |(μMid' true).toReal - (μ4' true).toReal| ≤
      (mlwrAdvantage spke.encMlwrConfig 1
        (implGame34CtDist cfg pke encodePk encodeCt A b)).toReal := by
    rw [pmfDist_toReal_eq_abs]; rfl
  rw [hM] at h1; rw [h4eq] at h2
  linarith [abs_sub_le (probImplG3Mlwr cfg pke genMat encodePk encodeCt A b)
    (μMid' true).toReal (probImplG4Mlwr cfg A encodePk encodeCt b)]

/-- **Explicit Game 4 AEAD IND-CPA adversary (`implAeadIndCpaAdv`).** -/
noncomputable def implAeadIndCpaAdv (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) :
    AeadIndCpaAdversary (MLWRInstance T.Seed Sample M × CtU × CtTag ×
      LiveDivTbl T m × (T.Ct → BitVec m) × LiveSsTbl T m × LiveFbTbl T m ×
      (T.Pk → BitVec m) × LiveKdfTbl T m × (T.Ct → BitVec m)) T.Plaintext T.AeadCt where
  choose :=
    (mlwrUniformDist T.Seed Sample M).bind fun inst =>
    (uniform CtU).bind fun u =>
    (uniform CtTag).bind fun v =>
    implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
      PMF.pure (cfg.pt0, cfg.pt1, (inst, u, v, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ))
  guess := fun ⟨inst, u, v, hDiv, hCt, hSs, hFb, hPk, hKdf, hQ⟩ cEnc =>
    let pubKeys := fun j => encodePk (inst.1 j) (inst.2 j)
    let ctStar := encodeCt (u, v)
    let qStar : DecapQuery T := ⟨cfg.epkStar, cEnc, ctStar⟩
    let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
    let p : ℝ := if pkHashNoCollPub cfg pubKeys hPk then
      measProb (implCompOutProj A pv)
        (implG3StateRaw cfg A pubKeys ctStar cEnc hDiv hCt hSs hFb hPk hKdf hQ)
      else 0
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      dsimp only [p]; split_ifs
      · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
          dsimp only [implG3StateRaw]
          rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
            (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
            norm_mixedInitState_ihq])⟩
      · exact ⟨le_rfl, zero_le_one⟩
    bernoulliPMF p hp.1 hp.2

omit [Fintype T.FoRand] [Fintype Matrix] [Nonempty Matrix] [Fintype CtMask] [Nonempty CtMask] in
/-- Exact equality between `aeadIndCpaGame` on `implAeadIndCpaAdv` and `probImplG4Mlwr`. -/
theorem impl_game4_aead_indCpa_prob_eq (cfg : HonestQromConfig T M m)
    (encodePk : T.Seed → Sample → T.Pk) (encodeCt : CtU × CtTag → T.Ct)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool) :
    letI : Fintype T.AeadKey := T.fintypeAeadKey; letI : Nonempty T.AeadKey := T.nonemptyAeadKey
    ((aeadIndCpaGame ⟨cfg.alg.aeadEncrypt⟩
      (implAeadIndCpaAdv cfg encodePk encodeCt A) b) true).toReal =
      probImplG4Mlwr cfg A encodePk encodeCt b := by
  let _ : Fintype T.AeadKey := T.fintypeAeadKey; let _ : Nonempty T.AeadKey := T.nonemptyAeadKey
  congr 1; congr 1; unfold aeadIndCpaGame implAeadIndCpaAdv implSampleRun
  simp only [PMF.bind_bind]
  refine pmf_bind_congr_ihq rfl fun inst =>
    pmf_bind_congr_ihq rfl fun u =>
    pmf_bind_congr_ihq rfl fun v => ?_
  trans (implBind7Tables cfg fun hDiv hCt hSs hFb hPk hKdf hQ =>
    (uniform T.AeadKey).bind fun kStar =>
      let pubKeys := fun j => encodePk (inst.1 j) (inst.2 j)
      let ctStar := encodeCt (u, v)
      let qStar : DecapQuery T := ⟨cfg.epkStar, cfg.alg.aeadEncrypt kStar (cfg.challengePt b), ctStar⟩
      let pv : PublicView T M := ⟨cfg.diversifiers, pubKeys, cfg.ivkC, qStar⟩
      let p : ℝ := if pkHashNoCollPub cfg pubKeys hPk then
        measProb (implCompOutProj A pv)
          (implG3StateRaw cfg A pubKeys ctStar (cfg.alg.aeadEncrypt kStar (cfg.challengePt b))
            hDiv hCt hSs hFb hPk hKdf hQ)
        else 0
      have hp : 0 ≤ p ∧ p ≤ 1 := by
        dsimp only [p]; split_ifs
        · exact ⟨measProb_nonneg _ _, measProb_le_one (implCompOutProj_isProj A pv) (by
            dsimp only [implG3StateRaw]
            rw [mixedStateAtAux2_norm A _ _ _ (compO_isUnitary m)
              (implCompHssStepOpt_isUnitary _ _ _ _ _) (fun r => implRecUnitary_isUnitary _ _ _ r),
              norm_mixedInitState_ihq])⟩
        · exact ⟨le_rfl, zero_le_one⟩
      bernoulliPMF p hp.1 hp.2)
  · simp only [implBind7Tables, PMF.bind_bind, PMF.pure_bind]; rfl
  · exact (bind_implBind7Tables_comm cfg (uniform T.AeadKey) _).symm

/-- Explicit per-bit error term for `honest_implicit_hq_ind_cca2_u12_prob_le` (zero
`LiveHop12Witness`, zero `hMatchCap`, zero `εTable13`, zero `εTable32`, zero `hMsgComplete`). -/
noncomputable def implicitHqPerBitBound (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W) (b : Bool)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    (εSpreadUnpub εSpread εDfr εFresh : ℝ) : ℝ :=
  let Qct : ℕ := A.qRO .H_ct + 2 * (M + 1) * A.qRO .H_ss
  (2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
      ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ)) +
    (qD : ℝ) * (2 * (M : ℝ) / (2 ^ m : ℝ) +
      2 * ((A.qRO .H_pk : ℝ) + (A.qRO .H_FO : ℝ)) / Real.sqrt (2 ^ m : ℝ) + εSpreadUnpub) +
    (pkeChallengeDfr cfg + 16 * (Qct : ℝ) ^ 3 / (2 ^ m : ℝ) +
      144 * ((qD * (M + 1) : ℕ) : ℝ) / (2 ^ m : ℝ)) +
    (pkeChallengeDfr cfg + ((M - 1 : ℕ) : ℝ) * εSpread + (qD : ℝ) * εSpread) +
    (qD : ℝ) * εSpread +
    2 * (qD : ℝ) * Real.sqrt (2 * εSpread) +
    (pkeChallengeDfr cfg +
      4 * ((A.qRO .H_ss : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * ((A.qRO .H_ss : ℝ) + 1)) +
        (qD : ℝ) * ((A.qRO .H_FO : ℝ) + (M : ℝ) * (A.qRO .H_ss : ℝ))) * Real.sqrt (2 * εDfr)) +
    2 * ((A.qRO .H_FO + A.qRO .H_ss : ℕ) : ℝ) *
      Real.sqrt ((((mlwrRealDist ((br.pke.keyCfg).ofSeeded br.genMat) M).bind fun inst =>
        (uniform T.Msg).bind fun mStar => (uniform T.FoRand).bind fun rStar =>
          ((implOwCpaAdversary cfg br.encodePk br.encodeCt A b hqOwPos).guess inst
            (br.pke.encrypt (br.genMat (inst.1 cfg.challengeIdx)) (inst.2 cfg.challengeIdx)
              (br.genSecret rStar) mStar)).map fun m' => decide (mStar = m')) true).toReal) +
    (2 * (qD : ℝ) / (2 ^ m : ℝ) + (qD : ℝ) * εFresh +
      10 * (A.qRO .H_KDF : ℝ) / Real.sqrt (2 ^ m : ℝ)) +
    (aeadIntCtxtAdvantage cfg.alg (cfg.challengePt b) (implIntCtxtAdversary cfg A)).toReal +
    (samplerDistAdvantage br.genSecret br.pke.encSecretDist
      (implGame3GenSecretDist cfg br.pke br.genMat br.encodePk br.encodeCt A b)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).keyCfg M
      (implGame34KeysDist cfg br.pke br.genMat br.encodePk br.encodeCt A b)).toReal +
    (mlwrAdvantage (br.pke.ofSeeded br.genMat).encMlwrConfig 1
      (implGame34CtDist cfg br.pke br.encodePk br.encodeCt A b)).toReal

omit [Fintype Matrix] [Nonempty Matrix] in
/-- **Implicit-`H_q(ct)` Multi-Key Xiphos IND-CCA2 + Berik U-12 Capstone.**
Universally over any `A : InteractiveXiphosQAdv T M m qD W` with `0 < A.qRO .H_FO + A.qRO .H_ss`,
bounds `|probHonestGame0 cfg A false - probHonestGame0 cfg A true|` by explicit per-bit terms
plus `aeadIndCpaAdvantage` of `implAeadIndCpaAdv`, chaining `G0 → G1a → G1b → G1c → G1d → G1e →
G1e' = G1f_real → G1f_diag → G1g_recorded → G2b → G2dClean → G3 = G3Gen → G3Mlwr → G4Mlwr` and
Game 4 AEAD IND-CPA. Eliminates `liveSimOracleFull`, `hMsgComplete`, `hMatchCap`, `εTable13`,
`εTable32`, and `LiveHop12Witness` completely.

Named assumptions: `hspreadUnpub` (`SeedAvgUnpubSpreadBound cfg εSpreadUnpub`), `hspread`
(`PublishedKeySpreadBound cfg εSpread`), `hdfr` (`PublishedKeyDfrBound cfg εDfr`), `hfresh`
(uniform upper bound `εFresh` on `aeadFreshAcceptProb`), and `hqOwPos` (at least one `.H_FO` or
`.H_ss` query for the two-oracle O2H measurement). -/
theorem honest_implicit_hq_ind_cca2_u12_prob_le
    (cfg : HonestQromConfig T M m)
    (br : HonestMlwrBridge (Secret := Secret) (EncSecret := EncSecret) (Matrix := Matrix)
      (Sample := Sample) (CtU := CtU) (CtMask := CtMask) (CtTag := CtTag) cfg)
    (A : InteractiveXiphosQAdv T M m qD W)
    (hqOwPos : 0 < A.qRO .H_FO + A.qRO .H_ss)
    {εSpreadUnpub εSpread εDfr εFresh : ℝ}
    (hspreadUnpub : SeedAvgUnpubSpreadBound cfg εSpreadUnpub)
    (hspread : PublishedKeySpreadBound cfg εSpread)
    (hdfr : PublishedKeyDfrBound cfg εDfr)
    (hfresh : ∀ c : T.AeadCt, aeadFreshAcceptProb cfg.alg c ≤ εFresh) :
    |probHonestGame0 cfg A false - probHonestGame0 cfg A true| ≤
      implicitHqPerBitBound cfg br A false hqOwPos εSpreadUnpub εSpread εDfr εFresh +
      implicitHqPerBitBound cfg br A true hqOwPos εSpreadUnpub εSpread εDfr εFresh +
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
  have hbit : ∀ b : Bool,
      |probHonestGame0 cfg A b - probImplG4Mlwr cfg A br.encodePk br.encodeCt b| ≤
        implicitHqPerBitBound cfg br A b hqOwPos εSpreadUnpub εSpread εDfr εFresh := fun b => by
    have h0_1a : |probHonestGame0 cfg A b - probImplG1a cfg A b| ≤
        2 * ((A.qRO .H_div : ℝ) + (A.qRO .H_fb : ℝ)) / Real.sqrt (2 ^ m : ℝ) +
          ((M : ℝ) * ((M : ℝ) - 1)) / (2 ^ m : ℝ) := impl_game0_to_game1a_prob_le cfg A b
    have h1a_1b := impl_game1a_to_game1b_prob_le cfg A b hspreadUnpub
    have h1b_1c : probImplG1b cfg A b = probImplG1c cfg A b := impl_game1b_to_game1c_eq cfg A b
    have h1c_1d := impl_game1c_to_game1d_prob_le cfg A b
    have h1d_1e := impl_game1d_to_game1e_prob_le cfg A b hspread
    have h1e_1e' := impl_game1e_to_noXStar_prob_le cfg A b hspread
    have h1e'_real := probImplG1eNoXStar_eq_compReal cfg A b
    have hreal_diag := impl_compReal_to_compDiag_prob_le cfg A b hspread
    have hdiag_rec := impl_compDiag_to_compRecorded_prob_le cfg A b hdfr
    have hrec_2b := impl_compRecorded_to_game2b_ow_le cfg br A b hqOwPos
    have h2b_2d := impl_game2b_to_game2d_prob_le cfg A b hfresh
    have h2d_3 := impl_game2d_to_game3_intCtxt_le cfg A b
    have h3_eq := probImplG3_eq_game3Gen cfg br A b
    have h3_gs := impl_hop3_genSecret_prob_le cfg br.pke br.genMat br.genSecret br.encodePk
      br.encodeCt A b
    have h3_4 := impl_hop34_mlwr_prob_le cfg br.pke br.genMat br.encodePk br.encodeCt A b
    rw [← h1b_1c] at h1c_1d
    rw [← h1e'_real] at hreal_diag
    rw [← h3_eq] at h3_gs
    unfold implicitHqPerBitBound
    linarith [
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1a cfg A b) (probImplG1b cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1b cfg A b) (probImplG1d cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1d cfg A b) (probImplG1e cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1e cfg A b) (probImplG1eNoXStar cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG1eNoXStar cfg A b) (probImplCompDiag cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplCompDiag cfg A b) (probImplCompRecorded cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplCompRecorded cfg A b) (probImplG2b cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG2b cfg A b) (probImplG2dClean cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG2dClean cfg A b) (probImplG3 cfg A b),
      abs_sub_le (probHonestGame0 cfg A b) (probImplG3 cfg A b)
        (probImplG3Mlwr cfg br.pke br.genMat br.encodePk br.encodeCt A b),
      abs_sub_le (probHonestGame0 cfg A b)
        (probImplG3Mlwr cfg br.pke br.genMat br.encodePk br.encodeCt A b)
        (probImplG4Mlwr cfg A br.encodePk br.encodeCt b)]
  have h4 : |probImplG4Mlwr cfg A br.encodePk br.encodeCt false -
        probImplG4Mlwr cfg A br.encodePk br.encodeCt true| ≤
      (aeadIndCpaAdvantage ⟨cfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv cfg br.encodePk br.encodeCt A)).toReal := by
    rw [← impl_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A false,
      ← impl_game4_aead_indCpa_prob_eq cfg br.encodePk br.encodeCt A true]
    exact aead_false_sub_true_toReal_le ⟨cfg.alg.aeadEncrypt⟩ _
  have t2 := abs_sub_le (probHonestGame0 cfg A false)
    (probImplG4Mlwr cfg A br.encodePk br.encodeCt true) (probHonestGame0 cfg A true)
  rw [abs_sub_comm (probImplG4Mlwr cfg A br.encodePk br.encodeCt true)] at t2
  linarith [hbit false, hbit true, h4,
    abs_sub_le (probHonestGame0 cfg A false)
      (probImplG4Mlwr cfg A br.encodePk br.encodeCt false)
      (probImplG4Mlwr cfg A br.encodePk br.encodeCt true)]

end Milestone4

end ConcreteMilestone3b

end Milestone3b

/-! ## Section 5: Non-degenerate `qD = 1` multi-key instantiation -/

section NonDegenerateSanity

/-- Concrete multi-key finite type suite (`M = 2`, `m = 1`, `BitVec 2` diversifiers so both
published and unpublished diversifiers exist, and MAC-tagged AEAD ciphertexts). -/
abbrev nondegTypes : XiphosTypes where
  Seed := BitVec 1
  Div := BitVec 2
  Msg := BitVec 1
  CtHash := BitVec 1
  PkHash := BitVec 1
  SharedSecret := BitVec 1
  FoRand := BitVec 1
  Pk := BitVec 1 × BitVec 1
  Ct := BitVec 1 × BitVec 1 × BitVec 1
  ClassicalIvk := BitVec 1
  ClassicalSS := BitVec 1
  Epk := BitVec 1
  AeadKey := BitVec 1
  AeadCt := BitVec 2 × BitVec 1 × BitVec 1
  Plaintext := BitVec 2 × BitVec 1
  Note := BitVec 1
  SecretVec := BitVec 1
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

/-- Concrete primitives on `nondegTypes` with exact randomized PKE recovery and MAC-checked AEAD. -/
def nondegAlg : XiphosAlg nondegTypes where
  derivePk s rho := (s ^^^ rho, rho)
  pkSeed pk := pk.2
  pkSeed_derivePk _ _ := rfl
  pkeEncrypt r pk msg := (pk.2, pk.2 ^^^ r, pk.1 ^^^ r ^^^ msg)
  pkeDecrypt s ct := ct.2.2 ^^^ (ct.2.1 ^^^ s)
  kaAgree ivk epk := ivk ^^^ epk
  aeadEncrypt k pt := (pt.1, pt.2, k)
  aeadDecrypt k ct := if ct.2.2 = k then some (ct.1, ct.2.1) else none
  extractDiv pt := pt.1
  checkNote _ _ pt := some pt.2
  zeroDiv := 0#2

/-- Concrete multi-key (`M = 2`, `m = 1`) configuration with two published diversifiers `0#2`, `1#2`
and two unpublished diversifiers `2#2`, `3#2`. -/
noncomputable def nondegCfg : HonestQromConfig nondegTypes 2 1 where
  alg := nondegAlg
  codec :=
    { toSeedEquiv := Equiv.refl _
      toCtHashEquiv := Equiv.refl _
      toSharedSecretEquiv := Equiv.refl _
      toPkHashEquiv := Equiv.refl _
      toFoRandEquiv := Equiv.refl _
      toAeadKeyEquiv := Equiv.refl _ }
  secretDist := uniform (BitVec 1)
  diversifiers j := BitVec.ofNat 2 j.val
  diversifiers_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  challengeIdx := ⟨0, by decide⟩
  ivkC := 0#1
  epkStar := 0#1
  pt0 := (0#2, 0#1)
  pt1 := (0#2, 1#1)

/-- Concrete `HonestMlwrBridge` matching `nondegCfg` by `rfl`. -/
noncomputable def nondegBridge :
    HonestMlwrBridge (Secret := BitVec 1) (EncSecret := BitVec 1) (Matrix := BitVec 1)
      (Sample := BitVec 1) (CtU := BitVec 1 × BitVec 1) (CtMask := BitVec 1)
      (CtTag := BitVec 1) nondegCfg where
  pke :=
    { keyCfg :=
        { secretDist := uniform (BitVec 1)
          roundProd := fun a s => s ^^^ a }
      encSecretDist := uniform (BitVec 1)
      encU := fun a r => (a, a ^^^ r)
      encMask := fun b r => b ^^^ r
      maskMsg := fun w m => w ^^^ m
      maskMsg_bijective := fun m => by
        refine Function.bijective_iff_has_inverse.mpr ⟨fun t => t ^^^ m, ?_, ?_⟩ <;>
          intro x <;> apply BitVec.eq_of_getLsbD_eq <;> intro i <;> simp
  }
  genMat := id
  genSecret := id
  encodePk rho b := (b, rho)
  encodeCt uTag := (uTag.1.1, uTag.1.2, uTag.2)
  secretEquiv := Equiv.refl _
  secretDist_eq := by simp [nondegCfg, PMF.map_id]
  derivePk_eq_encodePk _ _ := rfl
  encrypt_eq_pkeEncrypt _ _ _ _ := rfl

/-- Active `qD = 1` adversary submitting one `.H_FO` query, one `.H_KDF` query, and one nontrivial
decryption query (zero witness struct). -/
noncomputable def nondegAdv : InteractiveXiphosQAdv nondegTypes 2 1 1 Unit where
  sched
    | ⟨0, _⟩ => [.H_FO, .H_KDF]
    | ⟨1, _⟩ => []
  initStateOf _ :=
    QState.basis (fun j => match j with
      | .H_div => ((0#1, 0#2), 0#1)
      | .H_ct => ((0#1, 0#1, 0#1), 0#1)
      | .H_ss => ((0#1, 0#1), 0#1)
      | .H_fb => ((0#1, 0#1), 0#1)
      | .H_pk => ((0#1, 0#1), 0#1)
      | .H_FO => ((0#1, 0#1), 0#1)
      | .H_KDF => ((0#1, 0#1, 0#1), 0#1),
      ())
  initStateOf_norm _ := QState.norm_basis _
  blockUnitariesOf _ _ _ _ := LinearMap.id
  blockUnitariesOf_unitary _ _ _ _ := IsUnitary.id
  queryExtractOf _ _ _ := ⟨0#1, (0#2, 0#1, 0#1), (0#1, 0#1, 0#1)⟩
  outProjOf _ _ := LinearMap.id
  outProjOf_isProj _ _ := ⟨rfl, fun _ _ => rfl⟩

/-- **Structural `qD = 1` satisfiability witness for `honest_implicit_hq_ind_cca2_u12_prob_le`:**
instantiates all capstone hypotheses jointly with zero witness struct on `M = 2` keys, published
and unpublished diversifiers, `qD = 1` decryption query, `q_FO = 1`, `q_KDF = 1`,
`pkeChallengeDfr = 0`, `aeadFreshAcceptProb = 1 / 2`, and spreadness `1 / 2`. Because `nondegAdv`
uses `LinearMap.id` for `blockUnitariesOf` and `outProjOf`, this yields `|LHS| = 0` and serves as
a hypothesis-satisfiability witness rather than an active distinguishing test. -/
theorem honest_implicit_hq_nondegenerate_qD1_inst :
    0 < nondegAdv.qRO .H_FO + nondegAdv.qRO .H_ss ∧
    0 < nondegAdv.qRO .H_KDF ∧
    pkeChallengeDfr nondegCfg = 0 ∧
    (∀ c : nondegTypes.AeadCt, aeadFreshAcceptProb nondegCfg.alg c ≤ (1 : ℝ) / 2) ∧
    |probHonestGame0 nondegCfg nondegAdv false - probHonestGame0 nondegCfg nondegAdv true| ≤
      implicitHqPerBitBound nondegCfg nondegBridge nondegAdv false (by decide)
        (1 / 2) (1 / 2) 0 (1 / 2) +
      implicitHqPerBitBound nondegCfg nondegBridge nondegAdv true (by decide)
        (1 / 2) (1 / 2) 0 (1 / 2) +
      (aeadIndCpaAdvantage ⟨nondegCfg.alg.aeadEncrypt⟩
        (implAeadIndCpaAdv nondegCfg nondegBridge.encodePk nondegBridge.encodeCt nondegAdv)).toReal := by
  have hpke_corr : ∀ (s rho r msg : BitVec 1),
      nondegAlg.pkeDecrypt s (nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg) = msg := by
    decide
  have hcard_bv1 : Fintype.card (BitVec 1) = 2 := by rw [card_bitVec]; decide
  have hspread_unpub : SeedAvgUnpubSpreadBound nondegCfg (1 / 2) := by
    intro s msg ct
    have hinner : ∀ rho : BitVec 1,
        (∑ r : BitVec 1,
          if nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0) ≤ 1 := by
      intro rho
      have huniq : ∀ r₁ r₂ : BitVec 1,
          nondegAlg.pkeEncrypt r₁ (nondegAlg.derivePk s rho) msg = ct →
          nondegAlg.pkeEncrypt r₂ (nondegAlg.derivePk s rho) msg = ct → r₁ = r₂ := by
        intro r₁ r₂ h1 h2
        have e : rho ^^^ r₁ = rho ^^^ r₂ :=
          (congrArg (fun x => x.2.1) h1).trans (congrArg (fun x => x.2.1) h2).symm
        have := congrArg (rho ^^^ ·) e
        simpa [BitVec.xor_assoc] using this
      by_cases hex : ∃ r : BitVec 1, nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct
      · rcases hex with ⟨r₀, hr₀⟩
        rw [Finset.sum_eq_single r₀]
        · simp [hr₀]
        · intro r _ hne; simp [show nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg ≠ ct from
            fun h => hne (huniq r r₀ h hr₀)]
        · simp
      · push Not at hex
        exact (Finset.sum_eq_zero fun r _ => by simp [hex r]).le.trans zero_le_one
    have hsum : (∑ rho : BitVec 1, ∑ r : BitVec 1,
        if nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0) ≤ 2 :=
      (Finset.sum_le_sum fun rho _ => hinner rho).trans_eq (by simp [hcard_bv1])
    have heq : (∑ rho : BitVec 1, ∑ r : BitVec 1,
        @ite ℝ (nondegCfg.alg.pkeEncrypt r (nondegCfg.alg.derivePk s rho) msg = ct)
          (nondegTypes.decEqCt _ _) 1 0) =
      ∑ rho : BitVec 1, ∑ r : BitVec 1,
        if nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun r _ => by
        by_cases h : nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct
        · have h' : nondegCfg.alg.pkeEncrypt r (nondegCfg.alg.derivePk s rho) msg = ct := h
          rw [ite_eq_left h', ite_eq_left h]
        · have h' : nondegCfg.alg.pkeEncrypt r (nondegCfg.alg.derivePk s rho) msg ≠ ct := h
          rw [ite_eq_right h', ite_eq_right h]
    have hsum' : (∑ rho : BitVec 1, ∑ r : BitVec 1,
        if nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct then (1 : ℝ) else 0) / 4 ≤ 1 / 2 :=
      by linarith [hsum]
    change (∑ rho : BitVec 1, ∑ r : BitVec 1,
        @ite ℝ (nondegCfg.alg.pkeEncrypt r (nondegCfg.alg.derivePk s rho) msg = ct)
          (nondegTypes.decEqCt _ _) 1 0) /
      ((Fintype.card (BitVec 1) : ℝ) * (Fintype.card (BitVec 1) : ℝ)) ≤ 1 / 2
    rw [heq, show (Fintype.card (BitVec 1) : ℝ) * (Fintype.card (BitVec 1) : ℝ) = 4 by
      rw [hcard_bv1]; norm_num]
    exact hsum'
  have hspread : PublishedKeySpreadBound nondegCfg (1 / 2) := by
    refine ⟨by norm_num, fun s rho _ msg ct => ?_⟩
    have hcard_le : (Finset.univ.filter fun r : BitVec 1 =>
        nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ h1 r₂ h2 => ?_
      have e₁ := (Finset.mem_filter.mp h1).2
      have e₂ := (Finset.mem_filter.mp h2).2
      have e : rho ^^^ r₁ = rho ^^^ r₂ :=
        (congrArg (fun x => x.2.1) e₁).trans (congrArg (fun x => x.2.1) e₂).symm
      have := congrArg (rho ^^^ ·) e
      simpa [BitVec.xor_assoc] using this
    change ((Finset.univ.filter fun r : BitVec 1 =>
        nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct).card : ℝ) /
      (Fintype.card (BitVec 1) : ℝ) ≤ 1 / 2
    rw [hcard_bv1]; norm_num
    have hc : ((Finset.univ.filter fun r : BitVec 1 =>
        nondegAlg.pkeEncrypt r (nondegAlg.derivePk s rho) msg = ct).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le
    linarith
  have hdfr : PublishedKeyDfrBound nondegCfg 0 := by
    refine ⟨le_rfl, fun s rhoOf => ?_⟩
    have hz : pkeMaxKeyDfr nondegAlg s
        (fun j => (nondegCfg.diversifiers j, nondegAlg.derivePk s (rhoOf (nondegCfg.diversifiers j)))) = 0 := by
      unfold pkeMaxKeyDfr
      rw [show (0 : ENNReal) = ⊥ from rfl, iSup_eq_bot]
      intro j
      unfold pkeKeyDfr
      rw [iSup_eq_bot]
      intro msg
      have hemp : {r : BitVec 1 |
          nondegAlg.pkeDecrypt s (nondegAlg.pkeEncrypt r
            (nondegAlg.derivePk s (rhoOf (nondegCfg.diversifiers j))) msg) ≠ msg} = ∅ := by
        ext r; simp [hpke_corr]
      simp [hemp]
    change (pkeMaxKeyDfr nondegAlg s
      (fun j => (nondegCfg.diversifiers j, nondegAlg.derivePk s (rhoOf (nondegCfg.diversifiers j))))).toReal ≤ 0
    rw [hz, ENNReal.toReal_zero]
  have hfresh : ∀ c : nondegTypes.AeadCt, aeadFreshAcceptProb nondegCfg.alg c ≤ (1 : ℝ) / 2 := by
    intro ⟨d, p, mac⟩
    unfold aeadFreshAcceptProb
    have hfilt : (Finset.univ.filter fun k : BitVec 1 =>
        (nondegAlg.aeadDecrypt k (d, p, mac)).isSome) = {mac} := by
      ext k; simp [nondegAlg]; exact eq_comm
    change ((Finset.univ.filter fun k : BitVec 1 =>
        (nondegAlg.aeadDecrypt k (d, p, mac)).isSome).card : ℝ) / (Fintype.card (BitVec 1) : ℝ) ≤ 1 / 2
    rw [hfilt, Finset.card_singleton, hcard_bv1]; norm_num
  have hcdfr : pkeChallengeDfr nondegCfg = 0 := by
    unfold pkeChallengeDfr honestSampleAvg
    have hzero : ∀ smp : HonestSample nondegTypes 1,
        (honestSampleDist nondegCfg smp).toReal *
          (if nondegCfg.alg.pkeDecrypt smp.secretVec (smp.challengeCt nondegCfg) ≠ smp.mStar
            then (1 : ℝ) else 0) = 0 := fun smp => by
      simp [HonestSample.challengeCt, HonestSample.challengePk, HonestSample.pubKeys,
        HonestSample.rStar, nondegCfg, hpke_corr]
    simp_rw [hzero, tsum_zero]
  exact ⟨by decide, by decide, hcdfr, hfresh,
    honest_implicit_hq_ind_cca2_u12_prob_le nondegCfg nondegBridge nondegAdv (by decide)
      hspread_unpub hspread hdfr hfresh⟩

end NonDegenerateSanity

end Xiphos.QROM
